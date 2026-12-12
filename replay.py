"""Replay this finite proof with Lean 4.33.1. Python 3.10+, standard library only."""
import argparse
from collections import Counter
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parent
SRC = ROOT / 'proof'
CACHE = ROOT / '.replay'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
TARGETS = {'demo':'QuickCheck', 'h1':'FiniteBands', 'h2':'Complete',
           'full':'Further'}
AUDITS = {'QuickCheck':['A234451.twoSteps'],
          'FiniteBands':['CertifiedBands.first','CertifiedBands.exceptOne'],
          'Complete':['CertifiedBands.second','CertifiedBands.verifiedRange'],
          'Further':['Further.covered','Further.initial','Further.rest_iff','Further.withTwo']}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def phi(n):
    result, p = n, 2
    while p*p <= n:
        if n % p == 0:
            result -= result // p
            while n % p == 0:
                n //= p
        p += 1
    return result - result // n if n > 1 else result


def witness_check():
    # A separate arithmetic cross-check. Only the Lean proof establishes primality.
    known = (SRC/'KnownData.lean').read_text(encoding='utf-8')
    ns = list(map(int, re.findall(r'\d+',known.split('def gaps : List ℕ := [')[1].split(']')[0])))
    tail = (SRC/'TailData.lean').read_text(encoding='utf-8')
    chunks = [int(x,16) for x in re.findall(r'private def extSplits_\d+ : ℕ := (0x[0-9a-f]+)',tail)]
    with (ROOT/'witnesses.csv').open(encoding='utf-8',newline='') as f:
        rows = list(csv.reader(f))
    if rows[0]!=['n','k','m','phi_k','phi_m','e'] or len(rows)!=54 or len(ns)!=53 or len(set(ns))!=53:
        raise ValueError('expected 53 distinct inputs')
    counts = Counter()
    for expected,row in zip(ns,rows[1:]):
        n,k,m,a,b,e = map(int,row)
        if not (50000<n<=66328 and n==expected and k>0 and m>0 and k+m==n and
                phi(k)==a and phi(m)==b and 3*a+b==6*e and e in (8739,17220)):
            raise ValueError(f'invalid row for {expected}')
        index,slot = divmod(n-50001,1024)
        if ((chunks[index] >> (16*slot)) & 65535) != k:
            raise ValueError(f'wrong packed witness at {n}')
        counts[e]+=1
    print('53 decompositions checked by trial division:',dict(counts),flush=True)


def inputs():
    hashes = {}
    for line in (ROOT/'proof.sha256').read_text(encoding='ascii').splitlines():
        match = re.fullmatch(r'([0-9a-f]{64})  proof/([A-Za-z0-9]+)\.lean',line)
        if not match:
            raise ValueError('invalid manifest entry')
        key, name = match.groups()
        if name in hashes or digest(SRC/(name+'.lean')) != key:
            raise ValueError(f'manifest mismatch for {name}')
        hashes[name]=key
    if set(hashes)!={p.stem for p in SRC.glob('*.lean')}:
        raise ValueError('unexpected Lean source inventory')
    print('Source hashes verified:',len(hashes),flush=True)
    witness_check()
    return hashes


def audit(name, output):
    reports = set()
    for line in output.splitlines():
        if 'sorry' in line:
            raise ValueError(f'placeholder detected in {name}')
        if 'depends on axioms:' in line:
            hit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
            if not hit or not set(hit[2].split(', ')) <= ALLOWED:
                raise ValueError(f'nonstandard axiom report: {line}')
            reports.add(hit[1])
        if line.endswith('does not depend on any axioms'):
            reports.add(line.split("'")[1])
    if not set(AUDITS.get(name,[])) <= reports:
        raise ValueError('missing axiom report for '+name)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target', choices=['data',*TARGETS], nargs='?',default='demo')
    parser.add_argument('--resume',action='store_true',help='reuse only your own previous local build')
    parser.add_argument('--lean', default='lean',help='Lean executable from the pinned release')
    parser.add_argument('--packages',type=Path,help='optional existing Lake packages directory')
    args=parser.parse_args()
    hashes=inputs()
    if args.target=='data':
        print('No Lean proofs were run in data mode.')
        return
    exe=shutil.which(args.lean)
    if not exe:
        raise SystemExit('Cannot find Lean. Run this script under lake env.')
    exe=os.path.abspath(exe)
    version=subprocess.check_output([exe,'--version'],cwd=ROOT,text=True).strip()
    if not version.startswith('Lean (version 4.33.1,'):
        raise ValueError('expected Lean 4.33.1, got '+version)
    print(version)
    if args.packages:
        pkgs=args.packages.resolve()
        libs=[str(p) for p in sorted(pkgs.glob('*/.lake/build/lib/lean'))]
    else:
        pkgs=ROOT/'.lake/packages'
        libs=[os.path.abspath(p) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    import json
    for package in json.loads((ROOT/'lake-manifest.json').read_text(encoding='utf-8'))['packages']:
        folder=pkgs/package['name']
        if not (folder/'.git').exists():
            raise ValueError(f'missing pinned checkout at {folder}')
        actual=subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()
        if actual != package['rev']:
            raise ValueError(f'wrong revision in {folder}: {actual}')
    options=['-j1','-M2600','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([str(CACHE),*libs]))
    CACHE.mkdir(exist_ok=True)
    identity = (version+digest(ROOT/'lake-manifest.json')+digest(Path(__file__))+str(options)).encode()
    built={}

    def build(name):
        if name in built:
            return built[name]
        key=hashlib.sha256(identity+hashes[name].encode())
        source=SRC/(name+'.lean')
        for line in source.read_text(encoding='utf-8').splitlines():
            if line.startswith('import ') and not line.startswith('import Mathlib.'):
                key.update(build(line[7:].strip()).encode())
        obj,log,meta=[CACHE/(name+s) for s in ('.olean','.log','.key')]
        if (args.resume and obj.exists() and log.exists() and meta.exists() and
                meta.read_text()==key.hexdigest()+digest(obj)+digest(log)):
            output=log.read_text(encoding='utf-8')
            audit(name,output)
            print('Reusing',name,flush=True)
        else:
            start=time.monotonic()
            print('Checking',name,flush=True)
            p=subprocess.run([exe,*options,'-o',str(obj),source.name],cwd=SRC,env=env,
                             stderr=subprocess.STDOUT,stdout=subprocess.PIPE)
            output=p.stdout.decode('utf-8')
            log.write_bytes(p.stdout)
            if p.returncode:
                raise SystemExit(f'{name} failed, see {log}\n{output[:1600]}')
            audit(name,output)
            meta.write_text(key.hexdigest()+digest(obj)+digest(log))
            print(f'{name} passed in {time.monotonic()-start:.1f} s',flush=True)
        built[name]=key.hexdigest()
        if name in AUDITS:
            print(output.strip())
        return built[name]

    build(TARGETS[args.target])
    print('Successfully checked target',args.target,'with',len(built),'modules.')


if __name__=='__main__':
    main()
