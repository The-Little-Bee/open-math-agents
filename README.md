# A234451 in Lean · finite results and 53 open cases

[中文说明](README.zh-CN.md) · [H1 and H2](proof/Complete.lean) · [H3 progress](proof/Further.lean) · [53 witnesses](witnesses.csv) · [Two-step example](proof/QuickCheck.lean)

We prove the following for **51,275 of the 51,328 integers** $15{,}000 < n \le 66{,}328$, including every input through 51,358 in this interval. There are positive integers $k,m$ and a natural number $e$ such that

$$
k+m=n, \qquad 3\varphi(k)+\varphi(m)=6e, \qquad 2^e+3\text{ is prime}.
$$

This is the plus-three variant of [Zhi-Wei Sun's OEIS A234451](https://oeis.org/A234451). The remaining 53 cases have explicit splits. Their two additional primality proofs are unfinished in Lean. The unbounded problem remains open in this work. We make no priority claim for numerical verification.

| Part of [AaronChapman's reduction](https://github.com/lefttosolve2/open-math-agents/pull/260481) | Integers | Lean declaration |
|---|---:|---|
| H1 | 15,001–25,000 | [`CertifiedBands.first`](proof/FiniteBands.lean) |
| H2 | 25,001–50,000 | [`CertifiedBands.second`](proof/Complete.lean) |
| Initial part of H3 | 16,275 of 16,328 inputs from 50,001 to 66,328 | [`Further.covered`](proof/Further.lean) |
| Continuous interval | 15,001–51,358 | [`Further.initial`](proof/Further.lean) |

The continuous interval theorem has only the two bounds on $n$ as hypotheses. `Further.rest_iff` reduces H3 to the 53 listed cases together with all $n>66{,}328$. This independent branch has no upstream acceptance or review status.

## Read one example

At $n=51{,}359$, take $k=33{,}379$ and $m=17{,}980$. Their totients are 32,200 and 6,720. Thus $3\cdot32{,}200+6{,}720=103{,}320=6\cdot17{,}220$. The challenging step is certifying the primality of $2^{17220}+3$.

[KnownData.lean](proof/KnownData.lean) lists the 53 inputs left by the five-exponent search. The [CSV](witnesses.csv) decodes the actual splits from [TailData.lean](proof/TailData.lean). Of these, 47 use $e=17220$ and six use $e=8739$. The theorem `Further.withTwo` shows exactly how proofs of the two primes would suffice. There is no uniqueness claim.

**Work in progress.** The 92 files starting with `Seg8739x` or `Seg17220x` are separate from the proved results. The run stopped after checking 995 of 1,055 arithmetic rows. These were rows 1–374 for 8739 and 61–681 for 17220. The first 60 rows for 17220 remain unchecked. Neither new chain has been assembled into a closed primality theorem. These 92 modules are excluded from the replay of the proved results.

## Replay

Clone just this independent branch. The large files are ordinary Lean source with integer literals. There are no precompiled proof objects in the repository.

```sh
git clone --single-branch --depth 1 --branch a234451-lean https://github.com/The-Little-Bee/open-math-agents.git A234451
cd A234451
python replay.py data
```

Use Python 3.10 or newer (`python3` on some systems) and Git. The data check uses the standard library. It checks source hashes, the list and packed table, and recalculates the 53 totient equalities by trial division. It makes no primality assertion.

For kernel replay, use [elan](https://github.com/leanprover/elan), Lean 4.33.1 and the pinned [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The manifest records the dependency commits. Run from the repository root.

```sh
lake exe cache get
lake env python replay.py demo
lake env python replay.py full
```

The first Lake invocation may download the dependencies. The demo proves the primality of 5,307,481 and then 106,977,948,157. The full replay can take **hours**. Each module runs in its own single-threaded Lean process with asynchronous elaboration disabled. Reserve several GiB of free memory and space for Mathlib. Use `lake env python replay.py full --resume` after an interruption on your own machine. A fresh replay is the default. Keep the private `.replay/` cache local. For an existing pinned installation, use `python replay.py demo --lean /path/to/lean --packages /path/to/.lake/packages` instead.

The targets `h1` and `h2` check intermediate modules and their imports. `full` checks the established results through `Further.rest_iff` and `Further.withTwo`, including their exact hypotheses. Read the final `#print axioms` lines. The allowed set is `propext`, `Classical.choice`, and `Quot.sound`. The script rejects unexpected axioms and missing reports for key declarations.

## How the proof works

1. [BandData](proof/BandData.lean) and [Bands](proof/Bands.lean) verify a packed totient table by strong induction and check each split using a binary traversal. [Tail](proof/Tail.lean) extends the table. The exponents follow from the equations and a short list of allowed values.
2. [Scalar](proof/Scalar.lean) evaluates a Jacobian-coordinate ladder modulo the candidate $N$. Given a prime $r$, it checks $(r-1)Q=-Q$ and a final gcd. Every update multiplies the old denominator, so a unit at the end certifies all earlier denominators modulo every prime divisor. [Chunk](proof/Chunk.lean) checks each boundary triple and the corresponding binary prefix.
3. [Bridge](proof/Bridge.lean) interprets this calculation over each prime field. It works in the group of smooth points and allows nodal curves. If $N$ were composite, a prime divisor $p\le\sqrt N$ would admit a point of order $r$. [PointOrder](proof/PointOrder.lean) bounds the group by $2p+1$. This contradicts the checked inequality $(r-1)^2>4N$.
4. [BasePrimes](proof/BasePrimes.lean) and [LastPrime](proof/LastPrime.lean) combine 108 arithmetic modules into six proved primality theorems. The bottom of each chain uses `norm_num` on a small prime. The larger steps are evaluated by `decide +kernel`. [Sanity](proof/Sanity.lean) includes examples of invalid coordinates, a wrong bit count and nonunit denominators.

For a file like `Seg8739x1x10.lean`, the suffix means steps 1 through 10 of the chain for $2^{8739}+3$. Start with the much shorter [two-step proof](proof/QuickCheck.lean) before opening a large segment. [Sources and credits](SOURCES.md) describe the certificate transformations and the connection to Left to Solve.
