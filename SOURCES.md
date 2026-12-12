# Sources and credits · 来源与署名

This independent branch was prepared by [The-Little-Bee](https://github.com/The-Little-Bee) with Codex assistance. See [LICENSE](LICENSE) and the original project [NOTICE](NOTICE). The Lean source files are the inputs to the proof checker. No third-party executable, compiled Lean object or external primality oracle is bundled.

本分支由 [The-Little-Bee](https://github.com/The-Little-Bee) 与 Codex 协作整理。复核输入为 Lean 源文件，无需下载原始 PRIMO 证书或依赖外部素性程序的判断。

## Problem and formalization · 命题与形式化

- [OEIS A234451](https://oeis.org/A234451), Zhi-Wei Sun. We address the plus-three variant only. [A057732](https://oeis.org/A057732) guided the search for exponents. The proof does not require that list to be exhaustive.
- [AaronChapman's reduction](https://github.com/lefttosolve2/open-math-agents/pull/260481) supplied H1, H2 and H3. The [parent file](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a234451.R1.H2.R1.H4.R1.lean) used here has Git blob ID `7580febac79af613f394a5b88d0e66e6c768d4c7`. Its definitions were extracted into local namespaces in [Bands](proof/Bands.lean) and [Tail](proof/Tail.lean) so this package needs no OMA checkout.
- The [previous interval proof](https://github.com/lefttosolve2/open-math-agents/blob/7a57858d23a061c3f45029b514a81e31a1a5c44e/proofs/oeis-a234451.R1.H2.R1.H3.lean) inspired the packed tables and binary traversal. We generated the tables in this branch separately. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) supplies the arithmetic and the group of nonsingular points.

## PRIMO certificates · 素性证书

The numbers of steps below count input rows, including each terminal row. Each segment header records the SHA-256 of its source certificate. The links identify the public records on FactorDB. The last column points to the module assembling the proof.

| Exponent | Certificate contributor | Rows | FactorDB | Lean |
|---:|---|---:|---|---|
| 1704 | Ignacio Santos | 82 | [1100000000294460478](https://factordb.com/index.php?id=1100000000294460478) | [BasePrimes](proof/BasePrimes.lean) |
| 4002 | Norbert Schneider | 178 | [1100000000294464584](https://factordb.com/index.php?id=1100000000294464584) | [BasePrimes](proof/BasePrimes.lean) |
| 4060 | Norbert Schneider | 175 | [1100000000294464641](https://factordb.com/index.php?id=1100000000294464641) | [BasePrimes](proof/BasePrimes.lean) |
| 4062 | Norbert Schneider | 173 | [1100000000294464642](https://factordb.com/index.php?id=1100000000294464642) | [BasePrimes](proof/BasePrimes.lean) |
| 4552 | Norbert Schneider | 194 | [1100000000294465162](https://factordb.com/index.php?id=1100000000294465162) | [BasePrimes](proof/BasePrimes.lean) |
| 8739 | Youcef L | 374 | [1100000000294468850](https://factordb.com/index.php?id=1100000000294468850) | 374 rows checked, final theorem pending |
| 17220 | Frank Schickel | 681 | [1100000000294460553](https://factordb.com/index.php?id=1100000000294460553) | Rows 61–681 checked, final theorem pending |
| 20724 | Frank Schickel | 781 | [1100000000294653475](https://factordb.com/index.php?id=1100000000294653475) | [LastPrime](proof/LastPrime.lean) |

The 2,638 rows provided search hints. We used the [PRIMO conversion conventions](https://github.com/danaj/Math-Prime-Util-GMP/blob/master/examples/verify-cert.pl), [FLINT](https://flintlib.org/) and [PARI/GP](https://pari.math.u-bordeaux.fr/) to find points. For types 3 and 4, the cofactor is already absorbed into the base point. For types 1 and 2, we searched the smooth locus of a nodal cubic $y^2=(x-t)^2(x+2t)$ using $x=z^2-2t$ and $y=z(z^2-3t)$. Each trial-division leaf was replaced by two point-order steps followed by a small prime check. In all cases Lean checks the resulting point and order directly. It need not trust any curve order, search program or intermediate coordinate.

表中的 2,638 行含各证书末行。类型 3、4 的余因子已经乘入基点。类型 1、2 用带结点的三次曲线寻找合适的点。每个试除末行改用两步点阶递推和一个较小的素数检查。点和坐标只用作候选数据，Lean 从头复算关系。无需将找点软件、曲线阶的计算或数据库记录当作公理。

## Why this is a separate branch · 为什么单独发布

The [project checker](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py#L660-L676) sets a 512 KiB default file limit and a 4 MiB ceiling for approved proof exceptions. Its [import rules](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py#L724-L733) and [time limit](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/check.sh#L258-L265) still apply. The arithmetic modules for exponent 20,724 alone occupy 132,873,669 bytes of source. This independent branch preserves the complete proof and permits replay module by module. Its SHA-256 manifest covers the Lean inputs. A hash match alone does not check a theorem.

现有证明的体积、运行时间和模块依赖都超出常规单文件投稿方式能处理的范围。本分支独立保存完整源码供复核，未改动平台的检查器。哈希相同只说明输入一致，定理是否成立仍以 Lean 内核检查为准。
