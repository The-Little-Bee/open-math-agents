# A234451 的 Lean 证明 · 已证范围与剩余 53 例

[English](README.md) · [H1 和 H2](proof/Complete.lean) · [H3 进展](proof/Further.lean) · [53 组分拆](witnesses.csv) · [两步素性证明](proof/QuickCheck.lean)

在 $15{,}000 < n \le 66{,}328$ 的 51,328 个整数中，Lean 已无条件证明其中 **51,275 例**，连续覆盖 15,001 至 51,358。对这些已证的 $n$，存在正整数 $k,m$ 和自然数 $e$，满足

$$
k+m=n, \qquad 3\varphi(k)+\varphi(m)=6e, \qquad 2^e+3\text{ 为素数}。
$$

这里处理[孙智伟的 OEIS A234451](https://oeis.org/A234451) 中加三的情形。剩余 53 例已有分拆，两个新增大数的素性还未在 Lean 中完成证明。无界问题仍然开放。我们不主张首次完成数值验证。

| [AaronChapman 的归约](https://github.com/lefttosolve2/open-math-agents/pull/260481) | 范围 | Lean 定理 |
|---|---:|---|
| H1 | 15,001–25,000 | [`CertifiedBands.first`](proof/FiniteBands.lean) |
| H2 | 25,001–50,000 | [`CertifiedBands.second`](proof/Complete.lean) |
| H3 初段 | 50,001–66,328 的 16,328 例中已证 16,275 例 | [`Further.covered`](proof/Further.lean) |
| 连续已证区间 | 15,001–51,358 | [`Further.initial`](proof/Further.lean) |

连续区间定理只要求 $n$ 落在表中最后一行的范围内。`Further.rest_iff` 证明 H3 等价于解决清单里的 53 例和所有 $n>66{,}328$ 的情形。本分支供独立复核和学习，未经上游平台验收或数学审阅。

## 从一个数看证明

取 $n=51{,}359$。令 $k=33{,}379$、$m=17{,}980$，两者之和正好是 $n$。它们的欧拉函数值分别为 32,200 和 6,720，于是 $3\cdot32{,}200+6{,}720=103{,}320=6\cdot17{,}220$。还要证明 $2^{17220}+3$ 为素数，这一步占去了主要计算时间。

[KnownData.lean](proof/KnownData.lean) 列出五个已证素数未覆盖的 53 个数。[逐例表格](witnesses.csv) 直接解码自 [TailData.lean](proof/TailData.lean) 的分拆表，其中 47 例使用指数 17,220，另 6 例使用指数 8,739。定理 `Further.withTwo` 说明一旦补齐两个素性证明，这 53 例便可全部解决。这里没有声称每个数只有这一种分拆。

**未完成的工作。** 文件名以 `Seg8739x` 和 `Seg17220x` 开头的 92 个模块独立存放了新增证书的算术步骤。停止时共核验 995 / 1,055 步，涉及指数 8,739 的第 1 至 374 步和指数 17,220 的第 61 至 681 步。后者前 60 步未完成核验。两条链均未合成最终素性定理。已证结果的重放不依赖这 92 个文件。

## 怎样复核

只需下载这条独立分支。大文件都是含整数数据的 Lean 源码，仓库中不提供预编译的证明对象。

```sh
git clone --single-branch --depth 1 --branch a234451-lean https://github.com/The-Little-Bee/open-math-agents.git A234451
cd A234451
python replay.py data
```

使用 Git 和 Python 3.10 或更高版本。部分系统需将 `python` 换为 `python3`。上面的命令只依赖 Python 标准库，会检查源文件哈希、清单和分拆表，并用试除法复算 53 组欧拉函数等式。这一步不判断大数的素性。

要重放 Lean 证明，先安装 [elan](https://github.com/leanprover/elan)。仓库固定了 Lean 4.33.1 和 [Mathlib 的具体提交](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)。在仓库根目录执行以下命令。

```sh
lake exe cache get
lake env python replay.py demo
lake env python replay.py full
```

首次运行 Lake 可能要下载依赖。`demo` 依次证明 5,307,481 和 106,977,948,157 为素数。`full` 完整运行可能需要数小时。脚本逐模块启动单线程 Lean 进程，关闭异步处理，建议给 Mathlib 留出磁盘空间，并保留数 GiB 的可用内存。如果在自己的机器上中途停止，可用 `lake env python replay.py full --resume` 续算。默认重新核验，不要使用从别人那里拿来的 `.replay/` 缓存。已有相同版本的依赖时，也可使用 `python replay.py demo --lean /path/to/lean --packages /path/to/.lake/packages`。

可将 `demo` 换为 `h1` 或 `h2` 复核中间模块及其依赖。`full` 重放所有已证结果，包括 `Further.rest_iff` 与带有两个素性前提的 `Further.withTwo`。检查 `#print axioms` 列出的公理，允许的集合仅为 `propext`、`Classical.choice` 和 `Quot.sound`。脚本遇到额外公理或关键定理缺少公理报告时会失败。

## 怎样读代码

1. [BandData](proof/BandData.lean) 和 [Bands](proof/Bands.lean) 用强归纳证明欧拉函数表正确，再按二叉树遍历各组分拆。[Tail](proof/Tail.lean) 扩展了表的范围。验证等式时会同时找出它对应的指数。
2. [Scalar](proof/Scalar.lean) 在模候选数 $N$ 的自然数运算中，用雅可比坐标逐位倍点或加点。给定已证素数 $r$，检查 $(r-1)Q=-Q$ 和最后一个最大公因数条件。由于每一步的分母都含前一步的分母作因子，末端互素就保证了每个素因子上沿途分母都非零。[Chunk](proof/Chunk.lean) 核对分段边界的三个坐标及已处理的二进制前缀。
3. [Bridge](proof/Bridge.lean) 把整段运算约化到每个素因子对应的有限域。只用曲线的光滑点群，因此允许带结点的曲线。若 $N$ 为合数，就存在素因子 $p\le\sqrt N$，使这个群中出现一个阶为 $r$ 的点。[PointOrder](proof/PointOrder.lean) 给出群大小上界 $2p+1$，与已核验的不等式 $(r-1)^2>4N$ 矛盾。
4. [BasePrimes](proof/BasePrimes.lean) 和 [LastPrime](proof/LastPrime.lean) 把 108 个算术模块合成六个素性定理。每条链末端的小素数由 `norm_num` 证明，大数运算由 `decide +kernel` 复算。[Sanity](proof/Sanity.lean) 包含坐标被改动、位数错误、分母不可逆等反例测试。

例如 `Seg8739x1x10.lean` 表示 $2^{8739}+3$ 的证书第 1 至 10 步。建议先读[两步小例子](proof/QuickCheck.lean)，再看大段数据。[来源和署名](SOURCES.md)说明了证书如何转换，以及这套证明与 Left to Solve 的关系。
