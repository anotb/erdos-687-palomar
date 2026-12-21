# Jacobsthal H2：紧支撑核与固定指数

这里的 \(h(k)\) 是所有满足 \(\omega(n)\le k\) 的正模数的 Jacobsthal 函数的最大值，长度为 \(m\) 的区间取 \(a,a+1,\ldots,a+m-1\)，允许 \(a<0\)。对每个 \(k\ge1\)，目标为

\[
 h(k) \le C k^2 \exp(-c(\log\log k)^2),\qquad c,C>0 .
\]

这是一般 Jacobsthal 函数的 H2 界，不是 H1 或 Erdős #1204、#1210 的结论。

## 从哪里读

| 入口 | 内容 |
| --- | --- |
| [JacobsthalBase](src/JacobsthalBase.lean)、[JacobsthalIntervals](src/JacobsthalIntervals.lean) | 覆盖与互素区间的等价、有限上界、`jacobsthal_max`、`jacobsthal_eq_sup`。 |
| [JacobsthalUnconditional](src/JacobsthalUnconditional.lean) | 保留 `Jacobsthal.h2`、`superlog`、`interval_saving` 的原类型。`Target` 在 [JacobsthalScales](src/JacobsthalScales.lean) 定义。 |
| [EffectiveGap](src/EffectiveGap.lean) | `compact_lower` 与 `zero_gap`，任意实非主特征，无需本原性。 |
| [EffectiveWindow](src/EffectiveWindow.lean)、[EffectiveFixed](src/EffectiveFixed.lean) | 在选定容差下逐点控制根、初层和大素开销；三个上游门槛与指数的依赖次序。 |
| [EffectiveRoutes](src/EffectiveRoutes.lean)、[EffectiveRecipe](src/EffectiveRecipe.lean) | 将筛误差作为加法项吸收，指数只需无参数的有理运算、自然数上整、有限递归。 |
| [EffectiveFinite](src/EffectiveFinite.lean)、[EffectiveAll](src/EffectiveAll.lean) | 全容斥得 \(h(k)\le 4^k+1\)；`fixed_rate_all`、`explicit_rate`、`all_k`、`all_intervals`。 |
| [EffectiveNumeral](src/EffectiveNumeral.lean) | `numeric_bound` 与 `numeric_intervals` 把指数写成 \(2^{-10^{140}}\)。后者只用标准数值、`Real.exp`、`Real.log`、`Nat.primeFactors` 和 `Int.gcd`，不需要相信自定义的 \(h\)。 |
| [JacobsthalAudit](src/JacobsthalAudit.lean)、[Replay.py](Replay.py) | 从证明项追依赖；另在导出的声明流里检查根、必达定理、禁项与公理，调用内核回放。 |

首选复核 `numeric_intervals`。存在整数 \(T\)，对每个 \(k\ge1\)、正模数 \(n\) 满足 \(\omega(n)\le k\)、每个整数 \(a\)，存在整数偏移 \(j\ge0\) 满足 \(\gcd(a+j,n)=1\)，且
\[
 j<C_k k^2\exp(-2^{-10^{140}}(\log\log k)^2),\qquad
 C_k=\begin{cases}1& k\ge T,\\4^T+1& k<T.\end{cases}
\]
`explicit_rate` 保留稍强的指数 \(1/(2160(d+1)+2)\)，其中 \(d\) 是 `Recipe.depth`。`all_intervals` 另给一种单参数表述，取 \(C=N,\ c=1/(N+1)\)。

零距和指数有统一数值常数。\(T\) 取显式窗口门槛与三个上游宽度门槛的最大值。三个门槛在 Lean 中有存在证明，没有直接给出数值或无参数提取器。细节见 [Provenance.md](Provenance.md)。由于中间整数极大，不建议执行 `#eval` 展开整个公式。

## 离线回放

将 `Jacobsthal-H2-effective-offline.zip` 完整解压到一个空目录。在该目录用 Windows x64 PowerShell 运行：

```powershell
.\Verify-Offline.ps1
```

脚本先逐文件核对 `SHA256SUMS.txt`，再从空目录用包内的 Lean 4.36.0 `leanchecker.exe --from-export` 检查 `proof.jsonl`。不需要 Python、Lake、Mathlib、项目 `.olean` 或联网。成功标志为 `Lean default kernel accepts the solution`，随后脚本打印 `Independent replay passed.`。也可用 `-Checker` 指向自己信任的同版本检查器。

如有 Python 3.10+，可以独立检查导出文件的散列、声明和公理清单，或改用其他平台上的同版本 `leanchecker`：

```powershell
python -B Replay.py --inspect-only
python -B Replay.py --checker ./bin/leanchecker.exe
```

离线包只附入口源码供阅读，不是源码包。包内清单只用于发现损坏；分发时还应从独立渠道核对外层 ZIP 的 SHA-256。`verification/` 记录本次构建所用版本、源码指纹、声明清单、编译与回放结果。回放检查导出的证明项；要核对源文件如何生成这些项，需要重新编译。

## 源码复编

在源码包根目录用 PowerShell 7。准备工具根目录 `$envRoot`，其下有 `tools/lean-4.36.0-windows/bin` 和 `h2-4.36/lean`。后者的 `lean-toolchain`、`lake-manifest.json` 应与 `vendor/` 锁一致，且有已编译的 Mathlib 及其 Lake 包依赖，位于 `.lake/packages/<包>/.lake/build/lib/lean`。`vendor/` 已包含本题所需的全部非 Mathlib 项目依赖源码，无需旧 H2 缓存、Goldbach 的 `.olean` 或原工作台。

```powershell
$envRoot = (Resolve-Path ../../env).Path
.\Check.ps1 -EnvRoot $envRoot -BuildDir ./build -Join
.\Export.ps1 -EnvRoot $envRoot -BuildDir ./build
.\Pack.ps1 -EnvRoot $envRoot -BuildDir ./build -Destination ./release
```

`build` 和 `release` 首次使用时必须为空或尚不存在。`Check.ps1` 用 `-j1`，关闭隐式参数推断，本地证明警告视为错误。`-Join` 将本地源码按 `order.txt` 的依赖顺序拼接，每个文件独立作用域，移走组内 `import`，审计单独编译。`joined/map.txt` 的三列是编译组、行号偏移、原模块；组内行号减偏移即原行号。去掉 `-Join` 并换空目录可逐文件编译。

也可先 `-DependenciesOnly`，随后在同一目录用 `-Resume -Join` 接续。每次接续都重新核对已生成前缀的源码与产物 SHA-256；脚本拒绝复用来源不明的版本。这里“冷编”指从空输出目录编译全部本题和 `vendor/` 代码，编译器与锁定的 Mathlib 包仍是工具基线。`--from-export` 才是连 Mathlib 环境也不加载的内核复核。

`Prepare.ps1` 只用于在原工作台重建依赖切片和来源记录，不是上面任何一步的前置命令。`Dev.ps1` 是本地迭代工具，使用过开发缓存，不进入交付包。
