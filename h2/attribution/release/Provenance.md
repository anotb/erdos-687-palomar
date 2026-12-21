# 证明与依赖复核

## 数学改动

本版复用 H2 的有限覆盖、Buchstab 树、同步、格点和纤维计数。替换依据是 `Effective-H2.tex` 第 5–8 节与 `H2-Lean-Substitution.md`。下面的模块名指源码包 `src/` 中的文件，声明均在 `Jacobsthal` 下，除非另注。

**核与实轴。** 对 \(f\ge2\) 的实非主 Dirichlet 特征，令 \(X=4 f^2\)，
\[
 S(t)=\sum_{1\le j\le\lfloor1/t\rfloor}(1-jt)^2,\qquad E(t)=S(t)-1/(3t).
\]
`EffectiveKernel` 对固定地板值作差分，在 \(t=1/n\) 处用 \(-1/2+1/(6n)\) 拼接，得到整个正半轴上的单调性以及 \(-1/2\le E\le0\)。`EffectiveConvolution` 用 \(1*\chi\) 在平方上的下界，包含 \(\chi(p)=0\) 的情形。与蓝图的 \(X=16f^2\) 不同，本版在较短支撑上对所有平方权重精确求和。非主性推出 \(f\ge3\)，故
\[
 \sum_{1\le j\le2f}(1-j^2/(4f^2))^2
 = 16 f/15-1/2-1/(240 f^3) \ge 7f/8 .
\]

`EffectiveAbel` 用前缀和界 \(f\) 在有限截断上把余项压到 \(f/2\)，超过 \(X\) 的核项为零。`EffectiveSeries` 从 Abel 公式与解析延拓的积分表示证明普通部分和在 1 处趋于 \(\Re L(1,\chi)\)，没有使用绝对收敛。故 \(7f/8\le X\Re L(1,\chi)/3+f/2\)。`EffectiveRealGap` 用显式导数界 \(72\log^2(f+2)\)，远离 1 时直接比较。`EffectiveGap` 用 \(\log(f+2)\le\log(3f)\) 和 \(\log^2(3f)\le3f\) 得
\[
 \Re L(1,\chi)\ge 9/(32f),\qquad
 L(\beta,\chi)=0,\quad \beta\in\mathbb R,\quad\beta<1
 \ \Longrightarrow\ 1-\beta\ge 1/(256 f\log^2(3f))\ge 1/(4096 f^2).
\]
下游只需要蓝图 E0 末项。两个界都不要求实零先处在指定窄条内，也不宣称回收原来的半次幂界。

**选择与降导子。** `JacobsthalPageChoice` 由 `zeroFreeRegion` 和 `landau_two_characters` 直接证明选择的一致性。`EffectiveUniform` 证明条带可收窄至任意充分大的整数 \(j\) 对应的半径 \(1/(j+1)\)。对这个半径，门槛统一于所有合法的 Page 选择。导子为正时，两次选择都必须定位同一条零点，因此对应的 `profile` 相等。导子为零时，不需要假设占位特征相同：`LayerAt` 从初层稀少推出导子为正，`EndAt` 的前提则已包含正性。

复核外部输入时，先在 `vendor/H2ANT/` 核对以下三条链：

- `DirichletLFunctions/ZeroFreeRegion.lean` 的 `zeroFreeRegion` 允许一个简单实零。`landau_two_characters` 用普通 ζ 的实轴对数导数界、四特征非负性和同一个 \(\delta\)，取 \(c_L=\delta/32\)，只排除两条不同本原实特征同时过近。它不为单个例外特征提供零距。
- `PrimeDistribution/CharacterSqrtLogRectangle.lean` 的 `nonprincipal_psi_sqrtLog_explicit` 经 `nonprincipal_psi_balanced_explicit` 保留 `rightmostPerronZeroSum`。本地 `JacobsthalExplicit.retained_cost` 将其与同一带号实零项比较，再由 `JacobsthalPsiAP` 做特征平均。
- `PrimeDistribution/PrincipalCharacterMainTerm.lean` 的 `principal_psi_sub_linear_uniform_exp` 经 `abs_psi_sub_id_uniform_exp` 回到普通 \(\psi\) 的 `abs_psi_sub_id_le_exp`。线性筛另用普通 \(\theta\) 的 `abs_theta_sub_id_le_exp`。均不要求把无界导子族的例外项吸收到误差里。

记 \(L=\log m\)。选择时只有 \(f\le\exp(L^{.4})\)。`EffectiveLayer` 先以 \(m/L\) 归一，由初层上界 \(1/500\) 得衰减乘期望至少 \(997/1000\)。仅在期望大于 \(1/2\) 后才得到 \(f\mid2A\)，允许缺失因子 2。此时 \(f\le 2\exp(L^{.04})\)。`JacobsthalSeparation` 给
\[
 \lambda=1-\beta\ \ge 2^{-14}\exp(-2L^{.04})\ \ge\exp(-3L^{.04}).
\]
`Window.fixed_scale` 从窗口数值条件证明 \(\lambda m\ge\exp(.99L)\)。`JacobsthalBuffer`、`JacobsthalPositiveEstimate` 和 `JacobsthalTotalBudget` 用的是降阶后的比较，最窄的素数余项比较保留了正系数及 \(.05>.04\) 的差距。

**沿路径的常数。** `JacobsthalStopRow` 中 \(s=.98\cdot1.04=1.0192\)，用积分比较得到 \(\sum_{n\ge1}n^{-s}\le 54\)，从而 \(4^s\sum_{n\ge1}n^{-s}\le1024\)。对非负单步费用 \(D\) 直接选 \(\alpha=1/(3+4096D)\)，有 \(D\alpha^{1.04}\le1/4096\)。于是 `4 * Schedule.total D α ≤ 1`。`Inputs.stopped_three` 把能量放大倍数限制在 \(e<3\)，相应路径原子界的系数可取 6。`EffectiveRoutes.rootTolerance` 用路径代价与同步容差之积除以 96。

**固定常数与有限范围。** `EffectiveRoutes`、`EffectiveCenter` 先固定 \(\rho_*=1/64000,\ \delta=\rho_*/80\)，把同步得到的正容差转成根部预算。固定指数时允许 \(O(1+\eta(\log L)^2)\)，没有假设该量是 \(o((\log L)^2)\)。`EffectiveLayer` 只需 \(\lambda L\le1/300\)，给出正层归一质量至少 \(1/2\)。`EffectiveEnd` 保留原总重 \(16e^2+1\le145\) 和原来的 \(1/36\) 适用条件，末端覆盖的上界为
\[
 147(2/64000)+1/1000=179/32000<1/2 .
\]
这解释了与参考短稿采用不同纤维常数和 \(\rho_*\) 的原因。

设 \(d\) 是使 \(1/(d+1)\) 适用于中心同步的整数。`Effective.Cutoffs.Valid` 要求 `CenterAt`、`LayerAt`、`EndAt` 分别从 \(M_1,M_2,M_3\) 起成立；后两者必须使用同一个 Page 族。三个条件都不以待证的 \(h(k)\) 上界为输入。`cutoffs_exist` 在 Lean 内证明这些条件有共同见证。`effective_from_cutoffs` 以它们为参数给出以下整数公式：
\[
 i=1080(d+1),\quad c=1/(2i+2),\quad
 T=\max(4^{4^{64+6(i+1)}},M_1,M_2,M_3),\quad C=4^T+1,
\]
其中 \(k\ge T\) 时可取系数 1。`EffectiveFinite` 中的 `Jacobsthal.finite_upper` 取全容斥，每个子集的计数误差至多 1，主项至少为长度乘以 \(2^{-k}\)，总误差至多 \(2^k\)，故长度 \(4^k+1\) 已够。小范围用 `lengthScale_one_le` 消化 \(k=1,2\) 的边界。`all_k` 另用更弱的指数把所有参数合为 \(N=3+(2i+1)+T+(4^T+1)\)。

## 有效性的边界

实零下界和指数有统一数值常数。`EffectiveWindow` 的塔形门槛只负责窗口、根部、初层和末端尺度的简单比较，不能替代 \(M_1,M_2,M_3\)。`cutoffs_exist` 仍通过 `eventually_atTop` 取得这些见证。`EffectiveRecipe` 用有理数计算 `d`，`depth_eq` 证明它等于实数容差倒数的上整。指数不需要输入任何特征、零点、实数函数或筛起点。证明没有从零开始提取 \(M_1,M_2,M_3\) 的算法。

### 容差分母的来源

令 \(m(a,b)=(b-a)/(2(a+b))\)。`JacobsthalSlabMass.slab_rate` 用 \(\log x\le x-1\) 证明这个有理表达式不超过原来的 \((\log((a+b)/2)-\log a)/2\)。下表说明 `EffectiveRecipe` 与主证明的对应关系。

| 次序 | 源文件与选择 |
| --- | --- |
| 线性筛 | `JacobsthalFactorialDecay` 取 \(F=\exp(\exp 2+6)\)。`JacobsthalConcrete` 取 \(S=12F+9(2e^\gamma)+8\)。`JacobsthalBalance.Data.natural_inputs` 需要满足 `eventually_floor`、`eventually_tiny`、`far`、`main` 的共同整数起点 \(H\ge\max(16,S)\)，再取 \(K=10000H+(H+2)(2H)^2\,4^{3H}\)。这里的 \(H\) 仍需上游模数。 |
| 路径代价 | `EffectiveRoutes` 取 \(P=2/(m(.27,.28)m(.361,.364))\)，\(r=.05\cdot10^{-7}/(2P)\)。`panel_additive` 保留 \(P(E+89K+543)\)，`route_absolute` 待 \(89K+543\le r\ell^2\) 后以 \(E\le r\ell^2\) 得费用 \(\le .05\cdot10^{-7}\ell^2\)。这样 \(H,K\) 只影响起点，不影响指数。 |
| 内部暴露 | `JacobsthalTouchSupply` 取 \(p=\lceil 1/u\rceil\)，长度 \(2p+1\)。`JacobsthalSuffix` 从 1 起，每次将当前区间上限移至中点，乘以对应的 \(m\)。`JacobsthalTouchRow` 先用 \(u=1/4\) 得到供给，与 \(m(.25,.28)\) 相乘得到 \(b\)；再用 \(u=1/(4s)\)，其中 \(s=4\cdot10^9/b\)，得到供给除以 \(2\cdot10^8\) 的速率 \(v\)。 |
| 中心 | 固定 \(\rho_*=1/64000,\ \delta=\rho_*/80\)。`JacobsthalRootAccess` 和 `JacobsthalInterior` 给 \(q=m(.25+\delta/2,.25+\delta)/2\)。`EffectiveCenter` 取 \(\epsilon=\min(q/2,\rho_*/4,v(q/2)(\rho_*/2))\)。 |
| 同步 | `JacobsthalBridgePair`、`JacobsthalBridgeLaw` 和 `JacobsthalJoint` 给 \(g=m(.154,.156)m(.157,.160)/(2\cdot10^8)\)。`JacobsthalSynchronized` 取 \(z=\min(1/2,\epsilon/4,g\epsilon/4)\)，`EffectiveRoutes` 取容差 \(\tau=rz/96\)。最后可取任意整数 \(d\) 使 \(1/(d+1)\le\tau\)，证明内取 \(d=\lceil1/\tau\rceil\)。 |

`EffectiveNumeral` 对第一次 \(u=1/4\) 的供给估计为至少 \(10^{-54}\)，故第二段长度 \(n\le10^{68}\)。每个二分步的质量至少 \(2^{-(n+300)}\)，所以 \(v\ge 2^{-(n+300)n}/(2\cdot10^8)\)。经中心、同步和路径代价得到 \(\tau\ge2^{-(n+300)n}/10^{100}\)。上整后 \(2160(d+1)+2\le2^{(n+300)n+400}\le2^{10^{140}}\)。指数取 \(2^{-10^{140}}\) 即可，无需展开整个递推。

`CenterAt` 要统一过所有剩余类表和允许的中心高度；`LayerAt` 对所有几何参数与表成立；`EndAt` 还统一过所有有限覆盖素数集。不能靠有限几个宽度的成功数值试验来推断这三个起点。

复核时应区分两类上游输入。`Linear.concrete` 用线性筛的阶乘衰减、普通 PNT 的 `abs_theta_sub_id_le_exp` 和 Mertens 估计。`fixed_layer`、`fixed_end` 通过带号显式公式、截断、矩形及总重估计给统一门槛。普通 PNT 用到固定的去极点 ζ 函数在有界矩形上的非零性、连续性与紧致性（`PrimeNumberTheorem.zeta_small_im_zeroFree_and_bound`）；这不是在无界导子族中选择未知例外特征的 Siegel 论证，但该声明也没有输出有理数网格证书。要进一步交付无参数数值提取器，需要给这些固定函数以及筛、同步和余项比较的各个 `eventually` 输入分别配定量模数。只检查公理或定理名称不能证明这样的提取器存在于代码中。

## 源码与审计

基线为 Lean `4.36.0`（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`），Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。原 H2 记录的 Goldbach 证明仓基线为 `db8f5430ed530c5e27ef5c3cd4e66cd443203cff`。上游包括 lixiang90 的 `AnalyticNumberTheory-Lean`、`MontgomeryVaughan1973ExplicitBrunTitchmarsh` 和 `Conjectures.Erdos.EpsMrtMajorArc`。使用的文件以 `vendor/origins.sha256` 的原始散列和 `vendor/modules.sha256` 的实际编译散列为准。

本地 373 个源文件（含审计）以外，`vendor/` 提供 25 个 `Conjectures`、10 个 `AnalyticNumberTheory` 和 66 个 `H2ANT` 模块。`Prepare.ps1` 沿用原 H2 的命名空间隔离：一支保留 `AnalyticNumberTheory`，另一支改名 `H2ANT`，避免同名声明冲突。只在独立副本内裁剪：

- `ZeroFreeRegion` 去掉整节 `SiegelTheorem`。`ArithmeticProgressions` 去掉一致 Siegel–Walfisz 部分。原文件介绍中仍有历史文字，不是 Lean 声明。
- `BombieriVinogradovSmallConductors` 只取初等对数指数吸收引理。`PrimitiveConductorBlockSums` 只取单特征零点、计数和显式公式所需的定义与引理，不加载族平均的依赖树。
- 编译使用的 `PageRegion` 仍含更一般的 Page 定理；审计明确拒绝它进入目标的实际证明。源码导入、内核证明项的依赖、导出文件的声明清单是三种不同的检查。
- `import Mathlib` 会加载 `Mathlib.NumberTheory.SiegelsLemma`，这是整数矩阵小解的引理，与 Dirichlet 实零无关。环境检查精确区分该模块；`h2` 的证明闭包不允许包含它，声明名检查也没有例外。

`JacobsthalAudit` 对本地全部定理（含生成的辅助定理）查传递公理；再分别从 `Jacobsthal.h2` 和 `Jacobsthal.numeric_intervals` 广度优先遍历内核声明的类型与证明体，显式要求核、实轴、Landau、带号素数、选择一致性和固定参数步骤。日志中 `Required H2 dependency:` 和 `Required Numeric dependency:` 后面是从对应根到该声明的一条最短路径。数字版还检查分母上界和全容斥。`Replay.py` 只导出顶层结论，不把零距引理作为额外根。它独立检查导出项的类型标签、必达声明、禁项及三个标准公理 `propext`、`Classical.choice`、`Quot.sound`。声明流和逐项散列随验证记录提供，回放使用 Lean 自带的内核检查器。

## 2026-12-15 复验

两次从空输出目录开始编译的 101 个外部项目模块，文件散列和 `.olean` 散列逐项一致。最终编译另含 10 组本地证明和 1 个审计模块，`Verified 112 modules`。原版 `JacobsthalBase`、`JacobsthalIntervals`、`JacobsthalScales` 的源码散列保持不变，`JacobsthalUnconditional` 只增加导入并替换 `h2` 证明体。

| 检查 | 结果 |
| --- | --- |
| 本地 10 组 | 2,754 条定理声明（含生成项），公理白名单通过 |
| `h2` | 84,608 条声明，2,600 个模块，42 个必达点 |
| `numeric_intervals` | 84,660 条声明，2,602 个模块，46 个必达点 |
| `leanexport` | 10 个根，85,750 条声明，45 个额外必达定理，禁项 0，公理恰为三项 |
| `leanchecker --from-export` | `Lean default kernel accepts the solution`，退出码 0 |

`proof.jsonl` 共 788,897,620 字节，SHA-256 为 `59d7f0d6aa3a01b2884b9773a5ee2fa55996476eb45b57f467e6064fc4529eba`。`verification/closure.tsv` 是四个项目命名空间的 4,137 条声明，并非所有标准库声明。`Jacobsthal.Obstruction.centerExponent._proof_1` 是其中唯一带 `Obstruction.` 前缀的辅助名，核对类型为 `Nat.AtLeastTwo (1 + 1)`，证明为 `Nat.instAtLeastTwoHAddOfNat 1`，不引用 `Obstruction` 结构本身。带 `exceptionalTerm` 的项是刻意保留的带号项。回放使用 Lean 官方内核，不是第二套内核实现，也不是对所有有效模数的提取检查。

本地研究材料，未作对外发布或许可判断。保留各上游版权说明与所附许可；再分发前需单独核对所有来源。本次数学证明与 Lean 形式化主要由 AI 系统完成（primarily by AI systems），人类负责选题、组织与核验安排。旧版的独立复核记录不自动适用于本版本。
