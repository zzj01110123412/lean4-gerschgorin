# Gerschgorin 圆盘定理

在 VS Code 中选择「文件 → 打开文件夹」，打开包含本文件和 `lakefile.toml` 的 **Gerschgorin** 文件夹。先打开 [Defs.lean](Gerschgorin/Defs.lean)，再打开 [Proof.lean](Gerschgorin/Proof.lean)。将光标移到证明中的某一行，在 Lean Infoview 中观察该步的目标。

## 第一步 · 定义行圆盘

给定复方阵 A，第 i 行的圆心是对角元 Aᵢᵢ。删去这一项后，把其余元素的模相加，得到半径 rᵢ。代码中的 `Finset.univ.erase i` 正好表示除 i 外的全部列指标。

- `radius A i` 是半径 rᵢ。
- `disc A i` 是满足 ‖z − Aᵢᵢ‖ ≤ rᵢ 的所有复数 z 组成的集合。等号意味着圆周也包含在内。
- `region A` 是这些闭圆盘的并集。`mem_region_iff` 把并集成员关系改写为存在一个满足不等式的行指标。

## 第二步 · 证明

[Proof.lean](Gerschgorin/Proof.lean) 中的 `eigenvalue_mem_region` 以 `Module.End.HasEigenvalue A.toLin' z` 为假设。这里 `A.toLin'` 把矩阵视为作用在列向量上的线性映射。

取非零特征向量 v，选取使 ‖vᵢ‖ 最大的下标 i。由于至少有一个分量非零，‖vᵢ‖ > 0。引理 `mem_disc_of_max` 处理这一行的估计。

$$
(z-A_{ii})v_i=\sum_{j\ne i} A_{ij}v_j,\qquad
|z-A_{ii}|\,|v_i|\le\sum_{j\ne i}|A_{ij}|\,|v_j|\le r_i|v_i|.
$$

约去正数 |vᵢ|，就得到 z 属于第 i 个圆盘。项目直接证明了这个估计和主定理。

## 第三步 · 应用

[Example.lean](Gerschgorin/Example.lean) 将结论展开为二阶矩阵的两个不等式。例如矩阵 [[3, 1], [2, 8]] 的每个特征值都满足 |z − 3| ≤ 1 或 |z − 8| ≤ 2。

## 本机验证

[Gerschgorin.lean](Gerschgorin.lean) 是项目入口。Lean 与 mathlib 均固定为 v4.19.0。安装 [Elan](https://github.com/leanprover/elan) 和 Git 后，在项目根目录执行以下命令。工具链与缓存不随仓库分发。

```sh
lake exe cache get
lake build
```

[英文说明](README.md)中提供了完整的复现步骤和公理检查方法。

## 第四步 · 第二圆盘定理

[Second.lean](Gerschgorin/Second.lean) 中的 `Gerschgorin.second` 将指标分成选中组 s 与其补集 sᶜ。假设两组闭圆盘的并集不相交，则选中区域中恰好有 s.card 个特征值，按代数重数计。组内圆盘可以重叠，跨组相切则不满足假设。

例如对角矩阵 diag(2, 2, 7) 的前两个圆盘都是单点 {2}，第三个是 {7}。前两盘的并集只含一个不同的值 2，但 2 是二重根，所以计数是 2。

证明分为三部分。

1. [Roots.lean](Gerschgorin/Roots.lean) 定义 `eigenCount`。特征多项式的根用多重集表示，筛选区域内的根时保留重复次数。
2. [Counting.lean](Gerschgorin/Counting.lean) 证明计数不变。将根按任意顺序列出，固定其中哪些位置属于第一组。满足这一分配和特征多项式分解的参数与根元组构成紧集，投影到参数轴后仍为闭集。只有有限种位置分配，因此满足某一计数条件的参数集合和它的补集都闭。由区间的连通性，根数恒定。这个论证无需假设各根能连续编号。
3. [Second.lean](Gerschgorin/Second.lean) 保持对角元不动，把其余元素乘以 t ∈ [0,1]。每个变形后的圆盘都包含在对应的原圆盘内。由第一定理，所有根始终位于这两个固定的紧集之中。在 t = 0 时直接数对角元，在 t = 1 时便得到原矩阵的结论。

若已知选了 k 个指标，并且每个选中的圆盘都与每个未选中的圆盘不相交，可直接使用 `Gerschgorin.second_of_pairwise A s hk h`。其中 `hk` 证明 `s.card = k`，`h` 证明跨组圆盘两两不交。若已知两组并集不相交，使用 `Gerschgorin.second A s hd` 即可。
