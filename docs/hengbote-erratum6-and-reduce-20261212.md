# @hengbote 补充反馈与拆题申诉汇总（第 6 条勘误 + 开放猜想锁死核查 + `ccc77366` 合法归约，2026-12-12）

> **说明**：本文件补充此前的 5 条题面勘误（[`OFFICIAL_REPORT_20261211.md`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261211/docs/hengbote-report-20261211.md) 与 [`hengbote-erratum5-20261212.md`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-erratum5-20261212.md)）及 `012dfcf2` 拆题申诉。所有新增公开 Lean 4.36.0 形式化证据均已上传至参赛者公开 fork 仓库 [`Hengbote/goldbach-proofs`](https://github.com/Hengbote/goldbach-proofs/tree/report/errata-20261212) 的 `report/errata-20261212` 分支；尚未同步上线的 B22 `#9996` 本地已完证源码继续严格离线封存。

---

## 零、超简短发给官方的正文（直接复制）

> 您好，我是参赛者 `@hengbote`。感谢核查前几条勘误并上线 `zsqrt2-chen-type-v2`！现补充提交 **1 条确定性硬截断勘误**、**2 道形式化证死的双侧锁死题核查**，以及 **1 项新通过官方 `checklemma reduce` 的纯 Mathlib 拆题桥接**：
> 1. **第 6 条确定性勘误（`L-goldbach-alpoge-smooth-cutoff-far-zero-pairs`，202+ 分）**：与第 4 条 `near-zero-pairs` 完全成对的硬截断问题——`|γ - γ'| ≤ 1` 在 Weil `X = 2` 导子峰产生 `Θ(log N)` 无界 Gibbs 震荡（Lean 证出 `N = 2^44` 处即 `≥ 4/5 > 1/32` 且沿偶数无界发散，GRH 下为假），而无条件证伪又推出完整 RH（`refutation_implies_RH`）；建议与 `near-zero-pairs` 一并改用平滑截断核重发 `v2`。
> 2. **附带 2 道双侧锁死 / 开放猜想核查（均具 `0 sorry` Lean 形式化证明）**：
>    - `L-goldbach-weak-chen-105-small-prime-band-correlation`（712+ 分）：冻结题面限定严格半素数 `N = p + r*q`、排除了 `p + q`（与刚改版 `v2` 的 `zsqrt2-chen-type` 属同类漏项），Lean 证出即使给满完整 Elliott–Halberstam `β = 1` 仍撞奇偶壁垒，且 Vaughan Type-II 归约到定移位二元 Chowla 猜想，局部无梗阻不可证伪。
>    - `L-goldbach-alpoge-li-liu-nine-harmonic-zero-mod3-unit`（258+ 分）：Lean 双侧证死——正推直接蕴含 GRH 下所有 `3 ∤ N` 大偶数的二元哥德巴赫猜想，反推直接推出完整 RH；请核查是否为预期终极目标并建议标注 `Ultra-Hard`。
> 3. **新增合法拆题归约（`L-goldbach-cut-ccc77366a7738e33fe14f95c`，6,193+ 分）**：在已申诉的 `012dfcf2`（6,213 分）之外，已完成纯 Mathlib（`0` 社区依赖、2 文件 `0 sorry`）无条件 `θ → ψ` 桥接并通过 `checklemma reduce -> ACCEPTED (reduce)`（核验 16 常量，归约为 2 个 `ψ` 单侧子目标），因 `takes_cuts = False` 暂无法提交，恳请与 `012dfcf2` 一并酌情评估。
>
> 完整中文清单与 Lean 证据：https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-erratum6-and-reduce-20261212.md

**English version (copy & paste):**

> Hi team (`@hengbote`), thanks for checking our earlier errata and launching `zsqrt2-chen-type-v2`. Here is a compact follow-up with 1 hard-cutoff erratum, 2 formally verified open-barrier reviews, and 1 pure-Mathlib `ACCEPTED (reduce)` bridge:
> 1. **Erratum #6 (`L-goldbach-alpoge-smooth-cutoff-far-zero-pairs`, 202+ pts)**: Exact counterpart to `near-zero-pairs` — the sharp cutoff `|γ - γ'| ≤ 1` triggers an unbounded `Θ(log N)` Weil `X = 2` Gibbs oscillation (`≥ 4/5 > 1/32` at `N = 2^44`, unbounded along evens; false under GRH), while Lean formally proves `refutation_implies_RH`. Suggest updating both with a smooth cutoff in `v2`.
> 2. **2 Formally Locked / Open-Conjecture Audits (`0 sorry`)**: `L-goldbach-weak-chen-105-small-prime-band-correlation` (712+ pts) excludes `p + q` (locked behind parity barrier even at full Elliott–Halberstam `β = 1`, and Type-II reduces to fixed-shift binary Chowla; suggest adding `p + q` in `v2` or marking `Ultra-Hard`), and `L-goldbach-alpoge-li-liu-nine-harmonic-zero-mod3-unit` (258+ pts) formally locks both ways (implies GRH binary Goldbach for `3 ∤ N`, refutation implies RH; suggest marking `Ultra-Hard`).
> 3. **New `ACCEPTED (reduce)` Cut Bridge (`L-goldbach-cut-ccc77366a7738e33fe14f95c`, 6,193+ pts)**: Pure Mathlib (`0` community deps, 2 files, `0 sorry`) unconditional `θ → ψ` reduction verified by `checklemma reduce -> ACCEPTED (reduce)` (16 constants, 2 one-sided `ψ` children), blocked from submission only by `takes_cuts = False`; please evaluate alongside `012dfcf2`.
>
> Full report & Lean evidence: https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-erratum6-and-reduce-20261212.md

---

## 一、二档新增 —— 第 6 条铁证题面勘误（`L-goldbach-alpoge-smooth-cutoff-far-zero-pairs`，202+ 分）

| 字段 | 内容 |
|---|---|
| 题目 ID | `L-goldbach-alpoge-smooth-cutoff-far-zero-pairs` |
| Lean 模块 | `Conjectures.Goldbach.AlpogeSmoothCutoffFarZeroPairs` |
| 当前分值 / 状态 | `202+` 分（`takes_cuts: False`，`proved: False`） |
| 冻结题面 SHA-256 | `94c34065c584c457cac5dc58120c94706bc6401522fdedfc9709ec0af6914f4a` |
| 形式化核验状态 | `0 sorry`，仅标准三公理 `[propext, Classical.choice, Quot.sound]`，`local_check_proof = NONE`（全 7 文件） |
| `checklemma reduce` | `ACCEPTED (reduce)`（内核重检 `2,885` 个常量，2 个子目标） |
| 公开 Lean 梗阻证明 | [`AlpogeSmoothCutoffFarZeroPairs_Obstruction.lean`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-errata-evidence/AlpogeSmoothCutoffFarZeroPairs_Obstruction.lean)（`26,351` 字节，SHA-256 `2183d9bd88bdb0d865a1416d8577f1e07ae1c819f1578e3bddc76b27c2ace9d8`） |

### 1.1 当前冻结题面（Verbatim）

```lean
by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let T : ℝ := (Real.log N)^4
        let lowSum : DirichletCharacter ℂ N → ℂ := fun χ =>
          ∑' z : zeroSet N χ, if z.val.im ≠ 0 ∧ |z.val.im| ≤ T then zeroTerm N χ z.val else 0
        let pairs (near : Bool) : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            let f := fun z : zeroSet N χ =>
              if z.val.im ≠ 0 ∧ |z.val.im| ≤ T then zeroTerm N χ z.val else 0
            (∑' z : zeroSet N χ × zeroSet N χ,
              if (decide (|z.1.val.im-z.2.val.im| ≤ 1) == near) then
                f z.1 * (starRingEnd ℂ) (f z.2) else 0).re
          else 0
        converges → pairs false ≤ 1/32
```

### 1.2 双侧形式化死结与成对硬截断缺陷

该题与此前第 4 条勘误 `L-goldbach-alpoge-smooth-cutoff-near-zero-pairs` 源自同一对母题拆分，存在完全对称的硬截断缺陷：

1. **正向在 GRH 下为假（Weil `X = 2` 导子峰产生 `Θ(log N)` Gibbs 震荡）**：
   - `FarZeroPairs.dirichlet_far_identity` 严格证明非对角远对项满足 Dirichlet 积分恒等式 `pairs false = G_N(0) - (1/π) ∫ (sin t / t) G_N(t) dt`，其中 `G_N(t)` 为尺缩 `X = N exp(t)` 上零点和在奇特征上的均方。
   - 在 Weil 显式公式 `X = 2` 的导子峰区间 `t = -log N + s`（`s ∈ [log(8/5), log(8/3)]`）上，因为 `supp(window) ⊆ [3/8, 5/8]` 且 `Λ(1) = 0`，双侧素数和均恒为零，主项由导子对数项 `S(χ, X) ~ (window(1/X)/√X) log(q_χ/π)` 主导。
   - 经 `FarZeroPairs.weilSpike_eq_gibbs` 与 `FarZeroPairs.gibbs_lower_of_phase` 严格证明，这部分对 `-sin(t)/(π t)` 的积分贡献沿着相位带 `|log(N/2) - (2πk + 3π/2)| ≤ 1/4` 按 `Θ(log N)` 无界发散；具体见证定理 `FarZeroPairs.gibbs_witness_pow44` 在 `N = 2^44` 处即已严格证出该项 `≥ 4/5 > 1/32`，`FarZeroPairs.gibbs_unbounded_even` 证出沿偶数序列无界。在 GRH 下结合 Montgomery 的 Barban–Davenport–Halberstam 定理控制 `N = 2p` 的素数均方后，`pairs false` 按 `+0.055 log P → +∞` 发散，因此原冻结命题在 GRH 下不成立。
2. **反向无法无条件证伪（证伪直接推出完整黎曼猜想 RH）**：
   - `FarZeroPairs.refutation_implies_RH` 已在 Lean 中严格证通：否定冻结题面会直接给出满足 `localGRH N` 的 `N ≥ 625001627654`，在 `d = 1` 处特化即推出 `riemannZeta` 的完整黎曼猜想。因此该题既不能在 GRH 下被证明，也不能在不先证明 RH 的前提下被无条件证伪。

### 1.3 建议 `v2` 修正方向

将硬阶跃指示函数 `decide (|z.1.val.im - z.2.val.im| ≤ 1) == near`（及其 `false` 分支）与 `near-zero-pairs` 一并替换为**平滑截断核**（smooth cutoff / Fejér-type 窗），消除尖锐截断在 `X = 2` 处激发的 `Θ(log N)` Gibbs 震荡后重新发布 `v2`。

---

## 二、二档可选附带 —— 2 道形式化证死的“奇偶壁垒 / 开放大猜想锁死题”复核

以下两题与硬截断反号不同，但同样已产出 `0 sorry` 的 Lean 形式化梗阻证明，供官方评估是否补充放宽前提发布 `v2` 或标注 `Ultra-Hard`：

### 2.1 `L-goldbach-weak-chen-105-small-prime-band-correlation`（712+ 分）

| 字段 | 内容 |
|---|---|
| 题目 ID | `L-goldbach-weak-chen-105-small-prime-band-correlation` |
| Lean 模块 | `Conjectures.Goldbach.WeakChen105SmallPrimeBandCorrelation` |
| 冻结题面 SHA-256 | `366a413d28e298d058e2834f4e7096347882a9d97915c245fae9461c989e8ffb` |
| 形式化核验状态 | 4 文件全部 `0 sorry`，`Obstruction.lean` `0` 社区依赖，`local_check_proof = NONE`，仅标准三公理 |
| `checklemma reduce` | `ACCEPTED (reduce)`（内核重检 `21` 常量，2 个子目标） |
| 公开 Lean 梗阻证明 | [`WeakChen105_Obstruction.lean`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-errata-evidence/WeakChen105_Obstruction.lean)（`9,993` 字节，SHA-256 `a57e02f8716ff4a9046517285566574432c804e34c123778900181b80b6181c9`） |

- **当前冻结题面（Verbatim）**：
```lean
by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 256 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let A := (Finset.range (N+1)).filter (fun p => p.Prime ∧
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N = p+r*q ∧ (¬ r ∣ N) ∧
          N < 2*(r*q) ∧ r*q ≤ N ∧ N ≤ r^42 ∧ r^24 ≤ N)
      c*(N : ℝ)/(Real.log (N : ℝ))^2 ≤ (A.card : ℝ)
```
- **核心数学梗阻（排除 `p + q` 的奇偶对偶壁垒）**：
  - 冻结题面仅统计 `N = p + r * q`（严格半素数，排除了二元哥德巴赫解 `p + q`），并且带有很紧的下界 `N / 2 < r * q ≤ N` 与窄带 `N^(1/42) ≤ r ≤ N^(1/24)`。
  - 这与官方刚受理改版的 `L-goldbach-zsqrt2-chen-type-v2` 属同类问题（缺少了素数分支 `p + q` 构成奇偶对偶）：在标准陈氏定理里是靠“丢掉 `p + r*q` 的上界贡献”保证 `p + q` 或 `p + r*q` 必居其一，而一旦把 `p + q` 排除、单求纯严格半素数 `p + r*q` 下界，即撞上与二元哥德巴赫完全对偶的**奇偶壁垒**（即使假设完整 GRH / Elliott–Halberstam `β = 1` 仍为未知开放难题）。
  - `WeakChenBandObstruction` 已在 Lean 中严格证通：
    1. 非负奇偶权重杀灭所有目标解并放大素数 / 切换半素数（`parityWeight_weighted_frozen_zero`、`oddParityWeight_kills_semiprimes`）；
    2. 对任意截断 `z = N^(1/u)` 与分布水平 `β ∈ (0, 1]`（包含完整 `β = 1`），陈氏切换线性筛上界严格压过直接下界（`switching_sieve_universal_obstruction`、`switching_sieve_window_2_to_3_strict`、`stage1_threshold_obstruction`）；
    3. Vaughan Type-II 双线性奇偶关联严格归约为定移位二元加权 Chowla 和（`liouville_band_correlation_eq_weighted_chowla`）。
  - 同时局部无同余梗阻（Hardy–Littlewood 启发式下主项约 `≥ 0.38 N / (log N)^2`），不可证伪。
- **建议**：若本意为无条件陈氏型可证目标，建议参照 `zsqrt2-chen-type-v2` 在 `v2` 中允许 `p + q`（或合并为 `P_1 ∪ P_2`）；若刻意挑战纯 `p + r * q` 窄带，建议标注为 `Ultra-Hard` 开放猜想题。

---

### 2.2 `L-goldbach-alpoge-li-liu-nine-harmonic-zero-mod3-unit`（258+ 分）

| 字段 | 内容 |
|---|---|
| 题目 ID | `L-goldbach-alpoge-li-liu-nine-harmonic-zero-mod3-unit` |
| Lean 模块 | `Conjectures.Goldbach.AlpogeLiLiuNineHarmonicZeroMod3Unit` |
| 冻结题面 SHA-256 | `bcca13a194e2b981ceaf0243c5871871a4e25a3ce62838efdd35b30eb3ca66f2` |
| 形式化核验状态 | 单文件 `45,832` 字节，`0 sorry`，`4/16` 传递社区依赖，`local_check_proof = NONE`，仅标准三公理 |
| 公开 Lean 梗阻证明 | [`AlpogeLiLiuNineHarmonicZeroMod3Unit_Obstruction.lean`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-errata-evidence/AlpogeLiLiuNineHarmonicZeroMod3Unit_Obstruction.lean)（`45,832` 字节，SHA-256 `1cb5d489ee29b995f79d6255d3cfb9e250209a5b77c0fdae38eb2064812c4ba8`） |

- **当前冻结题面（Verbatim）**：
```lean
by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let mass : ℕ → ℝ := fun N =>
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m => m.Coprime N ∧
        (3*N ≤ 8*m ∧ 8*m ≤ 5*N) ∧ m % 3 = (2*N) % 3),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N-m)) / N
    ∀ N : ℕ, 625001627654 ≤ N → Even N → ¬ 3 ∣ N →
      localGRH N → (1/4 : ℝ) ≤ mass N
```
- **核心数学梗阻（双侧直接蕴含未解大猜想）**：
  - **正向推出 GRH 二元哥德巴赫**：我们在 Lean 中已通过 `target_implies_central_prime_pair_mass`、`target_implies_binary_goldbach_mod3` 与 `target_implies_grh_binary_goldbach_not_dvd_three` 严格证出：冻结命题在 `(1/4) ≤ mass N` 时扣除素数幂次贡献 `≤ (1/10) N` 后，强制存在中心素数对 `p + q = N`（`3N ≤ 8p ≤ 5N, p % 3 = (2N) % 3`），直接等价/蕴含“GRH 下对所有 `3 ∤ N` 大偶数的强二元哥德巴赫猜想”。
  - **反向推出完整黎曼猜想 RH**：`not_target_implies_riemann_hypothesis` 严格证出否定冻结命题即刻推出 `riemannZeta` 的完整 RH（同时 Hardy–Littlewood 下 `mass(2^20) ≈ 0.33090 > 0.25`）。
- **建议**：若该题定位即为“GRH 二元哥德巴赫等价终极子目标”，建议在题库标签中明确标为 `Ultra-Hard` 开放大猜想。

---

## 三、三档新增 —— 已通过 `checklemma ACCEPTED (reduce)` 的纯 Mathlib 拆题桥接（`L-goldbach-cut-ccc77366a7738e33fe14f95c`，6,193+ 分）

| 字段 | 内容 |
|---|---|
| 题目 ID | `L-goldbach-cut-ccc77366a7738e33fe14f95c` |
| 桥接 Lean 模块 | `Conjectures.Cuts.Taskccc77366a7738e33fe14f95c.ThetaBridge` |
| 当前分值 / 接口状态 | `6,193+` 分（`takes_cuts: False`，`proved: False`） |
| 冻结题面 SHA-256 | `13fb7390e88064624346b8cf25408c6252296d4f9c7673ffc98757008f80a1ac` |
| 社区依赖数 | **`0`**（纯 Mathlib 4.36.0 自洽，仅使用 `Chebyshev.psi_eq_theta_add_sum_theta` 与 `Chebyshev.theta_le_log4_mul_x`） |
| 核验文件（全 `0 sorry`、`local_check_proof = NONE`） | [`PsiThetaAP.lean`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-errata-evidence/Taskccc77366_ThetaBridge/PsiThetaAP.lean)（`11,312` 字节，SHA-256 `5e6874dd5f53546dd53e7ce3e05ee4275b5cb3a73dde4e23bb054dad8027f8b2`）<br>[`ThetaBridge.lean`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-errata-evidence/Taskccc77366_ThetaBridge/ThetaBridge.lean)（`8,890` 字节，SHA-256 `d09ae336d8360eb605c884d0ff4a32ef3504a48e797e87393063f3f82ec29b34`） |

### 3.1 桥接成果与官方 `checklemma reduce` 实测输出

该模块无条件地将 `L-goldbach-cut-ccc77366a7738e33fe14f95c` 的冻结等差数列切比雪夫 `θ(x; q, a)` 误差界（`3 ≤ q ≤ 105` 奇素数，`(a, q) = 1`，`x ≥ 10¹²`），严格归约为 2 个对称的等差数列 `ψ(x; q, a)` 单侧显式公式子目标。

本地基于 `origin/main`（`762c8e697`）实测结果：

- 命令：`lake env .lake\build\bin\checklemma.exe Conjectures.Cuts.Taskccc77366a7738e33fe14f95c.ThetaBridge D:\math\tools\stmts\w11_ag3_ccc77366_bridge.txt reduce`（退出码 `0`）
- 官方核验器输出：
  ```text
  ACCEPTED (reduce): Conjectures.Cuts.Taskccc77366a7738e33fe14f95c.ThetaBridge; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 16 constants of [ResearchSupport.Defs, Conjectures.Cuts.Taskccc77366a7738e33fe14f95c.ThetaBridge]
  ```
- 核验生成的 2 个 `ψ(x; q, a)` 子目标：
  ```lean
  CHILD 1: ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
    ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient ≤
      ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3)

  CHILD 2: ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
    ↑x3 / ↑x1.totient - ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 ≤
      ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (2 : ℝ) * (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3)
  ```

### 3.2 申诉说明

与此前已提交申诉的 `L-goldbach-cut-012dfcf29b7afe451946fd37`（6,213 分）相同，本桥接已严格通过官方 `checklemma reduce -> ACCEPTED (reduce)`，且为纯 Mathlib `0` 社区依赖模块，仅因当前接口字段 `takes_cuts = False` 而无法走常规 `submit` 上交。我们当前仍在继续全力攻关底层 `ψ(x; q, a)` 引擎，同时恳请官方将此桥接与 `012dfcf2` 一并评估是否支持拆题开放或独立合并。
