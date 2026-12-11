# @hengbote 官方反馈与申诉汇总（2026-12-11）

> **说明**：所有 Lean 证据已上传至参赛者公开 fork 仓库 [`Hengbote/goldbach-proofs`](https://github.com/Hengbote/goldbach-proofs)（基于官方 `main` `762c8e697`）；其中尚未在官网同步的 `#9996` 已完整证明文件暂仅提供本地 SHA-256 指纹与 `checklemma` 验收结论，待官网上线认领后再行公开提交。

---

## 零、超简短发给官方的正文（直接复制）

> 您好，我是参赛者 `@hengbote`。我们在哥德巴赫猜想题库的形式化攻关中发现以下三项情况，申请官方核查：
> 1. **拆题申诉（`L-goldbach-cut-012dfcf29b7afe451946fd37`，6,103 分）**：已完成 6 个文件 `0 sorry` 的 4 子题归约，并本地实测通过官方 `checklemma reduce`（`ACCEPTED (reduce)`，复核 66 个常量，仅标准三公理），但官网 `takes_cuts = False` 导致无法提交。代码与比对链接：https://github.com/CGandGameEngineLearner/goldbach-proofs/compare/main...Hengbote:goldbach-proofs:reduce/task-012dfcf2
> 2. **4 条题面勘误**：`zsqrt2-chen-type`、`zsqrt2-totally-positive-ternary`、`von-mangoldt-1905`、`alpoge-smooth-cutoff-near-zero-pairs` 存在漏前提/漏重数或硬截断反号问题，建议勘误重发 `v2`。
> 3. **PR `#9996` 官网同步**：`L-goldbach-short-modular-dilation-lift` 已在本地完成证明并通过 `checklemma ACCEPTED`（代码 SHA-256：`472f2dcc4a...`），目前 `/api/task` 仍返回 404，如能同步即可立刻认领提交。
>
> 详细中文清单与 Lean 证据见：https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261211/docs/hengbote-report-20261211.md

---

## 一、`L-goldbach-cut-012dfcf29b7afe451946fd37`（6,103 分）拆题申诉明细

- **任务 ID / 模块**：`L-goldbach-cut-012dfcf29b7afe451946fd37` / `Conjectures.Cuts.Task012dfcf29b7afe451946fd37`
- **公开分支**：[`Hengbote/goldbach-proofs` (`reduce/task-012dfcf2`)](https://github.com/Hengbote/goldbach-proofs/tree/reduce/task-012dfcf2)
- **比对 PR 预览**：https://github.com/CGandGameEngineLearner/goldbach-proofs/compare/main...Hengbote:goldbach-proofs:reduce/task-012dfcf2
- **主入口文件**：[`Task012dfcf29b7afe451946fd37.lean`](https://github.com/Hengbote/goldbach-proofs/blob/reduce/task-012dfcf2/lean/Conjectures/Cuts/Task012dfcf29b7afe451946fd37.lean)
- **5 个子模块**（均位于 `lean/Conjectures/Cuts/Task012dfcf29b7afe451946fd37/`）：
  - [`Tail.lean`](https://github.com/Hengbote/goldbach-proofs/blob/reduce/task-012dfcf2/lean/Conjectures/Cuts/Task012dfcf29b7afe451946fd37/Tail.lean)（175 行）：将 Grenié–Molteni 渐近尾界截断从 `2⁵¹ ≈ 2.252×10¹⁵` 严格收紧至 `1.66×10¹⁵`（覆盖全部 `3 ≤ q ≤ 105`）。
  - [`Parity.lean`](https://github.com/Hengbote/goldbach-proofs/blob/reduce/task-012dfcf2/lean/Conjectures/Cuts/Task012dfcf29b7afe451946fd37/Parity.lean)（276 行）：利用 `2` 在奇模数 `m ≥ 17` 下的乘法阶 `≥ 5`，严格将全部 18 个偶模数 `q = 2m ∈ [31, 105]`（`q ≡ 2 mod 4`）消元至奇模数 `17 ≤ m ≤ 51`（附加误差 `≤ 8`）。
  - [`Obstruction.lean`](https://github.com/Hengbote/goldbach-proofs/blob/reduce/task-012dfcf2/lean/Conjectures/Cuts/Task012dfcf29b7afe451946fd37/Obstruction.lean)（42 行）与 [`Smoothing.lean`](https://github.com/Hengbote/goldbach-proofs/blob/reduce/task-012dfcf29b7afe451946fd37/lean/Conjectures/Cuts/Task012dfcf29b7afe451946fd37/Smoothing.lean)（91 行）：形式化证明标准解析平滑核在 `10¹²` 处下界至少 `20.2√x`（远超目标预算 `3.23√x`），说明必须将高尾段 GRH 与低段有限计算拆分。
  - [`Reduction.lean`](https://github.com/Hengbote/goldbach-proofs/blob/reduce/task-012dfcf2/lean/Conjectures/Cuts/Task012dfcf29b7afe451946fd37/Reduction.lean)（125 行）：将原命题严格等价/归约为 4 个独立子命题（Child 1 为已在 `main` 证通的 Grenié–Molteni GRH 界，Child 2–4 为消掉 18 个偶模数后区间 `[10¹², 1.66×10¹⁵)` 的有限分段检验）。
- **官方核验器本地实测结果**（基于 `origin/main` `762c8e697`）：
  - 6 个文件全部通过 `local_check_proof`（`GUARDS: NONE`）与 Lean 4.36.0 单文件编译。
  - `lake env .lake\build\bin\checklemma.exe Conjectures.Cuts.Task012dfcf29b7afe451946fd37 cut_012dfcf2.txt reduce` 退出码 `0`：
    ```text
    ACCEPTED (reduce): Conjectures.Cuts.Task012dfcf29b7afe451946fd37; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 66 constants of [ResearchSupport.Defs, Conjectures.Cuts.Task012dfcf29b7afe451946fd37.Tail, Conjectures.Cuts.Task012dfcf29b7afe451946fd37.Parity, Conjectures.Cuts.Task012dfcf29b7afe451946fd37.Reduction, Conjectures.Cuts.Task012dfcf29b7afe451946fd37]
    ```
- **申诉点**：该题目前接口字段 `takes_cuts = False`，导致已过 `checklemma reduce` 的合法 4 子题归约无法通过常规 `submit` 上交，恳请评估是否可开放拆题或接收分支 PR。

---

## 二、4 条题面勘误清单

| 编号 | 题目 ID（当前分值） | 题面缺陷 | 核心数学原因 | 建议修改方向 & 公开证据 |
|---|---|---|---|---|
| 1 | `L-goldbach-zsqrt2-chen-type`（2,285 分） | 结论写成 `IsUnit q ∨ q = a * b`，**漏掉了 `Prime q`** | 陈氏筛（Hinz 1991）给出的是 `q ∈ P₁ ∪ P₂`（`Prime q ∨ q = a * b`）。删去 `Prime q` 后需单独证出精确 `E₂` 下界或单位偏移素数，在筛法上直接撞上奇偶壁垒（即使在 `ℤ` 上也是未解问题）；同时目录简介源码起始处多了一个 `by` 会导致 Lean 4 语法报错。 | 将 `IsUnit q` 修正为 `Prime q`（与 `AntQgold5`、`AntZsqrt3HinzTotallyPositiveChen` 一致）。证据：[`zsqrt2_blueprint.md`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261211/docs/hengbote-errata-evidence/zsqrt2_blueprint.md) |
| 2 | `L-goldbach-zsqrt2-totally-positive-ternary`（2,285 分） | 仅要求 `z` 全正且范数大，**漏掉了奇性前提 `¬(√2 ∣ z)`** | 在 `ℤ[√2]` 中 `ℤ[√2]/(√2) ≅ 𝔽₂`，Mitsui (1960) 三元定理要求 `z` 不被范数为 2 的素理想整除。对偶元 `√2 ∣ z`，三素数之和必含一个与 `√2` 相伴的全正素元 `(3+2√2)^k(2+√2)`，仅 `O(log N(z))` 个移位，问题退化为二元哥德巴赫猜想。 | 补充前提 `¬((⟨0, 1⟩ : Zsqrtd 2) ∣ z)`（即 `2 ∤ z.re`）。 |
| 3 | `L-goldbach-von-mangoldt-1905-riemann-zero-counting-formula`（974 分） | 用 `Nat.card {s // ... ∧ riemannZeta s = 0}` 统计**不计重数的零点个数** | Riemann–von Mangoldt (1905) 计数公式统计的是**计入解析重数 `analyticOrderAt`** 的零点总数 `N(T)`。不计重数版本与 `N(T)` 相差所有重根贡献，误差控制到 `O(log T)` 等价于重根极稀少，目前仍为未解猜想（参考贵站此前已将 `Selberg1946` 修正为带重数的 `V2`）。 | 改用 `∑' ρ, (analyticOrderAt riemannZeta ρ).toNat` 发布 `v2`。 |
| 4 | `L-goldbach-alpoge-smooth-cutoff-near-zero-pairs`（114 分） | 要求对每个偶模数 `N ≥ 625001627654` 成立硬截断界 `near ≤ D - 3/16` | 我们已在 Lean 4 中无条件证出等价归约 `near = diagonal + offNear`（232 行，`0 sorry`），但对硬截断 `|γ - γ'| ≤ 1` 的非对角主项在 `log N ≈ 27` 处数值实测振荡幅值约 `1.4`（且在起点 `N = 625001627654` 附近 `near - D ≈ +1.30`，与 `-3/16` 反号），约半数 `N` 不成立。 | 复核母题拆分时的硬截断符号与常数余量，或改用平滑截断核。证据：[`AlpogeSmoothCutoffNearZeroPairs_Reduction.lean`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261211/docs/hengbote-errata-evidence/AlpogeSmoothCutoffNearZeroPairs_Reduction.lean) |

---

## 三、已完整证通待官网同步（`#9996`）

- **题目 ID**：`L-goldbach-short-modular-dilation-lift`（上游 PR `#9996` 已合并入 `origin/main` `762c8e697` 的 `research/gaps.json`）
- **本地核验状态**：122 行 Lean 4.36.0，`0 sorry`，仅标准三公理 `[propext, Classical.choice, Quot.sound]`，`GUARDS: NONE`，`checklemma.exe ... check` 输出 `ACCEPTED (check)`。
- **文件 SHA-256 指纹**：`472f2dcc4aeaa4afaf087b03c71837256a78bf36fe61126694b759938d94c459`
- **阻塞原因**：截至目前 `https://www.goldbach.tech/api/task?lemma=L-goldbach-short-modular-dilation-lift` 仍返回 `HTTP 404`（官网尚未将该批任务同步上线，故源码暂未公开发布，一旦上线可立即认领提交）。
