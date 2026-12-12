# @hengbote 补充题面勘误报告（第 5 条，2026-12-12）

> **说明**：本补充报告对应的公开 Lean 证伪/梗阻证据已上传至参赛者公开 fork 仓库 [`Hengbote/goldbach-proofs`](https://github.com/Hengbote/goldbach-proofs/tree/report/errata-20261212) 的 `report/errata-20261212` 分支（基于官方 `main` `0f0dd693f`）。此前本地已完整证通但官网尚未同步的 PR `#9996` 两道 B22 题目源码仍严格离线封存，本文仅附 SHA-256 指纹与重测状态。

---

## 零、超简短发给官方的正文（直接复制）

> 您好，我是参赛者 `@hengbote`。在您正在核查的 4 条勘误之外，我们刚刚在哥德巴赫二次域题库中又发现第 5 条确定性题面偏差，一并提交复核：
> - **第 5 条勘误（`L-goldbach-ant-zsqrt3-hinz-totally-positive-chen`，当前 436 分）**：由于 `ℚ(√3)` 窄类数 `h^+ = 2`（`ℤ[√3]` 不存在范数为 `-1` 的单位元），冻结题面同时要求半素数因子 `0 < a.norm ∧ 0 < b.norm`，使结论从 Hinz (1991) 原定理的“理想至多两个素理想因子”被收紧为 `q ∈ P_+ ∪ (P_+ * P_+)`；无条件筛法在水平 `θ = 1/2` 净得分为负（需 `θ ≈ 0.72`），同时模 4/8/12 局部无梗阻、无法证伪。建议 `v2` 去掉对 `a, b` 的范数与实部正定限制（只保留 `0 < q.re ∧ 0 < q.norm` 与 `Prime a ∧ Prime b ∧ q = a * b`）。
> - 另外，刚刚（`2026-12-12 03:18 UTC`）我们再次实测重交 `#9996` 的两道 B22 本地已完证题（`L-goldbach-short-modular-dilation-lift` 与 `L-goldbach-weighted-character-joint-product-moment`），`goldbach.py claim` 仍返回 `404 (unknown_gap)`，劳烦同步目录后我们即可秒交。
>
> 补充报告与 Lean 梗阻证明：https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-erratum5-20261212.md

**English version (3 lines):**

> Hi team (`@hengbote`), we found a 5th statement issue in `L-goldbach-ant-zsqrt3-hinz-totally-positive-chen` (436 pts): since `h^+(ℚ(√3)) = 2` (no norm `-1` unit in `ℤ[√3]`), requiring `0 < a.norm ∧ 0 < b.norm` on both semiprime factors makes it strictly stronger than Hinz (1991) (`q ∈ P_+ ∪ P_+²`, pushing the sieve threshold from `θ = 0.50` to `≈ 0.72`, yet with zero local obstructions). Suggest dropping `0 < a.re ∧ 0 < a.norm ∧ 0 < b.re ∧ 0 < b.norm` in `v2`. Also re-tested claiming the two `#9996` B22 tasks just now (`03:18 UTC`) and `goldbach.py claim` still returns `404 (unknown_gap)`. Full note & Lean evidence: https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-erratum5-20261212.md

---

## 一、第 5 条题面勘误明细（`L-goldbach-ant-zsqrt3-hinz-totally-positive-chen`，436 分）

| 字段 | 内容 |
|---|---|
| 题目 ID | `L-goldbach-ant-zsqrt3-hinz-totally-positive-chen` |
| Lean 模块 | `Conjectures.Goldbach.AntZsqrt3HinzTotallyPositiveChen` |
| 当前分值 | `436` 分（`takes_cuts: False`，`proved: False`） |
| 冻结题面 SHA-256 | `cacead1736ca33d339fbd771cca274c5a2aaf4060ff3f455e72ca08a336ada07` |

### 1.1 当前冻结题面（Verbatim）

```lean
by
  classical
  exact ∃ N : ℕ, ∀ z : Zsqrtd 3,
    0 < z.re → 0 < z.norm → (z.re + z.im) % 2 = 0 → (N : ℤ) ≤ z.norm →
    ∃ p q : Zsqrtd 3,
      Prime p ∧ 0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧
      (Prime q ∨ ∃ a b : Zsqrtd 3,
        Prime a ∧ Prime b ∧ 0 < a.re ∧ 0 < a.norm ∧ 0 < b.re ∧ 0 < b.norm ∧ q = a * b) ∧
      p + q = z
```

### 1.2 核心数学缺陷：`h^+(ℚ(√3)) = 2` 与半素数因子正范数锁死

1. **与 `ℚ(√5)` 的本质差异**：
   - 在 `ℚ(√5)`（上游已核验模块 `Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen`，依赖核心引理 `positive_two_prime_ideal_factors`）中，基本单位元范数为 `-1`，窄类数 `h^+(ℚ(√5)) = 1`。因此每个主理想 `(q)` 只要满足 `q` 全正且至多分解为两个素理想之积（`Ω((q)) ≤ 2`），总能通过乘以负范数单位元调整出两个**各自都全正且范数为正**的素元因子 `a, b`。
   - 但在 `ℤ[√3]` 中，**不存在范数为 `-1` 的单位元**（上游仓库已内置并证通 `Conjectures.Goldbach.AntZsqrt3NoNormNegOneAndFundUnit`：`∀ z : Zsqrtd 3, z.norm ≠ -1`），窄类数为 **`h^+(ℚ(√3)) = 2`**。
2. **Chebotarev 密度分裂与“漏掉两个负范数因子之积”**：
   - `ℤ[√3]` 中的素理想按范数符号分裂成两个密度各为 `1/2` 的类：
     - `P_+`（正范数素元，包含在 `p ≡ 1 (mod 12)` 上分裂及 `p ≡ 5, 7 (mod 12)` 惰性素理想）；
     - `P_-`（负范数素元，包含在 `p ≡ 11 (mod 12)` 上分裂素理想，以及范数 `-2` 的 `⟨1, 1⟩`、范数 `-3` 的 `⟨0, 1⟩`）。
   - 因为 `ℤ[√3]` 是唯一分解整环且所有单位元范数为 `+1`，任意两个负范数素元 `a, b ∈ P_-` 的全正乘积 `q = a * b` 满足 `q.norm > 0` 且在主理想意义下是完全合法的 Hinz `Π_2`（`Ω((q)) = 2`），但**绝不可能分解为两个正范数素元之积**！
   - 显式反例见证：
     - `q = 11 = (1 + 2√3)(-1 + 2√3)`，两素因子范数分别为 `-11, -11`；
     - `q = 20 + 7√3 = (1 + 2√3)(2 + 3√3)`，两素因子范数分别为 `-11, -23`。
   - 因此，冻结题面额外写上的 `0 < a.norm ∧ 0 < b.norm` 实际上把 Hinz (1991, *Acta Arith.* 58, 335–361) 的定理收紧成了 **`q ∈ P_+ ∪ (P_+ * P_+)`**——好比在有理整数 `ℤ` 上把陈氏定理硬改成“要求 `N = p + q` 中的 `q` 要么是 `≡ 1 (mod 4)` 的素数，要么是两个同为 `≡ 1 (mod 4)` 素数之积”。

### 1.3 形式化 Lean 梗阻证明与无条件筛法壁垒

我们在 18 个文件（68,854 字节、`0 sorry`、仅标准三公理）的 `ℤ[√3]` 归约工作底稿中，抽取出独立自洽的 Lean 4.36.0 梗阻证明节选：
- 公开证据文件：[`AntZsqrt3HinzTotallyPositiveChen_Obstruction.lean`](https://github.com/Hengbote/goldbach-proofs/blob/report/errata-20261212/docs/hengbote-errata-evidence/AntZsqrt3HinzTotallyPositiveChen_Obstruction.lean)（节选自上述 18 文件 `0 sorry` 归约）。
- 核心形式化定理：
  - `SqrtThreeChen.negative_prime_above`：利用 `x = 1 - 3(B!)^2` 的范数构造任意大范数的负范数素元；
  - `SqrtThreeChen.arbitrarily_rough_wrong_pairs`：严格构造出全正、任意粗（`Rough (Y + 1) (prin q)`）、无平方因子且属于错误符号偶 `WrongPair 0 (prin q)` 的乘积 `q`，证明不能靠丢弃小素因子、平方因子或有界范数项把这批贡献消除。

在无条件筛法层面，即使直接授予 Bombieri–Vinogradov 分布水平 `θ = 1/2` 与双线性切换（switching）：
1. **线性筛 + 切换**：在 `θ = 0.50` 处最佳净得分为 **`-2.5461 < 0`**（要到约 `θ ≈ 0.72` 才转正）；
2. **混合维 Buchstab 筛（`κ = 1/2`）+ Chen/Richert 权 + 切换**：最佳净得分分别为 **`-1.310 < 0`** 与 **`< -1.50 < 0`**；
3. **纯切换（无 `UB₁`）**：对 `t₀ ≤ 0.25` 均 **`≤ -1.65 < 0`**。

与此同时，该冻结命题**在猜想意义下仍为真且无法证伪**：穷举核验显示在 `mod 4, mod 8, mod 12` 下有 `0` 个局部同余梗阻，且对所有平衡全正偶元 `8 ≤ z.re < 120` 连更强的全正二元哥德巴赫表示都没有反例。

### 1.4 建议 `v2` 修正方向

去掉半素数因子 `a, b` 上的正范数与实部限制，保持全正条件仅约束和数元素 `p, q`（等价于 Hinz 1991 的理想素因子个数界 `Ω((q)) ≤ 2`）：

```lean
by
  classical
  exact ∃ N : ℕ, ∀ z : Zsqrtd 3,
    0 < z.re → 0 < z.norm → (z.re + z.im) % 2 = 0 → (N : ℤ) ≤ z.norm →
    ∃ p q : Zsqrtd 3,
      Prime p ∧ 0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧
      (Prime q ∨ ∃ a b : Zsqrtd 3,
        Prime a ∧ Prime b ∧ q = a * b) ∧
      p + q = z
```

---

## 二、PR `#9996` 两题重测提交实况（`2026-12-12 03:18 UTC`）

在基于最新上游 `main`（`0f0dd693f`）同步后的干净 worktree 中，再次调用官方 CLI 尝试认领两道已在本地过 `checklemma ACCEPTED (check)` 的 `#9996` B22 题目，均仍返回 `404`：

| 题目 ID | `goldbach.py claim` 实测返回 | 本地完证主文件 SHA-256（继续离线封存） |
|---|---|---|
| `L-goldbach-short-modular-dilation-lift` | `EXIT 1`: `Desk claim failed (404): unknown_gap` | `472f2dcc4aeaa4afaf087b03c71837256a78bf36fe61126694b759938d94c459` |
| `L-goldbach-weighted-character-joint-product-moment` | `EXIT 1`: `Desk claim failed (404): unknown_gap` | `fd25504be7d31279a84ab1e9888a59c3f24b1b29e13253db4a3c5457bf591bdf` |

待官方将 `#9996`（及 `#10028`）变更集同步至 `/api/task` 与认领服务后，我们即可立即认领并完成提交。
