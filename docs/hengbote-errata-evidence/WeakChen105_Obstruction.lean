import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WeakChenBandObstruction

open Finset

/-- The Liouville function `λ(n) = (-1)^Ω(n)` over `ℝ`. -/
noncomputable def liouville (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ ArithmeticFunction.cardFactors n

/-- The binary parity-blind sieve weight `1 - λ(n₁) λ(n₂)`. -/
noncomputable def parityWeight (n₁ n₂ : ℕ) : ℝ :=
  1 - liouville n₁ * liouville n₂

/-- The single-variable parity-blind weight `1 - λ(m)` for Chen's sieve on `N - p`. -/
noncomputable def oddParityWeight (m : ℕ) : ℝ :=
  1 - liouville m

theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  simp [liouville, ArithmeticFunction.cardFactors_apply_prime hp]

theorem liouville_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    liouville (m * n) = liouville m * liouville n := by
  simp [liouville, ArithmeticFunction.cardFactors_mul hm hn, pow_add]

theorem liouville_abs_le_one (n : ℕ) : |liouville n| ≤ 1 := by
  unfold liouville
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with h | h
  · rw [h.neg_one_pow]
    norm_num
  · rw [h.neg_one_pow]
    norm_num

theorem parityWeight_nonneg (n₁ n₂ : ℕ) : 0 ≤ parityWeight n₁ n₂ := by
  unfold parityWeight liouville
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n₁) with h₁ | h₁ <;>
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n₂) with h₂ | h₂ <;>
    simp [h₁.neg_one_pow, h₂.neg_one_pow]

theorem parityWeight_prime_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    parityWeight p q = 0 := by
  rw [parityWeight, liouville_prime hp, liouville_prime hq]
  norm_num

theorem parityWeight_semiprime_prime {d m q : ℕ} (hd : d.Prime) (hm : m.Prime) (hq : q.Prime) :
    parityWeight (d * m) q = 2 := by
  rw [parityWeight, liouville_mul hd.ne_zero hm.ne_zero, liouville_prime hd, liouville_prime hm,
    liouville_prime hq]
  norm_num

theorem oddParityWeight_nonneg (m : ℕ) : 0 ≤ oddParityWeight m := by
  unfold oddParityWeight liouville
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors m) with h | h <;>
    simp [h.neg_one_pow]

theorem oddParityWeight_kills_semiprimes {r q : ℕ} (hr : r.Prime) (hq : q.Prime) :
    oddParityWeight (r * q) = 0 := by
  rw [oddParityWeight, liouville_mul hr.ne_zero hq.ne_zero, liouville_prime hr, liouville_prime hq]
  norm_num

theorem oddParityWeight_doubles_primes {q : ℕ} (hq : q.Prime) :
    oddParityWeight q = 2 := by
  rw [oddParityWeight, liouville_prime hq]
  norm_num

/-- Every nonnegative binary parity weight `1 - λ(N - r q) λ(q)` vanishes identically on the
target prime pairs `(r, q)` contributing to the frozen set `A`. -/
theorem parityWeight_weighted_frozen_zero (N : ℕ) (R : Finset ℕ) :
    ∑ r ∈ R, ∑ q ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (if r * q ≤ N ∧ (N - r * q).Prime then parityWeight (N - r * q) q else 0) = 0 := by
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q hq => ?_
  have hqp : q.Prime := (Finset.mem_filter.mp hq).2
  split_ifs with h
  · exact parityWeight_prime_prime h.2 hqp
  · rfl

/-- Algebraic reduction of the band Liouville correlation `∑_{r ∈ R} ∑_m λ(N - r m) λ(m)` to
the weighted fixed-shift binary Chowla sum `- ∑_{1 ≤ n < N} λ(n) λ(N - n) · #{r ∈ R : r ∣ N - n}`. -/
theorem liouville_band_correlation_eq_weighted_chowla (N : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime) :
    (∑ r ∈ R, ∑ m ∈ (Finset.Ico 1 N).filter (fun m => r * m < N),
      liouville (N - r * m) * liouville m) =
      - ∑ n ∈ Finset.Ico 1 N, liouville n * liouville (N - n) *
          ((R.filter (fun r => r ∣ N - n)).card : ℝ) := by
  have hper : ∀ r ∈ R,
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m => r * m < N),
        liouville (N - r * m) * liouville m) =
        ∑ n ∈ (Finset.Ico 1 N).filter (fun n => r ∣ N - n),
          -(liouville n * liouville (N - n)) := by
    intro r hr
    have hpr : r.Prime := hR r hr
    have hr_pos : 0 < r := hpr.pos
    have hr2 : 2 ≤ r := hpr.two_le
    refine Finset.sum_nbij' (fun m => N - r * m) (fun n => (N - n) / r) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm_ico, hrm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, _⟩ := Finset.mem_Ico.mp hm_ico
      have hrm_pos : 0 < r * m := Nat.mul_pos hr_pos hm1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      exact ⟨m, by omega⟩
    · intro n hn
      obtain ⟨hn_ico, hd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn_ico
      have hmul : r * ((N - n) / r) = N - n := Nat.mul_div_cancel' hd
      have hm1 : 1 ≤ (N - n) / r := by
        by_contra h0
        have hzero : (N - n) / r = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        rw [hzero, mul_zero] at hmul
        omega
      have hm_le : (N - n) / r ≤ N - n := Nat.div_le_self (N - n) r
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hm1, lt_of_le_of_lt hm_le (by omega)⟩, by rw [hmul]; omega⟩
    · intro m hm
      obtain ⟨_, hrm⟩ := Finset.mem_filter.mp hm
      have hsub : N - (N - r * m) = r * m := by omega
      rw [hsub, Nat.mul_div_cancel_left _ hr_pos]
    · intro n hn
      obtain ⟨hn_ico, hd⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hnN⟩ := Finset.mem_Ico.mp hn_ico
      rw [Nat.mul_div_cancel' hd]
      omega
    · intro m hm
      obtain ⟨hm_ico, hrm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, _⟩ := Finset.mem_Ico.mp hm_ico
      have hsub : N - (N - r * m) = r * m := by omega
      rw [hsub, liouville_mul hpr.ne_zero (by omega : m ≠ 0), liouville_prime hpr]
      ring
  calc
    (∑ r ∈ R, ∑ m ∈ (Finset.Ico 1 N).filter (fun m => r * m < N),
        liouville (N - r * m) * liouville m)
        = ∑ r ∈ R, ∑ n ∈ (Finset.Ico 1 N).filter (fun n => r ∣ N - n),
            -(liouville n * liouville (N - n)) := Finset.sum_congr rfl hper
    _ = - ∑ r ∈ R, ∑ n ∈ Finset.Ico 1 N,
          (if r ∣ N - n then liouville n * liouville (N - n) else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    _ = - ∑ n ∈ Finset.Ico 1 N, ∑ r ∈ R,
          (if r ∣ N - n then liouville n * liouville (N - n) else 0) := by
          rw [Finset.sum_comm]
    _ = - ∑ n ∈ Finset.Ico 1 N, liouville n * liouville (N - n) *
          ((R.filter (fun r => r ∣ N - n)).card : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp

/-- Universal Chen switching-sieve obstruction: whenever the sieve density multiplier `M > 2`,
even at maximum distribution level `β = 1` (Elliott–Halberstam), the switched linear upper-bound
weight `(2 / β) * (M - 1)` strictly exceeds the direct lower-bound factor `M`. -/
theorem switching_sieve_universal_obstruction {β M : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 2 < M) :
    M < (2 / β) * (M - 1) := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hβ0]
  nlinarith

/-- In the critical Chen window `u ∈ [2, 3]` (for `z = N^{1/u}`), the linear lower-sieve integral
`2 log(β u - 1)` never exceeds the switched linear upper-sieve integral `(2 / β) log(u - 1)` for
any `β ∈ (0, 1]`. -/
theorem switching_sieve_window_2_to_3_obstruction {β u : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hu2 : 2 ≤ u) (hbu : 1 < β * u) :
    2 * Real.log (β * u - 1) ≤ (2 / β) * Real.log (u - 1) := by
  have hbu_pos : 0 < β * u - 1 := by linarith
  have hu_ge1 : 1 ≤ u - 1 := by linarith
  have hlog_nonneg : 0 ≤ Real.log (u - 1) := Real.log_nonneg hu_ge1
  have hmono : Real.log (β * u - 1) ≤ Real.log (u - 1) := by
    apply Real.log_le_log hbu_pos
    nlinarith
  have hβ_le : 2 ≤ 2 / β := by
    rw [le_div_iff₀ hβ0]
    linarith
  calc
    2 * Real.log (β * u - 1) ≤ 2 * Real.log (u - 1) := by linarith
    _ ≤ (2 / β) * Real.log (u - 1) := mul_le_mul_of_nonneg_right hβ_le hlog_nonneg

/-- Strict window obstruction whenever `β < 1` and `2 < u`. -/
theorem switching_sieve_window_2_to_3_strict {β u : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hu2 : 2 < u) (hbu : 1 < β * u) :
    2 * Real.log (β * u - 1) < (2 / β) * Real.log (u - 1) := by
  have hbu_pos : 0 < β * u - 1 := by linarith
  have hu_ge1 : 1 ≤ u - 1 := by linarith
  have hlog_nonneg : 0 ≤ Real.log (u - 1) := Real.log_nonneg hu_ge1
  have hlt : Real.log (β * u - 1) < Real.log (u - 1) := by
    apply Real.log_lt_log hbu_pos
    nlinarith
  have hβ_le : 2 ≤ 2 / β := by
    rw [le_div_iff₀ hβ0]
    linarith
  calc
    2 * Real.log (β * u - 1) < 2 * Real.log (u - 1) := by linarith
    _ ≤ (2 / β) * Real.log (u - 1) := mul_le_mul_of_nonneg_right hβ_le hlog_nonneg

/-- Stage-1 threshold obstruction at `u = 8`: since `M = 8 * ω(8) ≥ 4` and the geometric band
mass factor `c_G ≥ 19/100`, the switched composite upper bound exceeds `3/4` for every `β ∈ (0, 1]`. -/
theorem stage1_threshold_obstruction {β M cG : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 4 ≤ M) (hcG : 19 / 100 ≤ cG) :
    (3 / 4 : ℝ) < (2 / β) * (M - 1) * cG := by
  have hβ_ge : 2 ≤ 2 / β := by
    rw [le_div_iff₀ hβ0]
    linarith
  have hM1 : 3 ≤ M - 1 := by linarith
  have hprod : 6 ≤ (2 / β) * (M - 1) := by nlinarith
  nlinarith

end WeakChenBandObstruction
