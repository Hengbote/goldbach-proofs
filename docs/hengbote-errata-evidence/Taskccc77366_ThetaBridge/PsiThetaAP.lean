import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace Conjectures.Cuts.Taskccc77366a7738e33fe14f95c.PsiThetaAP

theorem psi_sub_theta_ap_le (q a x : ℕ) :
    0 ≤ (∑ n ∈ Finset.range (x + 1) with n % q = a % q, ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ)) ∧
    (∑ n ∈ Finset.range (x + 1) with n % q = a % q, ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ)) ≤
      Real.log (4 : ℝ) * √(x : ℝ) + (2 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hdiff_eq :
      (∑ n ∈ Finset.range (x + 1) with n % q = a % q, ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ)) =
      ∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ ¬ Nat.Prime n,
        ArithmeticFunction.vonMangoldt n := by
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hm : n % q = a % q <;> by_cases hp : Nat.Prime n
    · simp [hm, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hm, hp]
    · simp [hm, hp]
    · simp [hm, hp]
  rw [hdiff_eq]
  refine ⟨Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  have hle_full :
      ∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ ¬ Nat.Prime n,
        ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ Finset.Ioc 0 x with ¬ Nat.Prime n, ArithmeticFunction.vonMangoldt n := by
    calc
      ∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ ¬ Nat.Prime n,
          ArithmeticFunction.vonMangoldt n
          ≤ ∑ n ∈ Finset.range (x + 1) with ¬ Nat.Prime n, ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
            exact ⟨hn.1, hn.2.2⟩
      _ = ∑ n ∈ Finset.Ioc 0 x with ¬ Nat.Prime n, ArithmeticFunction.vonMangoldt n := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro n hn
              simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hn ⊢
              exact ⟨Nat.lt_succ_of_le hn.1.2, hn.2⟩
            · intro n hn1 hn2
              simp only [Finset.mem_filter, Finset.mem_range] at hn1
              have hn0 : n = 0 := by
                rcases Nat.eq_zero_or_pos n with rfl | hpos
                · rfl
                · exfalso
                  apply hn2
                  simp only [Finset.mem_filter, Finset.mem_Ioc]
                  exact ⟨⟨hpos, Nat.lt_succ_iff.mp hn1.1⟩, hn1.2⟩
              subst hn0
              simp
  have hpsi_theta_eq :
      ∑ n ∈ Finset.Ioc 0 x with ¬ Nat.Prime n, ArithmeticFunction.vonMangoldt n =
      Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime (x : ℝ), Nat.floor_natCast]
  refine le_trans hle_full ?_
  rw [hpsi_theta_eq]
  by_cases hx4 : x < 4
  · have hzero : Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) = 0 := by
      rw [← hpsi_theta_eq]
      refine Finset.sum_eq_zero fun n hn => ?_
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      have hn1 : n = 1 := by
        rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
        · rfl
        · exact absurd Nat.prime_two hn.2
        · exact absurd Nat.prime_three hn.2
      subst hn1
      simp
    rw [hzero]
    have hlog4_pos : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    rcases (by omega : x = 0 ∨ 1 ≤ x) with rfl | hx1
    · simp
    · have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx1)
      positivity
  · have hx4' : 4 ≤ x := by omega
    have hx2' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 ≤ x)
    have hx1' : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    let N : ℕ := ⌊Real.log (x : ℝ) / Real.log 2⌋₊
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      ring
    have h2N : 2 ≤ N := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hlog2_pos, Nat.cast_ofNat, ← hlog4_eq]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hx4')
    have hsum_eq :
        Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) =
        ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
      have h := Chebyshev.psi_eq_theta_add_sum_theta hx2'
      dsimp only [N]
      linarith
    have hsplit :
        ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) =
        Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) +
          ∑ k ∈ Finset.Ioc 2 N, Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
      rw [← Finset.add_sum_Ioc_eq_sum_Icc h2N]
    have hk2 :
        Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ≤ Real.log (4 : ℝ) * √(x : ℝ) := by
      have hpow : (x : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = √(x : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        norm_num
      rw [hpow]
      exact Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg _)
    have hk3_each : ∀ k ∈ Finset.Ioc 2 N,
        Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ≤
          Real.log (4 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) := by
      intro k hk
      simp only [Finset.mem_Ioc] at hk
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
      have hexp : (1 : ℝ) / (k : ℝ) ≤ (1 / 3 : ℝ) := by
        simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hk3
      have hbase : (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1' hexp
      calc
        Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
            ≤ Real.log (4 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
              Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg (by linarith) _)
        _ ≤ Real.log (4 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) := by
              gcongr
    have hk3_sum :
        ∑ k ∈ Finset.Ioc 2 N, Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ≤
          (2 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ) := by
      have hcard : ((Finset.Ioc 2 N).card : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
        have h1 : (Finset.Ioc 2 N).card ≤ N := by
          rw [Nat.card_Ioc]
          omega
        have h2 : (N : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 :=
          Nat.floor_le (div_nonneg (Real.log_nonneg hx1') hlog2_pos.le)
        exact le_trans (by exact_mod_cast h1) h2
      have hterm_nonneg : 0 ≤ Real.log (4 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) := by
        have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
        positivity
      calc
        ∑ k ∈ Finset.Ioc 2 N, Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
            ≤ ∑ _k ∈ Finset.Ioc 2 N, Real.log (4 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) :=
              Finset.sum_le_sum hk3_each
        _ = ((Finset.Ioc 2 N).card : ℝ) * (Real.log (4 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ)) := by
              simp
        _ ≤ (Real.log (x : ℝ) / Real.log 2) * (Real.log (4 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ)) := by
              gcongr
        _ = (2 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ) := by
              rw [hlog4_eq]
              have hne : Real.log (2 : ℝ) ≠ 0 := hlog2_pos.ne'
              field_simp [hne]
    linarith

theorem theta_of_psi_one_sided
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      (∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x10) - (x3 : ℝ) / (x1.totient : ℝ) ≤
        (x3 : ℝ) / ((3360 : ℝ) * Real.log (x3 : ℝ)) -
          (Real.log (4 : ℝ) * √(x3 : ℝ) + (2 : ℝ) * (x3 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x3 : ℝ)))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      (x3 : ℝ) / (x1.totient : ℝ) -
        (∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1,
          ArithmeticFunction.vonMangoldt x10) ≤
        (x3 : ℝ) / ((3360 : ℝ) * Real.log (x3 : ℝ)) -
          (2 : ℝ) * (Real.log (4 : ℝ) * √(x3 : ℝ) + (2 : ℝ) * (x3 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x3 : ℝ))) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11,
          Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((3360 : ℝ) * Real.log ↑x3) -
          (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3) := by
  intro q a x hq3 hq105 hqodd hqprime haq hacop hx12
  have hup := h₁ q a x hq3 hq105 hqodd hqprime haq hacop hx12
  have hlo := h₂ q a x hq3 hq105 hqodd hqprime haq hacop hx12
  have hgap := psi_sub_theta_ap_le q a x
  rw [abs_le]
  constructor <;> linarith

theorem theta_of_psi_tight
    (hψ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      |(∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1,
          ArithmeticFunction.vonMangoldt x10) - (x3 : ℝ) / (x1.totient : ℝ)| ≤
        (x3 : ℝ) / ((3360 : ℝ) * Real.log (x3 : ℝ)) -
          (2 : ℝ) * (Real.log (4 : ℝ) * √(x3 : ℝ) + (2 : ℝ) * (x3 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x3 : ℝ))) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11,
          Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((3360 : ℝ) * Real.log ↑x3) -
          (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3) := by
  intro q a x hq3 hq105 hqodd hqprime haq hacop hx12
  have hbound := abs_le.mp (hψ q a x hq3 hq105 hqodd hqprime haq hacop hx12)
  have hgap := psi_sub_theta_ap_le q a x
  have hdelta_nonneg : 0 ≤ Real.log (4 : ℝ) * √(x : ℝ) + (2 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ) :=
    le_trans hgap.1 hgap.2
  rw [abs_le]
  constructor <;> linarith

end Conjectures.Cuts.Taskccc77366a7738e33fe14f95c.PsiThetaAP
