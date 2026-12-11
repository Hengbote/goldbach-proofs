import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Conjectures.Cuts.Task012dfcf29b7afe451946fd37

theorem endpoint_envelope_exceeds_target (q : ℕ) (hq : 1 ≤ q) :
    let x := (10 : ℝ) ^ (12 : ℕ)
    x / (11200 * Real.log x) <
      Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) := by
  dsimp only
  have hten : (1 : ℝ) < Real.log 10 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 (Real.exp_one_lt_d9.trans (by norm_num))
  have hlog : (12 : ℝ) < Real.log ((10 : ℝ) ^ (12 : ℕ)) := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have root : Real.sqrt ((10 : ℝ) ^ (12 : ℕ)) = 1000000 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    norm_num
  rw [root]
  have sqpart : 0 ≤ (Real.log ((10 : ℝ) ^ (12 : ℕ))) ^ 2 / (8 * Real.pi) := by positivity
  have mixed : 0 ≤ Real.log (q : ℝ) * Real.log ((10 : ℝ) ^ (12 : ℕ)) / (2 * Real.pi) :=
    div_nonneg (mul_nonneg hqlog (by linarith)) (by positivity)
  calc
    _ < (9000000 : ℝ) := by
      apply (div_lt_iff₀ (by linarith : 0 < 11200 * Real.log ((10 : ℝ) ^ (12 : ℕ)))).2
      linarith
    _ ≤ _ := by
      apply le_trans (show (9000000 : ℝ) = 1000000 * 9 by norm_num).le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have h₁ := (add_nonneg sqpart mixed)
      have h₂ : 9 ≤ 3 / 4 * Real.log ((10 : ℝ) ^ (12 : ℕ)) := by
        calc
          _ = (3 / 4 : ℝ) * 12 := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog.le (by norm_num)
      exact le_trans (h₂.trans (le_add_of_nonneg_left h₁))
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) hqlog))

end Conjectures.Cuts.Task012dfcf29b7afe451946fd37
