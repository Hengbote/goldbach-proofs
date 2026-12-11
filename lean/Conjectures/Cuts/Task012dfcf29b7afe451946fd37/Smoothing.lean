import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Conjectures.Cuts.Task012dfcf29b7afe451946fd37

-- The last summand of the smoothing budget in Task6a9f17c7684bbd0ea37dee19.
theorem smoothing_budget_at_endpoint (δ E : ℝ) (hδ : 0 ≤ δ) (hE : 0 ≤ E) :
    (10 : ℝ) ^ 12 / (11200 * Real.log ((10 : ℝ) ^ 12)) <
      Real.sqrt ((10 : ℝ) ^ 12) * (E + 4 * (1 + 1.2 * δ)) := by
  have h8 : Real.log ((2 : ℝ) ^ 3) ≤ Real.log 10 := Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow] at h8
  have hlog : 24 < Real.log ((10 : ℝ) ^ 12) := by
    rw [Real.log_pow]
    norm_num at h8 ⊢
    linarith only [h8, Real.log_two_gt_d9]
  have hs : Real.sqrt ((10 : ℝ) ^ 12) = 1000000 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    norm_num
  rw [hs]
  calc
    (10 : ℝ) ^ 12 / (11200 * Real.log ((10 : ℝ) ^ 12)) < (4000000 : ℝ) := by
      apply (div_lt_iff₀ (show 0 < (11200 : ℝ) * Real.log ((10 : ℝ) ^ 12) by linarith only [hlog])).2
      linarith only [hlog]
    _ ≤ _ := by linarith only [hδ, hE]

-- Universal GRH explicit-formula zero-sum plus unsmoothing obstruction for every δ > 0.
theorem universal_smoothing_obstruction (δ φ : ℝ) (hδ : 0 < δ) (hφ_pos : 0 < φ) (hφ_hi : φ ≤ 104) :
    (10 : ℝ) ^ 12 / (11200 * Real.log ((10 : ℝ) ^ 12)) <
      Real.sqrt ((10 : ℝ) ^ 12) *
        ((Real.log (2 / δ)) ^ 2 / (2 * Real.pi) - (49 / 100 : ℝ) * Real.log (2 / δ) +
          δ * Real.sqrt ((10 : ℝ) ^ 12) / φ) := by
  have h8 : Real.log ((2 : ℝ) ^ 3) ≤ Real.log 10 := Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow] at h8
  have hlog : 24 < Real.log ((10 : ℝ) ^ 12) := by
    rw [Real.log_pow]
    norm_num at h8 ⊢
    linarith only [h8, Real.log_two_gt_d9]
  have hs : Real.sqrt ((10 : ℝ) ^ 12) = 1000000 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    norm_num
  have hlhs : (10 : ℝ) ^ 12 / (11200 * Real.log ((10 : ℝ) ^ 12)) < (4000000 : ℝ) := by
    apply (div_lt_iff₀ (show 0 < (11200 : ℝ) * Real.log ((10 : ℝ) ^ 12) by linarith only [hlog])).2
    linarith only [hlog]
  rw [hs]
  let u : ℝ := Real.log (2 / δ)
  have hu_def : Real.log (2 / δ) = u := rfl
  rw [hu_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  by_cases hu : 8 ≤ u
  · have hdiv : u ^ 2 / (2 * (3.15 : ℝ)) ≤ u ^ 2 / (2 * Real.pi) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith only [hpi_hi])
    have hsq : 0 ≤ (u - 8) * (u + 4) := mul_nonneg (by linarith only [hu]) (by linarith only [hu])
    have hsq_eq : (u - 8) * (u + 4) = u ^ 2 - 4 * u - 32 := by ring
    rw [hsq_eq] at hsq
    have hquad : (6 : ℝ) ≤ u ^ 2 / (2 * (3.15 : ℝ)) - (49 / 100 : ℝ) * u := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * (3.15 : ℝ))]
      linarith only [hu, hsq]
    have hunsmooth : 0 < δ * 1000000 / φ := by positivity
    linarith only [hlhs, hdiv, hquad, hunsmooth]
  · have hu_lt : u ≤ 8 := le_of_not_ge hu
    have hdiv0 : 0 ≤ (u - (49 / 100 : ℝ) * Real.pi) ^ 2 / (2 * Real.pi) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have heq : (u - (49 / 100 : ℝ) * Real.pi) ^ 2 / (2 * Real.pi) =
        u ^ 2 / (2 * Real.pi) - (49 / 100 : ℝ) * u + (49 / 100 : ℝ) ^ 2 * Real.pi / 2 := by
      field_simp [hpi_pos.ne']
      ring
    have hcsq_lo : (-0.38 : ℝ) ≤ u ^ 2 / (2 * Real.pi) - (49 / 100 : ℝ) * u := by
      linarith only [hdiv0, heq, hpi_hi]
    have hexp_u : 2 / δ ≤ Real.exp 8 := by
      rw [← Real.exp_log (by positivity : 0 < 2 / δ)]
      exact Real.exp_le_exp.mpr hu_lt
    have hexp8 : Real.exp 8 < 3000 := by
      have h1 : Real.exp 1 < (2.72 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
      have h8e : Real.exp 8 = (Real.exp 1) ^ 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h8e]
      calc (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 :=
            pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
        _ < 3000 := by norm_num
    have hδ_lo : (1 / 1500 : ℝ) ≤ δ := by
      have hlt : 2 / δ < 3000 := hexp_u.trans_lt hexp8
      rw [div_lt_iff₀ hδ] at hlt
      linarith only [hlt]
    have hunsmooth_lo : (6 : ℝ) ≤ δ * 1000000 / φ := by
      rw [le_div_iff₀ hφ_pos]
      linarith only [hδ_lo, hφ_hi]
    linarith only [hlhs, hcsq_lo, hunsmooth_lo]

end Conjectures.Cuts.Task012dfcf29b7afe451946fd37
