import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr

namespace Conjectures.Cuts.Task012dfcf29b7afe451946fd37Aux

open Set

-- Monotonicity and comparison adapted from Taskce118ba595c8acdefcfb4802.
private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-u / 2) * (-1 / 2)) u :=
      h2.exp
    have h4 := h1.mul h3
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, Set.mem_Ioi] at hu
      have hu0 : 0 ≤ u := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith only [hu, hk0]
      rw [(hderiv u).deriv]
      have hfac : (k : ℝ) - u / 2 ≤ 0 := by linarith only [hu]
      have hpow : 0 ≤ u ^ (k - 1) := pow_nonneg hu0 _
      have hexp : 0 ≤ Real.exp (-u / 2) := (Real.exp_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hfac hpow) hexp
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

theorem scalarTail166 {x : ℝ} {d : ℕ} (_hd3 : 3 ≤ d) (hd105 : d ≤ 105)
    (hn : (1660000000000000 : ℝ) ≤ x) :
    Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤
      x / (11200 * Real.log x) := by
  let x0 : ℝ := 1660000000000000
  have hx0_le : x0 ≤ x := hn
  have hx0_pos : 0 < x0 := by norm_num [x0]
  have hx_pos := hx0_pos.trans_le hx0_le
  have hlogx0_lo : (34 : ℝ) ≤ Real.log x0 := by
    have hpow : (2 : ℝ) ^ 50 ≤ x0 := by norm_num [x0]
    have hle := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hle
    norm_num at hle
    linarith only [hle, Real.log_two_gt_d9]
  have hlogx0_hi : Real.log x0 ≤ (35.06361 : ℝ) := by
    have hpow : x0 ≤ (2 : ℝ) ^ 50 * (65 / 64 : ℝ) ^ 26 := by norm_num [x0]
    have hle := Real.log_le_log hx0_pos hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hle
    have h65 : Real.log (65 / 64 : ℝ) ≤ 1 / 64 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 65 / 64)
      linarith only [h1]
    norm_num at hle
    linarith only [hle, h65, Real.log_two_lt_d9]
  have hlogx_pos : 0 < Real.log x := by
    linarith only [Real.log_le_log hx0_pos hx0_le, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.69014 : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hpow : (d : ℝ) ≤ (2 : ℝ) ^ 6 * (33 / 32 : ℝ) ^ 17 := by
      calc (d : ℝ) ≤ 105 := by exact_mod_cast hd105
        _ ≤ (2 : ℝ) ^ 6 * (33 / 32 : ℝ) ^ 17 := by norm_num
    have hle := Real.log_le_log hd_pos hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hle
    have h33 : Real.log (33 / 32 : ℝ) ≤ 1 / 32 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 32)
      linarith only [h1]
    norm_num at hle
    linarith only [hle, h33, Real.log_two_lt_d9]
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsqx0 : (40743097 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.141592 : ℝ) ≤ Real.pi := Real.pi_gt_d6.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 35.06361 / 40743097 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 35.06361 / Real.sqrt x0 := by gcongr
      _ ≤ 35.06361 / 40743097 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 35.06361 ^ 2 / 40743097 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 35.06361 ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 2
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 35.06361 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 35.06361 ^ 2 / 40743097 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 35.06361 ^ 3 / 40743097 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 35.06361 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 35.06361 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 35.06361 ^ 3 / 40743097 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤
      (35.06361 ^ 3 / 40743097) / (8 * 3.141592) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (35.06361 ^ 3 / 40743097) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (35.06361 ^ 3 / 40743097) / (8 * 3.141592) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      4.69014 * (35.06361 ^ 2 / 40743097) / (2 * 3.141592) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤
        4.69014 * (35.06361 ^ 2 / 40743097) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.69014 * (35.06361 ^ 2 / 40743097)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.69014 * (35.06361 ^ 2 / 40743097)) / (2 * 3.141592) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤
      (3 / 4 : ℝ) * (35.06361 ^ 2 / 40743097) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 4.69014 * (35.06361 / 40743097) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 4.69014 := by
      linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  have hratio : 11200 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (11200 : ℝ) * Real.log x := by positivity
  rw [le_div_iff₀ hden_pos]
  have hlhs : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) * ((11200 : ℝ) * Real.log x) =
      x * (11200 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
        Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
        (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
        (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x))) := by
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    field_simp [hsqx_pos.ne', Real.pi_ne_zero]
    nlinarith only [hsq2]
  rw [hlhs]
  nlinarith only [hratio, hx_pos]

theorem scalarTail {x : ℝ} {d : ℕ} (hd3 : 3 ≤ d) (hd105 : d ≤ 105)
    (hn : (2 : ℝ) ^ 51 ≤ x) :
    Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤
      x / (11200 * Real.log x) :=
  scalarTail166 hd3 hd105 (le_trans (by norm_num) hn)

end Conjectures.Cuts.Task012dfcf29b7afe451946fd37Aux
