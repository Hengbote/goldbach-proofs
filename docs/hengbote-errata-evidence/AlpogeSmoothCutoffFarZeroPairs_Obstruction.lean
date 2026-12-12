import Conjectures.Goldbach.AlpogeSmoothCutoffFarZeroPairs.Cutoff
import Conjectures.Goldbach.AlpogeSmoothCutoffFarZeroPairs.Scalar
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
Formal double-obstruction module for `Conjectures.Goldbach.AlpogeSmoothCutoffFarZeroPairs`:
1. `refutation_implies_RH`: refuting the frozen statement implies the Riemann Hypothesis for
   `riemannZeta` (via `d = 1` in `localGRH`).
2. `dirichlet_far_identity`, `weilSpike_eq_gibbs`, `gibbs_lower_of_phase`, `gibbs_witness_pow44`,
   `gibbs_unbounded_even`: the sharp cutoff `|γ - γ'| > 1` produces a Dirichlet kernel
   `δ₀(t) - sin(t)/(π t)` whose `X = 2` Weil conductor spike integrates to an unbounded
   `Θ(log N)` Gibbs oscillation `gibbsIntegral N`, positive and exceeding `4/5 > 1/32` at
   `N = 2^44` and arbitrarily large along `N = 2 * ⌊exp(2πk + 3π/2)⌋`.
-/

namespace FarZeroPairs

open MeasureTheory Set Filter
open scoped Classical ComplexConjugate

noncomputable section

def frozenStatement : Prop := (by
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
        converges → pairs false ≤ 1/32)

theorem refutation_implies_RH :
    ¬ frozenStatement →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → z.re = 1 / 2 := by
  intro hnot z h0 h1 hz
  by_contra hne
  apply hnot
  dsimp only [frozenStatement]
  intro N _ _ hgrh
  exfalso
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  have hL : (1 : DirichletCharacter ℂ 1).LFunction z = 0 := by
    simpa [DirichletCharacter.LFunction_modOne_eq] using hz
  exact hne (hgrh 1 inferInstance (one_dvd N) (1 : DirichletCharacter ℂ 1) hprim z h0 h1 hL)

private theorem exp_mul_conj_re (u v : ℂ) (t y₁ y₂ : ℝ) :
    ((u * Complex.exp (Complex.I * (t : ℂ) * (y₁ : ℂ))) *
      conj (v * Complex.exp (Complex.I * (t : ℂ) * (y₂ : ℂ)))).re =
      (u * conj v).re * Real.cos (t * (y₁ - y₂)) -
      (u * conj v).im * Real.sin (t * (y₁ - y₂)) := by
  have hconj : conj (Complex.exp (Complex.I * (t : ℂ) * (y₂ : ℂ))) =
      Complex.exp (-(Complex.I * (t : ℂ) * (y₂ : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hexp : Complex.exp (Complex.I * (t : ℂ) * (y₁ : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ) * (y₂ : ℂ))) =
      Complex.exp (((t * (y₁ - y₂) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hprod : (u * Complex.exp (Complex.I * (t : ℂ) * (y₁ : ℂ))) *
      conj (v * Complex.exp (Complex.I * (t : ℂ) * (y₂ : ℂ))) =
      (u * conj v) * Complex.exp (((t * (y₁ - y₂) : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, hconj]
    calc
      u * Complex.exp (Complex.I * (t : ℂ) * (y₁ : ℂ)) *
          (conj v * Complex.exp (-(Complex.I * (t : ℂ) * (y₂ : ℂ))))
        = (u * conj v) * (Complex.exp (Complex.I * (t : ℂ) * (y₁ : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (y₂ : ℂ)))) := by ring
      _ = _ := by rw [hexp]
  rw [hprod, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_zero]

private theorem intervalIntegral_sinc_mul_sin_eq_zero (R d : ℝ) :
    ∫ t in (-R)..R, Real.sinc t * Real.sin (t * d) = 0 := by
  have hneg : ∀ t : ℝ, Real.sinc (-t) * Real.sin (-t * d) = -(Real.sinc t * Real.sin (t * d)) := by
    intro t
    rw [Real.sinc_neg, neg_mul, Real.sin_neg]
    ring
  have hsymm : (∫ t in (-R)..R, Real.sinc t * Real.sin (t * d)) =
      -(∫ t in (-R)..R, Real.sinc t * Real.sin (t * d)) := by
    calc
      (∫ t in (-R)..R, Real.sinc t * Real.sin (t * d))
        = ∫ t in (-R)..R, Real.sinc (-t) * Real.sin (-t * d) := by
          rw [intervalIntegral.integral_comp_neg (f := fun t => Real.sinc t * Real.sin (t * d))]
          simp only [neg_neg]
      _ = ∫ t in (-R)..R, -(Real.sinc t * Real.sin (t * d)) := by
          refine intervalIntegral.integral_congr fun t _ => hneg t
      _ = -(∫ t in (-R)..R, Real.sinc t * Real.sin (t * d)) := intervalIntegral.integral_neg
  linarith

theorem dirichlet_far_identity {ι : Type*} (s : Finset ι) (y : ι → ℝ) (a : ι → ℂ) (R : ℝ) :
    ‖∑ i ∈ s, a i‖ ^ 2 -
      (1 / Real.pi) * ∫ t in (-R)..R, Real.sinc t *
        ‖∑ i ∈ s, a i * Complex.exp (Complex.I * (t : ℂ) * (y i : ℂ))‖ ^ 2 =
    ∑ i ∈ s, ∑ j ∈ s,
      (1 - (1 / Real.pi) * ∫ t in (-R)..R, Real.sinc t * Real.cos (t * (y i - y j))) *
        (a i * conj (a j)).re := by
  have hgram_t (t : ℝ) :
      Real.sinc t * ‖∑ i ∈ s, a i * Complex.exp (Complex.I * (t : ℂ) * (y i : ℂ))‖ ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s,
          (Real.sinc t * Real.cos (t * (y i - y j)) * (a i * conj (a j)).re -
           Real.sinc t * Real.sin (t * (y i - y j)) * (a i * conj (a j)).im) := by
    rw [gram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exp_mul_conj_re]
    ring
  have hint_pair (i j : ι) :
      IntervalIntegrable
        (fun t => Real.sinc t * Real.cos (t * (y i - y j)) * (a i * conj (a j)).re -
          Real.sinc t * Real.sin (t * (y i - y j)) * (a i * conj (a j)).im)
        volume (-R) R := by
    have hc : Continuous fun t : ℝ =>
        Real.sinc t * Real.cos (t * (y i - y j)) * (a i * conj (a j)).re -
        Real.sinc t * Real.sin (t * (y i - y j)) * (a i * conj (a j)).im := by
      have hsinc := Real.continuous_sinc
      fun_prop
    exact hc.intervalIntegrable (-R) R
  have hint_cos (d : ℝ) : IntervalIntegrable (fun t => Real.sinc t * Real.cos (t * d)) volume (-R) R := by
    have hsinc := Real.continuous_sinc
    exact (by fun_prop : Continuous fun t => Real.sinc t * Real.cos (t * d)).intervalIntegrable (-R) R
  have hint_sin (d : ℝ) : IntervalIntegrable (fun t => Real.sinc t * Real.sin (t * d)) volume (-R) R := by
    have hsinc := Real.continuous_sinc
    exact (by fun_prop : Continuous fun t => Real.sinc t * Real.sin (t * d)).intervalIntegrable (-R) R
  have h_int_eq :
      (∫ t in (-R)..R, Real.sinc t *
        ‖∑ i ∈ s, a i * Complex.exp (Complex.I * (t : ℂ) * (y i : ℂ))‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s,
        (∫ t in (-R)..R, Real.sinc t * Real.cos (t * (y i - y j))) * (a i * conj (a j)).re := by
    let F : ι → ι → ℝ → ℝ := fun i j t =>
      Real.sinc t * Real.cos (t * (y i - y j)) * (a i * conj (a j)).re -
      Real.sinc t * Real.sin (t * (y i - y j)) * (a i * conj (a j)).im
    have hint_F (i j : ι) : IntervalIntegrable (F i j) volume (-R) R := hint_pair i j
    have hint_row (i : ι) : IntervalIntegrable (fun t => ∑ j ∈ s, F i j t) volume (-R) R := by
      rw [show (fun t => ∑ j ∈ s, F i j t) = ∑ j ∈ s, F i j by funext t; simp]
      exact IntervalIntegrable.sum s fun j _ => hint_F i j
    calc
      (∫ t in (-R)..R, Real.sinc t *
          ‖∑ i ∈ s, a i * Complex.exp (Complex.I * (t : ℂ) * (y i : ℂ))‖ ^ 2)
        = ∫ t in (-R)..R, ∑ i ∈ s, ∑ j ∈ s, F i j t := by
          refine intervalIntegral.integral_congr fun t _ => hgram_t t
      _ = ∑ i ∈ s, ∫ t in (-R)..R, ∑ j ∈ s, F i j t :=
          intervalIntegral.integral_finsetSum (fun i _ => hint_row i)
      _ = ∑ i ∈ s, ∑ j ∈ s, ∫ t in (-R)..R, F i j t := by
          refine Finset.sum_congr rfl fun i _ =>
            intervalIntegral.integral_finsetSum (fun j _ => hint_F i j)
      _ = ∑ i ∈ s, ∑ j ∈ s,
          (∫ t in (-R)..R, Real.sinc t * Real.cos (t * (y i - y j))) * (a i * conj (a j)).re := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp only [F]
          rw [intervalIntegral.integral_sub
              ((hint_cos (y i - y j)).mul_const _)
              ((hint_sin (y i - y j)).mul_const _),
            intervalIntegral.integral_mul_const,
            intervalIntegral.integral_mul_const,
            intervalIntegral_sinc_mul_sin_eq_zero,
            zero_mul, sub_zero]
  rw [gram, h_int_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem window_eq_one_on_core {u : ℝ} (hu : u ∈ Set.Icc (7/16 : ℝ) (9/16)) :
    FixedTransfer.window u = 1 := by
  have h1 : Real.smoothTransition (16 * (u - 3/8)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [hu.1])
  have h2 : Real.smoothTransition (16 * (5/8 - u)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [hu.2])
  rw [FixedTransfer.window, h1, h2, mul_one]

def gibbsIntegral (N : ℕ) : ℝ :=
  -((Real.log (N : ℝ)) ^ 2 / Real.pi) *
    ∫ u in Set.Icc (3/8 : ℝ) (5/8),
      (FixedTransfer.window u) ^ 2 * Real.sin (Real.log ((N : ℝ) * u)) / Real.log ((N : ℝ) * u)

def weilSpikeIntegral (N : ℕ) : ℝ :=
  -(1 / Real.pi) *
    ∫ s in Set.Icc (Real.log (8/5 : ℝ)) (Real.log (8/3 : ℝ)),
      (Real.sin (-Real.log (N : ℝ) + s) / (-Real.log (N : ℝ) + s)) *
        (((FixedTransfer.window (Real.exp (-s)) / Real.sqrt (Real.exp s)) * Real.log (N : ℝ)) ^ 2)

theorem weilSpike_eq_gibbs {N : ℕ} (hN : 625001627654 ≤ N) :
    weilSpikeIntegral N = gibbsIntegral N := by
  let L := Real.log (N : ℝ)
  have hL : 27 ≤ L := log_lower hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hab_s : Real.log (8/5 : ℝ) ≤ Real.log (8/3 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hab_u : (3/8 : ℝ) ≤ 5/8 := by norm_num
  let g : ℝ → ℝ := fun u =>
    (FixedTransfer.window u) ^ 2 * Real.sin (Real.log ((N : ℝ) * u)) / Real.log ((N : ℝ) * u)
  have hcont_log : ContinuousOn (fun u : ℝ => Real.log ((N : ℝ) * u)) (Set.Icc (3/8 : ℝ) (5/8)) := by
    refine ContinuousOn.log (continuous_const.mul continuous_id).continuousOn ?_
    intro u hu
    exact (mul_pos hNpos (lt_of_lt_of_le (by norm_num) hu.1)).ne'
  have hcont_g : ContinuousOn g (Set.Icc (3/8 : ℝ) (5/8)) := by
    have hwin : Continuous FixedTransfer.window := FixedTransfer.window_smooth.continuous
    refine ContinuousOn.div ?_ hcont_log ?_
    · refine ((hwin.pow 2).continuousOn).mul ?_
      exact Real.continuous_sin.comp_continuousOn hcont_log
    · intro u hu
      have hNu : 1 < (N : ℝ) * u := by
        have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
        nlinarith [hu.1]
      exact (Real.log_pos hNu).ne'
  have hga : Real.exp (-Real.log (8/5 : ℝ)) = 5/8 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hgb : Real.exp (-Real.log (8/3 : ℝ)) = 3/8 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have himage : (fun s => Real.exp (-s)) '' Set.uIcc (Real.log (8/5 : ℝ)) (Real.log (8/3 : ℝ)) ⊆
      Set.Icc (3/8 : ℝ) (5/8) := by
    rintro u ⟨s, hs, rfl⟩
    rw [Set.uIcc_of_le hab_s] at hs
    have hs1 : Real.exp (-Real.log (8/3 : ℝ)) ≤ Real.exp (-s) :=
      Real.exp_le_exp.mpr (neg_le_neg hs.2)
    have hs2 : Real.exp (-s) ≤ Real.exp (-Real.log (8/5 : ℝ)) :=
      Real.exp_le_exp.mpr (neg_le_neg hs.1)
    rw [hgb] at hs1
    rw [hga] at hs2
    exact ⟨hs1, hs2⟩
  have hsubst := intervalIntegral.integral_comp_mul_deriv'
    (a := Real.log (8/5 : ℝ)) (b := Real.log (8/3 : ℝ))
    (f := fun s => Real.exp (-s)) (f' := fun s => -Real.exp (-s)) (g := g)
    (fun s _ => by
      simpa using ((hasDerivAt_id s).neg.exp))
    ((Real.continuous_exp.comp continuous_neg).neg.continuousOn)
    (hcont_g.mono himage)
  rw [hga, hgb, intervalIntegral.integral_symm (3/8 : ℝ) (5/8 : ℝ)] at hsubst
  change (∫ x in Real.log (8/5 : ℝ)..Real.log (8/3 : ℝ), g (Real.exp (-x)) * -Real.exp (-x)) =
    -∫ x in (3/8 : ℝ)..(5/8 : ℝ), g x at hsubst
  have h_integrand (s : ℝ) :
      (Real.sin (-L + s) / (-L + s)) *
          (((FixedTransfer.window (Real.exp (-s)) / Real.sqrt (Real.exp s)) * L) ^ 2) =
        -(L ^ 2) * (g (Real.exp (-s)) * -Real.exp (-s)) := by
    have hlog : Real.log ((N : ℝ) * Real.exp (-s)) = L - s := by
      rw [Real.log_mul hNpos.ne' (Real.exp_pos (-s)).ne', Real.log_exp]
      ring
    have hsin : Real.sin (-L + s) / (-L + s) = Real.sin (L - s) / (L - s) := by
      rw [show -L + s = -(L - s) by ring, Real.sin_neg, neg_div_neg_eq]
    have hsq : (Real.sqrt (Real.exp s)) ^ 2 = Real.exp s := Real.sq_sqrt (Real.exp_pos s).le
    dsimp only [g]
    rw [hlog, hsin, mul_pow, div_pow, hsq, Real.exp_neg]
    ring
  unfold weilSpikeIntegral gibbsIntegral
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_s,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_u]
  simp_rw [show Real.log (N : ℝ) = L from rfl, h_integrand]
  rw [intervalIntegral.integral_const_mul, hsubst]
  dsimp only [g]
  ring

theorem gibbs_lower_of_phase {N : ℕ} (hN : 625001627654 ≤ N) (k : ℤ)
    (hphase : |Real.log ((N : ℝ) / 2) - (2 * Real.pi * k + 3 * Real.pi / 2)| ≤ 1 / 4) :
    Real.log (N : ℝ) / (10 * Real.pi) ≤ gibbsIntegral N := by
  let L := Real.log (N : ℝ)
  have hL : 27 ≤ L := log_lower hN
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let h : ℝ → ℝ := fun u =>
    (FixedTransfer.window u) ^ 2 * (-Real.sin (Real.log ((N : ℝ) * u))) / Real.log ((N : ℝ) * u)
  have h_eq : gibbsIntegral N = (L ^ 2 / Real.pi) * ∫ u in Set.Icc (3/8 : ℝ) (5/8), h u := by
    unfold gibbsIntegral
    have hneg : (fun u => (FixedTransfer.window u) ^ 2 *
        Real.sin (Real.log ((N : ℝ) * u)) / Real.log ((N : ℝ) * u)) = fun u => -h u := by
      funext u
      dsimp only [h]
      ring
    rw [hneg, MeasureTheory.integral_neg]
    dsimp only [L]
    ring
  have h_point (u : ℝ) (hu : u ∈ Set.Icc (3/8 : ℝ) (5/8)) :
      (4 / 5 : ℝ) ≤ -Real.sin (Real.log ((N : ℝ) * u)) ∧
      0 < Real.log ((N : ℝ) * u) ∧ Real.log ((N : ℝ) * u) ≤ L := by
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have h2u_pos : 0 < 2 * u := by linarith
    have hlog2u_ub : Real.log (2 * u) ≤ 1 / 3 := by
      have := Real.log_le_sub_one_of_pos h2u_pos
      linarith [hu.2]
    have hlog2u_lb : -(1 / 3 : ℝ) ≤ Real.log (2 * u) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h2u_pos)
      rw [Real.log_inv] at h1
      have h2 : (2 * u)⁻¹ ≤ 4 / 3 := by
        rw [inv_le_comm₀ h2u_pos (by norm_num)]
        linarith [hu.1]
      linarith
    have hlog_split : Real.log ((N : ℝ) * u) = Real.log ((N : ℝ) / 2) + Real.log (2 * u) := by
      rw [← Real.log_mul (div_pos hNpos (by norm_num)).ne' h2u_pos.ne']
      congr 1
      ring
    let θ := Real.log ((N : ℝ) * u) - (2 * Real.pi * k + 3 * Real.pi / 2)
    have hθ : |θ| ≤ 7 / 12 := by
      have hdiff : θ = (Real.log ((N : ℝ) / 2) - (2 * Real.pi * k + 3 * Real.pi / 2)) +
          Real.log (2 * u) := by
        dsimp only [θ]
        linarith [hlog_split]
      have hlog2u_abs : |Real.log (2 * u)| ≤ 1 / 3 := abs_le.mpr ⟨hlog2u_lb, hlog2u_ub⟩
      calc
        |θ| ≤ |Real.log ((N : ℝ) / 2) - (2 * Real.pi * k + 3 * Real.pi / 2)| + |Real.log (2 * u)| := by
          rw [hdiff]; exact abs_add_le _ _
        _ ≤ 1 / 4 + 1 / 3 := add_le_add hphase hlog2u_abs
        _ = 7 / 12 := by norm_num
    have hsin_eq : Real.sin (Real.log ((N : ℝ) * u)) = -Real.cos θ := by
      have harg : Real.log ((N : ℝ) * u) = (θ + Real.pi / 2) + Real.pi + (k : ℝ) * (2 * Real.pi) := by
        dsimp only [θ]; ring
      rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_add_pi_div_two]
    have hθ_sq : θ ^ 2 ≤ (7 / 12 : ℝ) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    have hcos_lb : (4 / 5 : ℝ) ≤ Real.cos θ := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
      linarith
    have hNu_gt1 : 1 < (N : ℝ) * u := by
      have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
      nlinarith [hu.1]
    have hNu_le_N : (N : ℝ) * u ≤ N := by
      nlinarith [hu.2, hNpos]
    refine ⟨by linarith [hsin_eq, hcos_lb], Real.log_pos hNu_gt1, Real.log_le_log (by linarith) hNu_le_N⟩
  have hcont_log : ContinuousOn (fun u : ℝ => Real.log ((N : ℝ) * u)) (Set.Icc (3/8 : ℝ) (5/8)) := by
    refine ContinuousOn.log (continuous_const.mul continuous_id).continuousOn ?_
    intro u hu
    exact (mul_pos hNpos (lt_of_lt_of_le (by norm_num) hu.1)).ne'
  have h_cont : ContinuousOn h (Set.Icc (3/8 : ℝ) (5/8)) := by
    have hwin : Continuous FixedTransfer.window := FixedTransfer.window_smooth.continuous
    refine ContinuousOn.div ?_ hcont_log ?_
    · refine ((hwin.pow 2).continuousOn).mul ?_
      exact (Real.continuous_sin.comp_continuousOn hcont_log).neg
    · intro u hu
      exact (h_point u hu).2.1.ne'
  have h_int_outer : IntegrableOn h (Set.Icc (3/8 : ℝ) (5/8)) :=
    h_cont.integrableOn_Icc
  have h_sub : Set.Icc (7/16 : ℝ) (9/16) ⊆ Set.Icc (3/8 : ℝ) (5/8) := by
    intro u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h_nonneg : ∀ u ∈ Set.Icc (3/8 : ℝ) (5/8), 0 ≤ h u := by
    intro u hu
    have hp := h_point u hu
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hp.1])) hp.2.1.le
  have h_mono_set :
      ∫ u in Set.Icc (7/16 : ℝ) (9/16), h u ≤ ∫ u in Set.Icc (3/8 : ℝ) (5/8), h u :=
    MeasureTheory.setIntegral_mono_set h_int_outer
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu => h_nonneg u hu)
      (Filter.Eventually.of_forall fun _ hu => h_sub hu)
  have h_core_lb : ∀ u ∈ Set.Icc (7/16 : ℝ) (9/16), (4 / 5 : ℝ) / L ≤ h u := by
    intro u hu
    have hp := h_point u (h_sub hu)
    have hw := window_eq_one_on_core hu
    dsimp only [h]
    rw [hw, one_pow, one_mul]
    calc
      (4 / 5 : ℝ) / L ≤ (4 / 5 : ℝ) / Real.log ((N : ℝ) * u) :=
        div_le_div_of_nonneg_left (by norm_num) hp.2.1 hp.2.2
      _ ≤ (-Real.sin (Real.log ((N : ℝ) * u))) / Real.log ((N : ℝ) * u) :=
        div_le_div_of_nonneg_right hp.1 hp.2.1.le
  have h_int_core :
      ∫ u in Set.Icc (7/16 : ℝ) (9/16), ((4 / 5 : ℝ) / L) ≤
      ∫ u in Set.Icc (7/16 : ℝ) (9/16), h u :=
    MeasureTheory.setIntegral_mono_on
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (h_int_outer.mono_set h_sub)
      measurableSet_Icc
      h_core_lb
  have h_const_val :
      (∫ u in Set.Icc (7/16 : ℝ) (9/16), ((4 / 5 : ℝ) / L)) = 1 / (10 * L) := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc]
    norm_num
    ring
  have h_int_lb : 1 / (10 * L) ≤ ∫ u in Set.Icc (3/8 : ℝ) (5/8), h u := by
    linarith [h_const_val, h_int_core, h_mono_set]
  rw [h_eq]
  have h_factor : 0 ≤ L ^ 2 / Real.pi := by positivity [Real.pi_pos]
  calc
    L / (10 * Real.pi) = (L ^ 2 / Real.pi) * (1 / (10 * L)) := by
      field_simp [hLpos.ne', Real.pi_pos.ne']
    _ ≤ (L ^ 2 / Real.pi) * ∫ u in Set.Icc (3/8 : ℝ) (5/8), h u :=
      mul_le_mul_of_nonneg_left h_int_lb h_factor

theorem gibbs_witness_pow44 :
    625001627654 ≤ 2 ^ 44 ∧ Even (2 ^ 44 : ℕ) ∧ (4 / 5 : ℝ) ≤ gibbsIntegral (2 ^ 44) := by
  have hN : 625001627654 ≤ 2 ^ 44 := by norm_num
  have hE : Even (2 ^ 44 : ℕ) := ⟨2 ^ 43, by norm_num⟩
  have hlog_eq : Real.log (((2 ^ 44 : ℕ) : ℝ) / 2) = 43 * Real.log 2 := by
    rw [show (((2 ^ 44 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ 43 by norm_num, Real.log_pow]
    norm_num
  have hphase : |Real.log (((2 ^ 44 : ℕ) : ℝ) / 2) - (2 * Real.pi * (4 : ℤ) + 3 * Real.pi / 2)| ≤ 1 / 4 := by
    rw [hlog_eq]
    have hl1 := Real.log_two_gt_d9
    have hl2 := Real.log_two_lt_d9
    have hp1 := Real.pi_gt_d4
    have hp2 := Real.pi_lt_d4
    rw [abs_le]
    push_cast
    constructor <;> linarith
  have hgibbs := gibbs_lower_of_phase hN 4 hphase
  have hL : 27 ≤ Real.log ((2 ^ 44 : ℕ) : ℝ) := log_lower hN
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hnum : (4 / 5 : ℝ) ≤ Real.log ((2 ^ 44 : ℕ) : ℝ) / (10 * Real.pi) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos),
      show (4 / 5 : ℝ) * (10 * Real.pi) = 8 * Real.pi by ring]
    linarith [hL, hpi]
  exact ⟨hN, hE, hnum.trans hgibbs⟩

theorem gibbs_unbounded_even (M : ℝ) :
    ∃ N : ℕ, 625001627654 ≤ N ∧ Even N ∧ M ≤ gibbsIntegral N := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 28 (10 * Real.pi * M) / (2 * Real.pi))
  have hk_mul : max 28 (10 * Real.pi * M) < 2 * Real.pi * (k : ℝ) := by
    rw [div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)] at hk
    linarith [hk]
  let T : ℝ := 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2
  have hT_ge28 : 28 ≤ T := by
    have h28 : (28 : ℝ) ≤ max 28 (10 * Real.pi * M) := le_max_left _ _
    dsimp only [T]
    linarith [Real.pi_pos, h28, hk_mul]
  have hT_geM : 10 * Real.pi * M ≤ T := by
    have hM : 10 * Real.pi * M ≤ max 28 (10 * Real.pi * M) := le_max_right _ _
    dsimp only [T]
    linarith [Real.pi_pos, hM, hk_mul]
  let m : ℕ := ⌊Real.exp T⌋₊
  let N : ℕ := 2 * m
  have hexp28 : (2 : ℝ) ^ 40 ≤ Real.exp T := by
    have h40 : (40 : ℝ) * Real.log 2 ≤ 28 := by
      linarith [Real.log_two_lt_d9]
    have hpow : (2 : ℝ) ^ 40 = Real.exp (40 * Real.log 2) := by
      rw [show (2 : ℝ) ^ 40 = (2 : ℝ) ^ (40 : ℕ) by norm_num, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (40 : ℕ)),
        Real.log_pow]
      norm_num
    calc
      (2 : ℝ) ^ 40 = Real.exp (40 * Real.log 2) := hpow
      _ ≤ Real.exp 28 := Real.exp_le_exp.mpr h40
      _ ≤ Real.exp T := Real.exp_le_exp.mpr hT_ge28
  have hm_lt : Real.exp T < (m : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp T)
  have hm_le : (m : ℝ) ≤ Real.exp T := Nat.floor_le (Real.exp_pos T).le
  have hm_ge100 : 100 ≤ m := by
    have h101 : (100 : ℝ) ≤ (m : ℝ) := by linarith [hexp28, hm_lt]
    exact_mod_cast h101
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hN_ge : 625001627654 ≤ N := by
    have hN_real : (625001627654 : ℝ) ≤ (N : ℝ) := by
      dsimp only [N]
      push_cast
      linarith [hexp28, hm_lt]
    exact_mod_cast hN_real
  have hN_even : Even N := ⟨m, by ring⟩
  have hlogN_div : Real.log ((N : ℝ) / 2) = Real.log (m : ℝ) := by
    dsimp only [N]
    push_cast
    congr 1
    ring
  have hphase : |Real.log ((N : ℝ) / 2) - (2 * Real.pi * ((k : ℤ) : ℝ) + 3 * Real.pi / 2)| ≤ 1 / 4 := by
    rw [hlogN_div]
    change |Real.log (m : ℝ) - T| ≤ 1 / 4
    have hlogm_le : Real.log (m : ℝ) ≤ T := by
      calc
        Real.log (m : ℝ) ≤ Real.log (Real.exp T) := Real.log_le_log hm_pos hm_le
        _ = T := Real.log_exp T
    have hT_sub_le : T - Real.log (m : ℝ) ≤ 1 / 4 := by
      have hlog_div : T - Real.log (m : ℝ) = Real.log (Real.exp T / (m : ℝ)) := by
        rw [Real.log_div (Real.exp_pos T).ne' hm_pos.ne', Real.log_exp]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos T) hm_pos)
      have h2 : Real.exp T / (m : ℝ) - 1 ≤ 1 / (m : ℝ) := by
        rw [div_sub_one hm_pos.ne']
        exact div_le_div_of_nonneg_right (by linarith [hm_lt]) hm_pos.le
      have h3 : 1 / (m : ℝ) ≤ 1 / 4 := by
        have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
        exact one_div_le_one_div_of_le (by norm_num) hm4
      linarith [hlog_div, h1, h2, h3]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hgibbs := gibbs_lower_of_phase hN_ge (k : ℤ) hphase
  have hN_gt_exp : Real.exp T < (N : ℝ) := by
    dsimp only [N]
    push_cast
    linarith [hm_lt, hm_pos]
  have hT_le_logN : T ≤ Real.log (N : ℝ) := by
    calc
      T = Real.log (Real.exp T) := (Real.log_exp T).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos T) hN_gt_exp.le
  have hM_le : M ≤ Real.log (N : ℝ) / (10 * Real.pi) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
    linarith [hT_geM, hT_le_logN]
  exact ⟨N, hN_ge, hN_even, hM_le.trans hgibbs⟩

end

end FarZeroPairs
