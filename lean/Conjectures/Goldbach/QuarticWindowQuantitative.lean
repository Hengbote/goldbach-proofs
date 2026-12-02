import Mathlib
import Conjectures.Goldbach.QuarticEighthMomentRestricted

/-!
Quartic eighth moment: window quantitative bounds

* first-moment dichotomy on `X at least 100 S_P (H+1)^2`;
* quantitative second-moment estimate `X * |Delta_2| at most 24 S_P (H+1)^3`
  (integer form), evenness of `Delta_2`, offset/raw moment conversion;
* H2 quantitative theorem `E8 at most C M^eps |A|^4 (1 + (H+1)^3/X)`;
* H3 theorem `E8 at most C M^eps |A|^4` for `X at least 100 S_P (H+1)^3`;
* general quartic product identity for the `Delta_1 = 0` case (integer
  normalisation, equivalent to `2(Fx - Fy) = e2(x)^2 - e2(y)^2`).

Depends on `Conjectures.Goldbach.QuarticEighthMomentRestricted` for the
uniform fixed-target fibre bound.
-/

open Finset
open scoped BigOperators





open Finset
open scoped BigOperators

namespace Quartic8

open QuarticWindowResearch


set_option maxHeartbeats 4000000 in
def S (P : Polynomial ℤ) : ℕ :=
  (P.coeff 1).natAbs + (P.coeff 2).natAbs + (P.coeff 3).natAbs + (P.coeff 4).natAbs + 1


set_option maxHeartbeats 4000000 in
def thresholdSq (P : Polynomial ℤ) : ℕ := 100 * S P


set_option maxHeartbeats 4000000 in
theorem eq_zero_of_mul_add_eq_zero {A d r : ℤ} (heq : A * d + r = 0) (hr : |r| < |A|) :
    d = 0 := by
  have hA : A * d = -r := by linarith
  have habs : |A| * |d| = |r| := by rw [← abs_mul, hA, abs_neg]
  have hApos : 0 < |A| := lt_of_le_of_lt (abs_nonneg r) hr
  by_contra hd
  have hdge : 1 ≤ |d| := by
    have hpos : 0 < |d| := abs_pos.mpr hd
    omega
  have hle : |A| * 1 ≤ |A| * |d| := mul_le_mul_of_nonneg_left hdge (abs_nonneg A)
  rw [mul_one] at hle
  linarith


set_option maxHeartbeats 4000000 in
theorem abs_lower_add (a b : ℤ) : |a| - |b| ≤ |a + b| := by
  have h := abs_add_le (a + b) (-b)
  rw [add_neg_cancel_right, abs_neg] at h
  have h' : |a| = |a + b + -b| := by ring_nf
  rw [h'] at h
  linarith


set_option maxHeartbeats 4000000 in
theorem abs_coeff_le_S (P : Polynomial ℤ) (j : ℕ) (hj : j ∈ Finset.Icc 1 4) :
    |P.coeff j| ≤ (S P : ℤ) := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj4 : j ≤ 4 := (Finset.mem_Icc.mp hj).2
  have hS : (S P : ℤ) =
      ((P.coeff 1).natAbs : ℤ) + ((P.coeff 2).natAbs : ℤ) + ((P.coeff 3).natAbs : ℤ) +
        ((P.coeff 4).natAbs : ℤ) + 1 := by simp [S]
  rw [hS]
  interval_cases j
  · simp only [Int.natCast_natAbs]
    linarith [abs_nonneg (P.coeff 2), abs_nonneg (P.coeff 3), abs_nonneg (P.coeff 4)]
  · simp only [Int.natCast_natAbs]
    linarith [abs_nonneg (P.coeff 1), abs_nonneg (P.coeff 3), abs_nonneg (P.coeff 4)]
  · simp only [Int.natCast_natAbs]
    linarith [abs_nonneg (P.coeff 1), abs_nonneg (P.coeff 2), abs_nonneg (P.coeff 4)]
  · simp only [Int.natCast_natAbs]
    linarith [abs_nonneg (P.coeff 1), abs_nonneg (P.coeff 2), abs_nonneg (P.coeff 3)]


set_option maxHeartbeats 4000000 in
theorem moment_le_pow (u : Fin 4 → ℤ) (H : ℕ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ (H : ℤ)) (j : ℕ) :
    0 ≤ moment u j ∧ moment u j ≤ 4 * ((H : ℤ)) ^ j := by
  constructor
  · exact Finset.sum_nonneg fun i _ => pow_nonneg (hu i).1 j
  calc moment u j ≤ ∑ _i : Fin 4, ((H : ℤ)) ^ j := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (hu i).1 (hu i).2 j
    _ = 4 * ((H : ℤ)) ^ j := by simp


set_option maxHeartbeats 4000000 in
theorem abs_moment_diff_le (u v : Fin 4 → ℤ) (H : ℕ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ (H : ℤ)) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ (H : ℤ)) (j : ℕ) :
    |moment u j - moment v j| ≤ 4 * ((H : ℤ) + 1) ^ j := by
  have hup := (moment_le_pow u H hu j).2
  have hvp := (moment_le_pow v H hv j).2
  have hv0 := (moment_le_pow v H hv j).1
  have hu0 := (moment_le_pow u H hu j).1
  have h0 : 0 ≤ (H : ℤ) := by exact_mod_cast Nat.zero_le H
  have hHj : ((H : ℤ)) ^ j ≤ ((H : ℤ) + 1) ^ j :=
    pow_le_pow_left₀ h0 (by linarith) j
  have h4 : 4 * ((H : ℤ)) ^ j ≤ 4 * ((H : ℤ) + 1) ^ j :=
    mul_le_mul_of_nonneg_left hHj (by norm_num)
  have hupper : moment u j - moment v j ≤ 4 * ((H : ℤ) + 1) ^ j := by linarith
  have hlower : -(4 * ((H : ℤ) + 1) ^ j) ≤ moment u j - moment v j := by
    have : moment v j - moment u j ≤ 4 * ((H : ℤ) + 1) ^ j := by linarith
    linarith
  rw [abs_le]
  exact ⟨hlower, hupper⟩


set_option maxHeartbeats 4000000 in
theorem first_moment_eq_of_sq (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (X H : ℕ) (hX : thresholdSq P * (H + 1) ^ 2 ≤ X)
    (a b : Fin 4 → ℕ)
    (hab : ∀ i, a i ∈ Finset.Icc X (X + H) ∧ b i ∈ Finset.Icc X (X + H))
    (heval : (∑ i, P.eval (a i : ℤ)) = ∑ i, P.eval (b i : ℤ)) :
    moment (fun i => (a i : ℤ) - X) 1 = moment (fun i => (b i : ℤ) - X) 1 := by
  classical
  let c := P.coeff
  have hfour : c 4 ≠ 0 := by
    change P.coeff 4 ≠ 0
    rw [← hP, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hP)
  let u (i : Fin 4) : ℤ := (a i : ℤ) - X
  let v (i : Fin 4) : ℤ := (b i : ℤ) - X
  have uv (i : Fin 4) : (0 ≤ u i ∧ u i ≤ (H : ℤ)) ∧ (0 ≤ v i ∧ v i ≤ (H : ℤ)) := by
    have hi := hab i
    simp only [Finset.mem_Icc] at hi
    dsimp [u, v]
    omega
  let d (j : ℕ) : ℤ := moment u j - moment v j
  have hd (j : ℕ) (hj : j ≤ 4) : |d j| ≤ 4 * ((H : ℤ) + 1) ^ j := by
    dsimp [d]
    exact abs_moment_diff_le u v H (fun i => (uv i).1) (fun i => (uv i).2) j
  have eval (y : ℤ) : P.eval y = c 0 + c 1 * y + c 2 * y ^ 2 + c 3 * y ^ 3 + c 4 * y ^ 4 := by
    rw [Polynomial.eval_eq_sum_range, hP]
    simp [Finset.sum_range_succ, c]
  have equation : (X : ℤ) * ((X : ℤ) * ((X : ℤ) * (4 * c 4 * d 1) +
        (6 * c 4 * d 2 + 3 * c 3 * d 1)) +
      (4 * c 4 * d 3 + 3 * c 3 * d 2 + 2 * c 2 * d 1)) +
      (c 4 * d 4 + c 3 * d 3 + c 2 * d 2 + c 1 * d 1) = 0 := by
    simp only [Fin.sum_univ_four, eval] at heval
    dsimp [d, moment, u, v]
    simp only [Fin.sum_univ_four]
    linear_combination heval
  have hEq : (4 * c 4 * (X : ℤ) ^ 3 + 3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1) * d 1 +
      (6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
      (4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4 = 0 := by
    linear_combination equation
  let S' : ℤ := (S P : ℤ)
  have hS'pos : 0 < S' := by
    have h1 : 1 ≤ S P := by simp only [S]; omega
    have h2 : (0 : ℤ) < (S P : ℤ) := by exact_mod_cast h1
    simpa [S'] using h2
  have hS'ge1 : 1 ≤ S' := by omega
  have hscale : (100 * S') * ((H : ℤ) + 1) ^ 2 ≤ (X : ℤ) := by
    have h := hX
    simp only [thresholdSq] at h
    have h' : ((100 * S P : ℕ) : ℤ) * ((H + 1 : ℕ) : ℤ) ^ 2 ≤ (X : ℤ) := by exact_mod_cast h
    push_cast at h'
    simpa [S'] using h'
  have hX100 : 100 * S' ≤ (X : ℤ) := by
    have hK1 : (1 : ℤ) ≤ ((H : ℤ) + 1) ^ 2 := by
      have h0 : (0 : ℤ) ≤ H := by exact_mod_cast Nat.zero_le H
      nlinarith [sq_nonneg ((H : ℤ) + 1)]
    have hnonneg : 0 ≤ 100 * S' := by linarith
    calc 100 * S' = 100 * S' * 1 := by ring
      _ ≤ 100 * S' * ((H : ℤ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hK1 hnonneg
      _ = (100 * S') * ((H : ℤ) + 1) ^ 2 := by ring
      _ ≤ (X : ℤ) := hscale
  have hX1 : (1 : ℤ) ≤ (X : ℤ) := by
    have h0 : 0 < (X : ℤ) := by nlinarith [hX100, hS'ge1]
    omega
  have hXpos : (0 : ℤ) ≤ (X : ℤ) := by linarith
  have hK1 : (1 : ℤ) ≤ (H : ℤ) + 1 := by
    have h0 : (0 : ℤ) ≤ H := by exact_mod_cast Nat.zero_le H
    linarith
  have hKsq : ((H : ℤ) + 1) ^ 2 ≤ (X : ℤ) := by
    have h100 : (1 : ℤ) ≤ 100 * S' := by nlinarith [hS'ge1]
    have h := mul_le_mul_of_nonneg_right h100 (sq_nonneg ((H : ℤ) + 1))
    have h' : (100 * S') * ((H : ℤ) + 1) ^ 2 ≤ (X : ℤ) := hscale
    rw [one_mul] at h
    linarith
  have hKleX : (H : ℤ) + 1 ≤ (X : ℤ) := by nlinarith [hKsq, hK1]
  have hX2pos : (0 : ℤ) ≤ (X : ℤ) ^ 2 := sq_nonneg _
  have hSX2 : 100 * (S' * (X : ℤ) ^ 2) ≤ (X : ℤ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hX100 (sq_nonneg (X : ℤ))
    calc 100 * (S' * (X : ℤ) ^ 2) = (100 * S') * (X : ℤ) ^ 2 := by ring
      _ ≤ (X : ℤ) * (X : ℤ) ^ 2 := h
      _ = (X : ℤ) ^ 3 := by ring
  have hSX : 100 * (S' * (X : ℤ)) ≤ (X : ℤ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hX100 hXpos
    calc 100 * (S' * (X : ℤ)) = (100 * S') * (X : ℤ) := by ring
      _ ≤ (X : ℤ) * (X : ℤ) := h
      _ = (X : ℤ) ^ 2 := by ring
  have h300 : 300 * (S' * (X : ℤ) ^ 2) ≤ 3 * (X : ℤ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hSX2 (show (0 : ℤ) ≤ 3 by norm_num)
    calc 300 * (S' * (X : ℤ) ^ 2) = 3 * (100 * (S' * (X : ℤ) ^ 2)) := by ring
      _ ≤ 3 * (X : ℤ) ^ 3 := h
  have h200 : 200 * (S' * (X : ℤ)) ≤ 2 * (X : ℤ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hSX (show (0 : ℤ) ≤ 2 by norm_num)
    calc 200 * (S' * (X : ℤ)) = 2 * (100 * (S' * (X : ℤ))) := by ring
      _ ≤ 2 * (X : ℤ) ^ 2 := h
  have hX2le3 : (X : ℤ) ^ 2 ≤ (X : ℤ) ^ 3 := by
    have h : (0 : ℤ) ≤ (X : ℤ) ^ 2 * ((X : ℤ) - 1) := by
      have h1 : (0 : ℤ) ≤ (X : ℤ) ^ 2 := sq_nonneg _
      have h2 : (0 : ℤ) ≤ (X : ℤ) - 1 := by linarith
      exact mul_nonneg h1 h2
    nlinarith
  have hcore : 3 * S' * (X : ℤ) ^ 2 + 2 * S' * (X : ℤ) + S' ≤ 3 * (X : ℤ) ^ 3 := by
    nlinarith [h300, h200, hX100, hX1, hX2le3, sq_nonneg (X : ℤ)]
  have hcle : ∀ j : ℕ, j ∈ Finset.Icc 1 4 → |c j| ≤ S' := by
    intro j hj
    have := abs_coeff_le_S P j hj
    simpa [c, S'] using this
  have hc1 := hcle 1 (by simp)
  have hc2 := hcle 2 (by simp)
  have hc3 := hcle 3 (by simp)
  have hc4 := hcle 4 (by simp)
  have hc4pos : 1 ≤ |c 4| := by
    have := abs_pos.mpr hfour
    omega
  have hX3nonneg : (0 : ℤ) ≤ (X : ℤ) ^ 3 := pow_nonneg hXpos 3
  have norm1 : ∀ k : ℤ, |k * (X : ℤ) ^ 3| = |k| * (X : ℤ) ^ 3 := by
    intro k
    rw [abs_mul, abs_pow, abs_of_nonneg hXpos]
  have norm2 : ∀ k : ℤ, |k * (X : ℤ) ^ 2| = |k| * (X : ℤ) ^ 2 := by
    intro k
    rw [abs_mul, abs_pow, abs_of_nonneg hXpos]
  have norm3 : ∀ k : ℤ, |k * (X : ℤ)| = |k| * (X : ℤ) := by
    intro k
    rw [abs_mul, abs_of_nonneg hXpos]
  have hB1a : (4 : ℤ) * |c 4| * (X : ℤ) ^ 3 =
      |4 * c 4 * (X : ℤ) ^ 3| := by
    rw [norm1 (4 * c 4), abs_mul]
    norm_num
  have hB1b : |3 * c 3 * (X : ℤ) ^ 2| = 3 * |c 3| * (X : ℤ) ^ 2 := by
    rw [norm2 (3 * c 3), abs_mul]
    norm_num
  have hB1c : |2 * c 2 * (X : ℤ)| = 2 * |c 2| * (X : ℤ) := by
    rw [norm3 (2 * c 2), abs_mul]
    norm_num
  have hB1 : (X : ℤ) ^ 3 ≤ |4 * c 4 * (X : ℤ) ^ 3 + 3 * c 3 * (X : ℤ) ^ 2 +
      2 * c 2 * (X : ℤ) + c 1| := by
    have htri : |4 * c 4 * (X : ℤ) ^ 3 + 3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1| ≥
        |4 * c 4 * (X : ℤ) ^ 3| -
          |3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1| := by
      have h := abs_lower_add (4 * c 4 * (X : ℤ) ^ 3)
        (3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1)
      have e : 4 * c 4 * (X : ℤ) ^ 3 + (3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1) =
          4 * c 4 * (X : ℤ) ^ 3 + 3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1 := by ring
      rw [e] at h
      linarith
    have hrest : |3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1| ≤
        3 * |c 3| * (X : ℤ) ^ 2 + 2 * |c 2| * (X : ℤ) + |c 1| := by
      have h1 := abs_add_le (3 * c 3 * (X : ℤ) ^ 2) (2 * c 2 * (X : ℤ) + c 1)
      have h2 := abs_add_le (2 * c 2 * (X : ℤ)) (c 1)
      calc |3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1|
          = |3 * c 3 * (X : ℤ) ^ 2 + (2 * c 2 * (X : ℤ) + c 1)| := by ring_nf
        _ ≤ |3 * c 3 * (X : ℤ) ^ 2| + |2 * c 2 * (X : ℤ) + c 1| := h1
        _ ≤ |3 * c 3 * (X : ℤ) ^ 2| + (|2 * c 2 * (X : ℤ)| + |c 1|) := by linarith
        _ = _ := by rw [hB1b, hB1c]; ring
    have hnum : 4 * |c 4| * (X : ℤ) ^ 3 - (3 * |c 3| * (X : ℤ) ^ 2 + 2 * |c 2| * (X : ℤ) + |c 1|)
        ≥ (X : ℤ) ^ 3 := by
      nlinarith [hc1, hc2, hc3, hc4, hc4pos, hcore, hX3nonneg]
    linarith [htri, hrest]
  have hB2le : |6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2| ≤ 7 * S' * (X : ℤ) ^ 2 := by
    have h1 := abs_add_le (6 * c 4 * (X : ℤ) ^ 2) (3 * c 3 * (X : ℤ) + c 2)
    have h2 := abs_add_le (3 * c 3 * (X : ℤ)) (c 2)
    have ha : |6 * c 4 * (X : ℤ) ^ 2| = 6 * |c 4| * (X : ℤ) ^ 2 := by
      rw [norm2 (6 * c 4), abs_mul]; norm_num
    have hb : |3 * c 3 * (X : ℤ)| = 3 * |c 3| * (X : ℤ) := by
      rw [norm3 (3 * c 3), abs_mul]; norm_num
    have h3 : |6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2| ≤
        6 * |c 4| * (X : ℤ) ^ 2 + 3 * |c 3| * (X : ℤ) + |c 2| := by
      calc _ = |6 * c 4 * (X : ℤ) ^ 2 + (3 * c 3 * (X : ℤ) + c 2)| := by ring_nf
        _ ≤ |6 * c 4 * (X : ℤ) ^ 2| + |3 * c 3 * (X : ℤ) + c 2| := h1
        _ ≤ |6 * c 4 * (X : ℤ) ^ 2| + (|3 * c 3 * (X : ℤ)| + |c 2|) := by linarith
        _ = _ := by rw [ha, hb]; ring
    nlinarith [h3, hc2, hc3, hc4, hS'pos, hX1, hXpos]
  have hB3le : |4 * c 4 * (X : ℤ) + c 3| ≤ 5 * S' * (X : ℤ) := by
    have h1 := abs_add_le (4 * c 4 * (X : ℤ)) (c 3)
    have ha : |4 * c 4 * (X : ℤ)| = 4 * |c 4| * (X : ℤ) := by
      rw [norm3 (4 * c 4), abs_mul]; norm_num
    have h3 : |4 * c 4 * (X : ℤ) + c 3| ≤ 4 * |c 4| * (X : ℤ) + |c 3| := by
      calc _ ≤ |4 * c 4 * (X : ℤ)| + |c 3| := h1
        _ = _ := by rw [ha]
    nlinarith [h3, hc3, hc4, hS'pos, hX1, hXpos]
  have hd1b : |d 1| ≤ 4 * ((H : ℤ) + 1) := by
    have := hd 1 (by norm_num)
    simpa using this
  have hd2b : |d 2| ≤ 4 * ((H : ℤ) + 1) ^ 2 := hd 2 (by norm_num)
  have hd3b : |d 3| ≤ 4 * ((H : ℤ) + 1) ^ 3 := hd 3 (by norm_num)
  have hd4b : |d 4| ≤ 4 * ((H : ℤ) + 1) ^ 4 := hd 4 (by norm_num)
  have hrest1 : |(6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2| ≤
      28 * S' * ((X : ℤ) ^ 2 * ((H : ℤ) + 1) ^ 2) := by
    rw [abs_mul]
    have h := mul_le_mul hB2le hd2b (abs_nonneg _) (by positivity)
    have he : 7 * S' * (X : ℤ) ^ 2 * (4 * ((H : ℤ) + 1) ^ 2) =
        28 * S' * ((X : ℤ) ^ 2 * ((H : ℤ) + 1) ^ 2) := by ring
    linarith [h]
  have hrest2 : |(4 * c 4 * (X : ℤ) + c 3) * d 3| ≤
      20 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) := by
    rw [abs_mul]
    have h := mul_le_mul hB3le hd3b (abs_nonneg _) (by positivity)
    have he : 5 * S' * (X : ℤ) * (4 * ((H : ℤ) + 1) ^ 3) =
        20 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) := by ring
    linarith [h]
  have hrest3 : |c 4 * d 4| ≤ 4 * S' * ((H : ℤ) + 1) ^ 4 := by
    rw [abs_mul]
    have h := mul_le_mul hc4 hd4b (abs_nonneg _) (by positivity)
    have he : S' * (4 * ((H : ℤ) + 1) ^ 4) = 4 * S' * ((H : ℤ) + 1) ^ 4 := by ring
    linarith [h]
  have hrest : |(6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
      (4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| ≤
      28 * S' * ((X : ℤ) ^ 2 * ((H : ℤ) + 1) ^ 2) +
        20 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) +
          4 * S' * ((H : ℤ) + 1) ^ 4 := by
    have htri : |(6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
        (4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| ≤
        |(6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2| +
        |(4 * c 4 * (X : ℤ) + c 3) * d 3| + |c 4 * d 4| := by
      calc |(6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
            (4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4|
          ≤ |(6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
              (4 * c 4 * (X : ℤ) + c 3) * d 3| + |c 4 * d 4| := abs_add_le _ _
        _ ≤ (|(6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2| +
              |(4 * c 4 * (X : ℤ) + c 3) * d 3|) + |c 4 * d 4| := by
            have h2 := abs_add_le ((6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2)
              ((4 * c 4 * (X : ℤ) + c 3) * d 3)
            linarith
        _ = _ := by ring
    linarith [htri, hrest1, hrest2, hrest3]
  have hdom : 28 * S' * ((X : ℤ) ^ 2 * ((H : ℤ) + 1) ^ 2) +
      20 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) +
        4 * S' * ((H : ℤ) + 1) ^ 4 < (X : ℤ) ^ 3 := by
    have hK : ((H : ℤ) + 1) ^ 2 ≤ (X : ℤ) := hKsq
    have hKle : (H : ℤ) + 1 ≤ (X : ℤ) := hKleX
    have hKpos : (0 : ℤ) < (H : ℤ) + 1 := by linarith
    have hKnonneg : (0 : ℤ) ≤ (H : ℤ) + 1 := by linarith
    have hSK2 : 100 * (S' * ((H : ℤ) + 1) ^ 2) ≤ (X : ℤ) := by
      nlinarith [hscale, hS'pos]
    have t1 : 100 * (28 * S' * ((X : ℤ) ^ 2 * ((H : ℤ) + 1) ^ 2)) ≤ 28 * (X : ℤ) ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hSK2 (sq_nonneg (X : ℤ))
      nlinarith [h, hXpos]
    have t2 : 100 * (20 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3)) ≤ 20 * (X : ℤ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hSK2 hXpos
      have h2 := mul_le_mul_of_nonneg_right h1 hKnonneg
      nlinarith [h2, hKle, hXpos, hKnonneg]
    have t3 : 100 * (4 * S' * ((H : ℤ) + 1) ^ 4) ≤ 4 * (X : ℤ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hSK2 (sq_nonneg ((H : ℤ) + 1))
      nlinarith [h1, hKsq, hKnonneg]
    have hdom100 : 100 * (28 * S' * ((X : ℤ) ^ 2 * ((H : ℤ) + 1) ^ 2) +
        20 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) +
          4 * S' * ((H : ℤ) + 1) ^ 4) ≤ 52 * (X : ℤ) ^ 3 := by linarith [t1, t2, t3]
    nlinarith [hdom100, hX1, hXpos]
  have hR_lt : |(6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
      (4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| <
      |4 * c 4 * (X : ℤ) ^ 3 + 3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1| := by
    have hB1' := hB1
    linarith [hrest, hdom, hB1']
  have hd1zero : d 1 = 0 := by
    have hEq' : (4 * c 4 * (X : ℤ) ^ 3 + 3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1) * d 1 +
        ((6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
          (4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4) = 0 := by
      linear_combination hEq
    exact eq_zero_of_mul_add_eq_zero hEq' hR_lt
  have hm : moment u 1 = moment v 1 := by
    dsimp [d] at hd1zero
    linarith
  simpa [u, v] using hm

end Quartic8





namespace Quartic8


set_option maxHeartbeats 4000000 in
def thresholdCube (P : Polynomial ℤ) : ℕ := 100 * S P

end Quartic8

namespace Quartic8H3

open QuarticWindowResearch
open Quartic8




set_option maxHeartbeats 4000000 in
theorem second_moment_eq_of_cube (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (X H : ℕ) (hX : thresholdCube P * (H + 1) ^ 3 ≤ X)
    (a b : Fin 4 → ℕ)
    (hab : ∀ i, a i ∈ Finset.Icc X (X + H) ∧ b i ∈ Finset.Icc X (X + H))
    (heval : (∑ i, P.eval (a i : ℤ)) = ∑ i, P.eval (b i : ℤ)) :
    moment (fun i => (a i : ℤ) - X) 2 = moment (fun i => (b i : ℤ) - X) 2 := by
  classical
  let c := P.coeff
  have hfour : c 4 ≠ 0 := by
    change P.coeff 4 ≠ 0
    rw [← hP, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hP)
  let u (i : Fin 4) : ℤ := (a i : ℤ) - X
  let v (i : Fin 4) : ℤ := (b i : ℤ) - X
  have uv (i : Fin 4) : (0 ≤ u i ∧ u i ≤ (H : ℤ)) ∧ (0 ≤ v i ∧ v i ≤ (H : ℤ)) := by
    have hi := hab i
    simp only [Finset.mem_Icc] at hi
    dsimp [u, v]
    omega
  let d (j : ℕ) : ℤ := moment u j - moment v j
  have hd (j : ℕ) (hj : j ≤ 4) : |d j| ≤ 4 * ((H : ℤ) + 1) ^ j := by
    dsimp [d]
    exact abs_moment_diff_le u v H (fun i => (uv i).1) (fun i => (uv i).2) j
  have eval (y : ℤ) : P.eval y = c 0 + c 1 * y + c 2 * y ^ 2 + c 3 * y ^ 3 + c 4 * y ^ 4 := by
    rw [Polynomial.eval_eq_sum_range, hP]
    simp [Finset.sum_range_succ, c]
  have equation : (X : ℤ) * ((X : ℤ) * ((X : ℤ) * (4 * c 4 * d 1) +
        (6 * c 4 * d 2 + 3 * c 3 * d 1)) +
      (4 * c 4 * d 3 + 3 * c 3 * d 2 + 2 * c 2 * d 1)) +
      (c 4 * d 4 + c 3 * d 3 + c 2 * d 2 + c 1 * d 1) = 0 := by
    simp only [Fin.sum_univ_four, eval] at heval
    dsimp [d, moment, u, v]
    simp only [Fin.sum_univ_four]
    linear_combination heval
  have hEq : (4 * c 4 * (X : ℤ) ^ 3 + 3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1) * d 1 +
      (6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
      (4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4 = 0 := by
    linear_combination equation
  have hSq : thresholdSq P * (H + 1) ^ 2 ≤ X := by
    have h1 : (H + 1) ^ 2 ≤ (H + 1) ^ 3 := by
      calc (H + 1) ^ 2 = (H + 1) ^ 2 * 1 := by ring
        _ ≤ (H + 1) ^ 2 * (H + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (H + 1) ^ 3 := by ring
    calc thresholdSq P * (H + 1) ^ 2 ≤ thresholdSq P * (H + 1) ^ 3 :=
          Nat.mul_le_mul_left _ h1
      _ = thresholdCube P * (H + 1) ^ 3 := rfl
      _ ≤ X := hX
  have hm1 : moment u 1 = moment v 1 := by
    have := first_moment_eq_of_sq P hP X H hSq a b hab heval
    simpa [u, v] using this
  have hd1 : d 1 = 0 := by
    dsimp [d]
    linarith
  have hEq2 : (6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
      ((4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4) = 0 := by
    rw [hd1, mul_zero, zero_add] at hEq
    linear_combination hEq
  let S' : ℤ := (S P : ℤ)
  have hscale : (100 * S') * ((H : ℤ) + 1) ^ 3 ≤ (X : ℤ) := by
    have h := hX
    simp only [thresholdCube] at h
    have h' : ((100 * S P : ℕ) : ℤ) * (((H : ℕ) + 1 : ℕ) : ℤ) ^ 3 ≤ (X : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    simpa [S'] using h'
  have hS'nonneg : (0 : ℤ) ≤ S' := by
    have h1 : 0 < S P := by simp only [S]; omega
    have h2 : (0 : ℤ) < (S P : ℤ) := by exact_mod_cast h1
    simpa [S'] using h2
  have hSK3 : 100 * (S' * ((H : ℤ) + 1) ^ 3) ≤ (X : ℤ) := by
    have h := hscale
    nlinarith [h, hS'nonneg]
  have hKpos : (0 : ℤ) < (H : ℤ) + 1 := by
    have : (0 : ℤ) ≤ H := by exact_mod_cast Nat.zero_le H
    linarith
  have hKnonneg : (0 : ℤ) ≤ (H : ℤ) + 1 := le_of_lt hKpos
  have hS'pos : 0 < S' := by
    have h1 : 0 < S P := by simp only [S]; omega
    have h2 : (0 : ℤ) < (S P : ℤ) := by exact_mod_cast h1
    simpa [S'] using h2
  have hX100 : 100 * S' ≤ (X : ℤ) := by
    have hK3 : (1 : ℤ) ≤ ((H : ℤ) + 1) ^ 3 := by
      calc (1 : ℤ) = 1 ^ 3 := by ring
        _ ≤ ((H : ℤ) + 1) ^ 3 := by
            apply pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hnonneg : 0 ≤ 100 * S' := by linarith
    calc 100 * S' = 100 * S' * 1 := by ring
      _ ≤ 100 * S' * ((H : ℤ) + 1) ^ 3 := mul_le_mul_of_nonneg_left hK3 hnonneg
      _ = (100 * S') * ((H : ℤ) + 1) ^ 3 := by ring
      _ ≤ (X : ℤ) := hscale
  have hX1 : (1 : ℤ) ≤ (X : ℤ) := by
    have h0 : 0 < (X : ℤ) := by nlinarith [hX100, hS'pos]
    omega
  have hXpos : (0 : ℤ) ≤ (X : ℤ) := by linarith
  have hX2pos : (0 : ℤ) ≤ (X : ℤ) ^ 2 := sq_nonneg _
  have hKleX : (H : ℤ) + 1 ≤ (X : ℤ) := by
    have hK3le : ((H : ℤ) + 1) ^ 3 ≤ (X : ℤ) := by
      have : (1 : ℤ) ≤ 100 * S' := by linarith
      calc ((H : ℤ) + 1) ^ 3 = 1 * ((H : ℤ) + 1) ^ 3 := by ring
        _ ≤ (100 * S') * ((H : ℤ) + 1) ^ 3 := mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ (X : ℤ) := hscale
    have hK1 : (1 : ℤ) ≤ (H : ℤ) + 1 := hKpos
    nlinarith [hK3le, hK1, sq_nonneg ((H : ℤ) + 1)]
  have hcle : ∀ j : ℕ, j ∈ Finset.Icc 1 4 → |c j| ≤ S' := by
    intro j hj
    have := abs_coeff_le_S P j hj
    simpa [c, S'] using this
  have hc2 := hcle 2 (by simp)
  have hc3 := hcle 3 (by simp)
  have hc4 := hcle 4 (by simp)
  have hc4pos : 1 ≤ |c 4| := by
    have := abs_pos.mpr hfour
    omega
  have norm2 : ∀ k : ℤ, |k * (X : ℤ) ^ 2| = |k| * (X : ℤ) ^ 2 := by
    intro k
    rw [abs_mul, abs_pow, abs_of_nonneg hXpos]
  have norm3 : ∀ k : ℤ, |k * (X : ℤ)| = |k| * (X : ℤ) := by
    intro k
    rw [abs_mul, abs_of_nonneg hXpos]
  have hB2 : (X : ℤ) ^ 2 ≤ |6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2| := by
    have ha : |6 * c 4 * (X : ℤ) ^ 2| = 6 * |c 4| * (X : ℤ) ^ 2 := by
      rw [norm2 (6 * c 4), abs_mul]
      norm_num
    have htri : |6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2| ≥
        |6 * c 4 * (X : ℤ) ^ 2| - |3 * c 3 * (X : ℤ) + c 2| := by
      have h := abs_lower_add (6 * c 4 * (X : ℤ) ^ 2) (3 * c 3 * (X : ℤ) + c 2)
      have e : 6 * c 4 * (X : ℤ) ^ 2 + (3 * c 3 * (X : ℤ) + c 2) =
          6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2 := by ring
      rw [e] at h
      linarith
    have hrest : |3 * c 3 * (X : ℤ) + c 2| ≤ 3 * |c 3| * (X : ℤ) + |c 2| := by
      have h1 := abs_add_le (3 * c 3 * (X : ℤ)) (c 2)
      have ha' : |3 * c 3 * (X : ℤ)| = 3 * |c 3| * (X : ℤ) := by
        rw [norm3 (3 * c 3), abs_mul]
        norm_num
      calc |3 * c 3 * (X : ℤ) + c 2| ≤ |3 * c 3 * (X : ℤ)| + |c 2| := h1
        _ = _ := by rw [ha']
    have hnum : 6 * |c 4| * (X : ℤ) ^ 2 - (3 * |c 3| * (X : ℤ) + |c 2|) ≥ (X : ℤ) ^ 2 := by
      have h3S : 300 * (S' * (X : ℤ)) ≤ 3 * (X : ℤ) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hX100 (show (0:ℤ) ≤ X by linarith)
        nlinarith [h]
      have hSX2 : 100 * S' ≤ (X : ℤ) * (X : ℤ) := by nlinarith [hX100, hX1]
      nlinarith [hc2, hc3, hc4, hc4pos, h3S, hSX2, hX1, hX2pos]
    linarith [htri, hrest]
  have hB3le : |4 * c 4 * (X : ℤ) + c 3| ≤ 5 * S' * (X : ℤ) := by
    have h1 := abs_add_le (4 * c 4 * (X : ℤ)) (c 3)
    have ha : |4 * c 4 * (X : ℤ)| = 4 * |c 4| * (X : ℤ) := by
      rw [norm3 (4 * c 4), abs_mul]
      norm_num
    have h3 : |4 * c 4 * (X : ℤ) + c 3| ≤ 4 * |c 4| * (X : ℤ) + |c 3| := by
      calc _ ≤ |4 * c 4 * (X : ℤ)| + |c 3| := h1
        _ = _ := by rw [ha]
    nlinarith [h3, hc3, hc4, hS'pos, hX1, hXpos]
  have hd3b : |d 3| ≤ 4 * ((H : ℤ) + 1) ^ 3 := hd 3 (by norm_num)
  have hd4b : |d 4| ≤ 4 * ((H : ℤ) + 1) ^ 4 := hd 4 (by norm_num)
  have hrest : |(4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| ≤
      20 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) + 4 * S' * ((H : ℤ) + 1) ^ 4 := by
    have h1 : |(4 * c 4 * (X : ℤ) + c 3) * d 3| ≤
        5 * S' * (X : ℤ) * (4 * ((H : ℤ) + 1) ^ 3) := by
      rw [abs_mul]
      exact mul_le_mul hB3le hd3b (abs_nonneg _) (by positivity)
    have h2 : |c 4 * d 4| ≤ S' * (4 * ((H : ℤ) + 1) ^ 4) := by
      rw [abs_mul]
      exact mul_le_mul hc4 hd4b (abs_nonneg _) (by positivity)
    have htri : |(4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| ≤
        |(4 * c 4 * (X : ℤ) + c 3) * d 3| + |c 4 * d 4| := abs_add_le _ _
    nlinarith [htri, h1, h2]
  have hdom : 20 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) + 4 * S' * ((H : ℤ) + 1) ^ 4 <
      (X : ℤ) ^ 2 := by
    have t1 : 100 * (20 * (S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3))) ≤ 20 * (X : ℤ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hSK3 hXpos
      nlinarith [h]
    have t2 : 100 * (4 * (S' * ((H : ℤ) + 1) ^ 4)) ≤ 4 * (X : ℤ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hSK3 hKnonneg
      nlinarith [h, hKleX, hXpos]
    nlinarith [t1, t2, hX1]
  have hR_lt : |(4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| <
      |6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2| := by
    linarith [hrest, hdom, hB2]
  have hd2 : d 2 = 0 :=
    eq_zero_of_mul_add_eq_zero hEq2 hR_lt
  have hm : moment u 2 = moment v 2 := by
    dsimp [d] at hd2
    linarith
  simpa [u, v] using hm

end Quartic8H3



namespace Quartic8H3

open QuarticWindowResearch
open Quartic8


set_option maxHeartbeats 4000000 in
theorem H3_window_bound (P : Polynomial ℤ) (hP : P.natDegree = 4) (h4 : P.coeff 4 ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      ∀ (X H : ℕ), A ⊆ Finset.Icc X (X + H) → thresholdCube P * (H + 1) ^ 3 ≤ X →
        QuarticWindowResearch.eighthMoment P A ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  obtain ⟨C1, hC1pos, hC1⟩ := Quartic8RestrictedThree.restrictedCount_bound P hP h4 ε hε
  refine ⟨C1, hC1pos, ?_⟩
  intro M A hM hA X H hAwin hX
  have hSq : thresholdSq P * (H + 1) ^ 2 ≤ X := by
    have h1 : (H + 1) ^ 2 ≤ (H + 1) ^ 3 := by
      calc (H + 1) ^ 2 = (H + 1) ^ 2 * 1 := by ring
        _ ≤ (H + 1) ^ 2 * (H + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (H + 1) ^ 3 := by ring
    calc thresholdSq P * (H + 1) ^ 2 ≤ thresholdSq P * (H + 1) ^ 3 :=
          Nat.mul_le_mul_left _ h1
      _ = thresholdCube P * (H + 1) ^ 3 := rfl
      _ ≤ X := hX
  have hco : QuarticWindowResearch.collisionCount P A ≤ Quartic8Restricted.restrictedCount P A := by
    classical
    change (((QuarticWindowResearch.tuples A).product (QuarticWindowResearch.tuples A)).filter
        (fun z => QuarticWindowResearch.value P z.1 = QuarticWindowResearch.value P z.2)).card ≤
      (((QuarticWindowResearch.tuples A).product (QuarticWindowResearch.tuples A)).filter
        (fun z => QuarticWindowResearch.value P z.1 = QuarticWindowResearch.value P z.2 ∧
          moment (fun i => (z.1 i : ℤ)) 1 = moment (fun i => (z.2 i : ℤ)) 1 ∧
          moment (fun i => (z.1 i : ℤ)) 2 = moment (fun i => (z.2 i : ℤ)) 2)).card
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzprod, hzval⟩ := hz
    obtain ⟨hz1mem, hz2mem⟩ := Finset.mem_product.mp hzprod
    have hz1 : ∀ i, z.1 i ∈ Finset.Icc X (X + H) :=
      fun i => hAwin (Fintype.mem_piFinset.mp hz1mem i)
    have hz2 : ∀ i, z.2 i ∈ Finset.Icc X (X + H) :=
      fun i => hAwin (Fintype.mem_piFinset.mp hz2mem i)
    have hoff1 : moment (fun i => (z.1 i : ℤ) - X) 1 = moment (fun i => (z.2 i : ℤ) - X) 1 :=
      first_moment_eq_of_sq P hP X H hSq z.1 z.2 (fun i => ⟨hz1 i, hz2 i⟩) hzval
    have hoff2 : moment (fun i => (z.1 i : ℤ) - X) 2 = moment (fun i => (z.2 i : ℤ) - X) 2 :=
      second_moment_eq_of_cube P hP X H hX z.1 z.2 (fun i => ⟨hz1 i, hz2 i⟩) hzval
    have e1 : moment (fun i => (z.1 i : ℤ) - X) 1 =
        moment (fun i => (z.1 i : ℤ)) 1 - 4 * (X : ℤ) := by
      unfold moment
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      ring
    have e1' : moment (fun i => (z.2 i : ℤ) - X) 1 =
        moment (fun i => (z.2 i : ℤ)) 1 - 4 * (X : ℤ) := by
      unfold moment
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      ring
    have hm1 : moment (fun i => (z.1 i : ℤ)) 1 = moment (fun i => (z.2 i : ℤ)) 1 := by
      rw [e1, e1'] at hoff1
      linarith
    have e2 : moment (fun i => (z.1 i : ℤ) - X) 2 =
        moment (fun i => (z.1 i : ℤ)) 2 - 2 * (X : ℤ) * moment (fun i => (z.1 i : ℤ)) 1 +
          4 * (X : ℤ) ^ 2 := by
      unfold moment
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      ring
    have e2' : moment (fun i => (z.2 i : ℤ) - X) 2 =
        moment (fun i => (z.2 i : ℤ)) 2 - 2 * (X : ℤ) * moment (fun i => (z.2 i : ℤ)) 1 +
          4 * (X : ℤ) ^ 2 := by
      unfold moment
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      ring
    have hm2 : moment (fun i => (z.1 i : ℤ)) 2 = moment (fun i => (z.2 i : ℤ)) 2 := by
      rw [e2, e2', hm1] at hoff2
      linarith
    exact Finset.mem_filter.mpr ⟨hzprod, hzval, hm1, hm2⟩
  calc QuarticWindowResearch.eighthMoment P A
      = (QuarticWindowResearch.collisionCount P A : ℝ) :=
        QuarticWindowResearch.eighthMoment_eq_collisionCount P A
    _ ≤ (Quartic8Restricted.restrictedCount P A : ℝ) := by exact_mod_cast hco
    _ ≤ C1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := hC1 M A hM hA

end Quartic8H3





namespace Quartic8H2

open QuarticWindowResearch Quartic8 Quartic8Restricted Quartic8RestrictedTwo Quartic8RestrictedThree




set_option maxHeartbeats 4000000 in
def targetFiber (P : Polynomial ℤ) (A : Finset ℕ) (r1 r2 q : ℤ) : Finset (Fin 4 → ℕ) :=
  (tuples A).filter (fun y =>
    moment (fun i => (y i : ℤ)) 1 = r1 ∧ moment (fun i => (y i : ℤ)) 2 = r2 ∧
      value P y = q)


set_option maxHeartbeats 4000000 in
theorem targetFiber_card_bound (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (h4 : P.coeff 4 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      ∀ r1 r2 q : ℤ, ((targetFiber P A r1 r2 q).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨C, hCpos, hC⟩ := fiber_uniform_bound P hP h4 ε hε
  refine ⟨C, hCpos, ?_⟩
  intro M A hM hA r1 r2 q
  by_cases hempty : targetFiber P A r1 r2 q = ∅
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    rw [targetFiber, Finset.mem_filter] at hz
    obtain ⟨hztup, hzr1, hzr2, hzq⟩ := hz
    have hsub : targetFiber P A r1 r2 q ⊆ fiber P A z := by
      intro y hy
      rw [targetFiber, Finset.mem_filter] at hy
      obtain ⟨hytup, hyr1, hyr2, hyq⟩ := hy
      rw [fiber, Finset.mem_filter]
      exact ⟨hytup, hyq.trans hzq.symm, hyr1.trans hzr1.symm, hyr2.trans hzr2.symm⟩
    calc ((targetFiber P A r1 r2 q).card : ℝ) ≤ ((fiber P A z).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ C * (M : ℝ) ^ ε := hC M A hM hA z hztup




set_option maxHeartbeats 4000000 in
theorem even_sq_sub_self (z : ℤ) : Even (z ^ 2 - z) := by
  rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (2 * k - 1), by rw [hk]; ring⟩
  · exact ⟨k * (2 * k + 1), by rw [hk]; ring⟩


set_option maxHeartbeats 4000000 in
theorem even_moment_two_sub (x y : Fin 4 → ℤ) (h1 : moment x 1 = moment y 1) :
    Even (moment x 2 - moment y 2) := by
  have hx : moment x 2 - moment x 1 = ∑ i, (x i ^ 2 - x i) := by
    unfold moment
    simp only [pow_one]
    rw [Finset.sum_sub_distrib]
  have hy : moment y 2 - moment y 1 = ∑ i, (y i ^ 2 - y i) := by
    unfold moment
    simp only [pow_one]
    rw [Finset.sum_sub_distrib]
  have hxe : Even (moment x 2 - moment x 1) := by
    rw [hx]
    exact Finset.even_sum _ (fun i _ => even_sq_sub_self (x i))
  have hye : Even (moment y 2 - moment y 1) := by
    rw [hy]
    exact Finset.even_sum _ (fun i _ => even_sq_sub_self (y i))
  have h0 : moment x 1 - moment y 1 = 0 := by rw [h1]; ring
  have heq : moment x 2 - moment y 2 =
      (moment x 2 - moment x 1) - (moment y 2 - moment y 1) + (moment x 1 - moment y 1) := by ring
  rw [heq, h0, add_zero]
  exact hxe.sub hye


set_option maxHeartbeats 4000000 in
theorem moment_one_sub_cast (z : Fin 4 → ℤ) (X : ℕ) :
    moment (fun i => z i - (X : ℤ)) 1 = moment z 1 - 4 * (X : ℤ) := by
  unfold moment
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [pow_one]
  ring


set_option maxHeartbeats 4000000 in
theorem moment_two_sub_cast (z : Fin 4 → ℤ) (X : ℕ) :
    moment (fun i => z i - (X : ℤ)) 2 =
      moment z 2 - 2 * (X : ℤ) * moment z 1 + 4 * (X : ℤ) ^ 2 := by
  unfold moment
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  ring


set_option maxHeartbeats 4000000 in
theorem raw_moment_two_diff_eq_offset (a b : Fin 4 → ℕ) (X : ℕ)
    (h1 : moment (fun i => ((a i : ℤ) - X)) 1 = moment (fun i => ((b i : ℤ) - X)) 1) :
    moment (fun i => ((a i : ℤ) - X)) 2 - moment (fun i => ((b i : ℤ) - X)) 2 =
      moment (fun i => (a i : ℤ)) 2 - moment (fun i => (b i : ℤ)) 2 := by
  have ha1 := moment_one_sub_cast (fun i => (a i : ℤ)) X
  have hb1 := moment_one_sub_cast (fun i => (b i : ℤ)) X
  have ha2 := moment_two_sub_cast (fun i => (a i : ℤ)) X
  have hb2 := moment_two_sub_cast (fun i => (b i : ℤ)) X
  have hm1 : moment (fun i => (a i : ℤ)) 1 = moment (fun i => (b i : ℤ)) 1 := by
    rw [ha1, hb1] at h1
    linarith
  rw [ha2, hb2, hm1]
  ring


set_option maxHeartbeats 4000000 in
theorem window_moment_quantitative (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (X H : ℕ) (hX : thresholdSq P * (H + 1) ^ 2 ≤ X)
    (a b : Fin 4 → ℕ)
    (hab : ∀ i, a i ∈ Finset.Icc X (X + H) ∧ b i ∈ Finset.Icc X (X + H))
    (heval : (∑ i, P.eval (a i : ℤ)) = ∑ i, P.eval (b i : ℤ)) :
    moment (fun i => (a i : ℤ) - X) 1 = moment (fun i => (b i : ℤ) - X) 1 ∧
      (X : ℤ) * |moment (fun i => (a i : ℤ) - X) 2 - moment (fun i => (b i : ℤ) - X) 2| ≤
        24 * (S P : ℤ) * ((H : ℤ) + 1) ^ 3 := by
  constructor
  · exact first_moment_eq_of_sq P hP X H hX a b hab heval
  · classical
    let c := P.coeff
    have hfour : c 4 ≠ 0 := by
      change P.coeff 4 ≠ 0
      rw [← hP, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hP)
    let u (i : Fin 4) : ℤ := (a i : ℤ) - X
    let v (i : Fin 4) : ℤ := (b i : ℤ) - X
    have uv (i : Fin 4) : (0 ≤ u i ∧ u i ≤ (H : ℤ)) ∧ (0 ≤ v i ∧ v i ≤ (H : ℤ)) := by
      have hi := hab i
      simp only [Finset.mem_Icc] at hi
      dsimp [u, v]
      omega
    let d (j : ℕ) : ℤ := moment u j - moment v j
    have hd (j : ℕ) (hj : j ≤ 4) : |d j| ≤ 4 * ((H : ℤ) + 1) ^ j := by
      dsimp [d]
      exact abs_moment_diff_le u v H (fun i => (uv i).1) (fun i => (uv i).2) j
    have eval (y : ℤ) : P.eval y = c 0 + c 1 * y + c 2 * y ^ 2 + c 3 * y ^ 3 + c 4 * y ^ 4 := by
      rw [Polynomial.eval_eq_sum_range, hP]
      simp [Finset.sum_range_succ, c]
    have equation : (X : ℤ) * ((X : ℤ) * ((X : ℤ) * (4 * c 4 * d 1) +
          (6 * c 4 * d 2 + 3 * c 3 * d 1)) +
        (4 * c 4 * d 3 + 3 * c 3 * d 2 + 2 * c 2 * d 1)) +
        (c 4 * d 4 + c 3 * d 3 + c 2 * d 2 + c 1 * d 1) = 0 := by
      simp only [Fin.sum_univ_four, eval] at heval
      dsimp [d, moment, u, v]
      simp only [Fin.sum_univ_four]
      linear_combination heval
    have hEq : (4 * c 4 * (X : ℤ) ^ 3 + 3 * c 3 * (X : ℤ) ^ 2 + 2 * c 2 * (X : ℤ) + c 1) * d 1 +
        (6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
        (4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4 = 0 := by
      linear_combination equation
    let S' : ℤ := (S P : ℤ)
    have hS'pos : 0 < S' := by
      have h1 : 1 ≤ S P := by simp only [S]; omega
      have h2 : (0 : ℤ) < (S P : ℤ) := by exact_mod_cast h1
      simpa [S'] using h2
    have hS'ge1 : 1 ≤ S' := by omega
    have hscale : (100 * S') * ((H : ℤ) + 1) ^ 2 ≤ (X : ℤ) := by
      have h := hX
      simp only [thresholdSq] at h
      have h' : ((100 * S P : ℕ) : ℤ) * ((H + 1 : ℕ) : ℤ) ^ 2 ≤ (X : ℤ) := by exact_mod_cast h
      push_cast at h'
      simpa [S'] using h'
    have hX100 : 100 * S' ≤ (X : ℤ) := by
      have hK1 : (1 : ℤ) ≤ ((H : ℤ) + 1) ^ 2 := by
        have h0 : (0 : ℤ) ≤ H := by exact_mod_cast Nat.zero_le H
        nlinarith [sq_nonneg ((H : ℤ) + 1)]
      have hnonneg : 0 ≤ 100 * S' := by linarith
      calc 100 * S' = 100 * S' * 1 := by ring
        _ ≤ 100 * S' * ((H : ℤ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hK1 hnonneg
        _ = (100 * S') * ((H : ℤ) + 1) ^ 2 := by ring
        _ ≤ (X : ℤ) := hscale
    have hX1 : (1 : ℤ) ≤ (X : ℤ) := by
      have h0 : 0 < (X : ℤ) := by nlinarith [hX100, hS'ge1]
      omega
    have hXpos : (0 : ℤ) ≤ (X : ℤ) := by linarith
    have hK1 : (1 : ℤ) ≤ (H : ℤ) + 1 := by
      have h0 : (0 : ℤ) ≤ H := by exact_mod_cast Nat.zero_le H
      linarith
    have hKsq : ((H : ℤ) + 1) ^ 2 ≤ (X : ℤ) := by
      have h100 : (1 : ℤ) ≤ 100 * S' := by nlinarith [hS'ge1]
      have h := mul_le_mul_of_nonneg_right h100 (sq_nonneg ((H : ℤ) + 1))
      have h' : (100 * S') * ((H : ℤ) + 1) ^ 2 ≤ (X : ℤ) := hscale
      rw [one_mul] at h
      linarith
    have hKleX : (H : ℤ) + 1 ≤ (X : ℤ) := by nlinarith [hKsq, hK1]
    have hKnonneg : (0 : ℤ) ≤ (H : ℤ) + 1 := by linarith
    have hX2pos : (0 : ℤ) ≤ (X : ℤ) ^ 2 := sq_nonneg _
    have hSX2 : 100 * (S' * (X : ℤ) ^ 2) ≤ (X : ℤ) ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hX100 (sq_nonneg (X : ℤ))
      calc 100 * (S' * (X : ℤ) ^ 2) = (100 * S') * (X : ℤ) ^ 2 := by ring
        _ ≤ (X : ℤ) * (X : ℤ) ^ 2 := h
        _ = (X : ℤ) ^ 3 := by ring
    have h300 : 300 * (S' * (X : ℤ) ^ 2) ≤ 3 * (X : ℤ) ^ 3 := by
      have h := mul_le_mul_of_nonneg_left hSX2 (show (0 : ℤ) ≤ 3 by norm_num)
      calc 300 * (S' * (X : ℤ) ^ 2) = 3 * (100 * (S' * (X : ℤ) ^ 2)) := by ring
        _ ≤ 3 * (X : ℤ) ^ 3 := h
    have hSX : 100 * (S' * (X : ℤ)) ≤ (X : ℤ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hX100 hXpos
      calc 100 * (S' * (X : ℤ)) = (100 * S') * (X : ℤ) := by ring
        _ ≤ (X : ℤ) * (X : ℤ) := h
        _ = (X : ℤ) ^ 2 := by ring
    have h200 : 200 * (S' * (X : ℤ)) ≤ 2 * (X : ℤ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hSX (show (0 : ℤ) ≤ 2 by norm_num)
      calc 200 * (S' * (X : ℤ)) = 2 * (100 * (S' * (X : ℤ))) := by ring
        _ ≤ 2 * (X : ℤ) ^ 2 := h
    have hm1 : moment u 1 = moment v 1 := by
      have := first_moment_eq_of_sq P hP X H hX a b hab heval
      simpa [u, v] using this
    have hd1 : d 1 = 0 := by
      dsimp [d]
      linarith
    have hEq2 : (6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 +
        ((4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4) = 0 := by
      rw [hd1, mul_zero, zero_add] at hEq
      linear_combination hEq
    have hcle : ∀ j : ℕ, j ∈ Finset.Icc 1 4 → |c j| ≤ S' := by
      intro j hj
      have := abs_coeff_le_S P j hj
      simpa [c, S'] using this
    have hc2 := hcle 2 (by simp)
    have hc3 := hcle 3 (by simp)
    have hc4 := hcle 4 (by simp)
    have hc4pos : 1 ≤ |c 4| := by
      have := abs_pos.mpr hfour
      omega
    have norm2 : ∀ k : ℤ, |k * (X : ℤ) ^ 2| = |k| * (X : ℤ) ^ 2 := by
      intro k
      rw [abs_mul, abs_pow, abs_of_nonneg hXpos]
    have norm3 : ∀ k : ℤ, |k * (X : ℤ)| = |k| * (X : ℤ) := by
      intro k
      rw [abs_mul, abs_of_nonneg hXpos]
    have hB2 : (X : ℤ) ^ 2 ≤ |6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2| := by
      have ha : |6 * c 4 * (X : ℤ) ^ 2| = 6 * |c 4| * (X : ℤ) ^ 2 := by
        rw [norm2 (6 * c 4), abs_mul]
        norm_num
      have htri : |6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2| ≥
          |6 * c 4 * (X : ℤ) ^ 2| - |3 * c 3 * (X : ℤ) + c 2| := by
        have h := abs_lower_add (6 * c 4 * (X : ℤ) ^ 2) (3 * c 3 * (X : ℤ) + c 2)
        have e : 6 * c 4 * (X : ℤ) ^ 2 + (3 * c 3 * (X : ℤ) + c 2) =
            6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2 := by ring
        rw [e] at h
        linarith
      have hrest : |3 * c 3 * (X : ℤ) + c 2| ≤ 3 * |c 3| * (X : ℤ) + |c 2| := by
        have h1 := abs_add_le (3 * c 3 * (X : ℤ)) (c 2)
        have ha' : |3 * c 3 * (X : ℤ)| = 3 * |c 3| * (X : ℤ) := by
          rw [norm3 (3 * c 3), abs_mul]
          norm_num
        calc |3 * c 3 * (X : ℤ) + c 2| ≤ |3 * c 3 * (X : ℤ)| + |c 2| := h1
          _ = _ := by rw [ha']
      have hnum : 6 * |c 4| * (X : ℤ) ^ 2 - (3 * |c 3| * (X : ℤ) + |c 2|) ≥ (X : ℤ) ^ 2 := by
        have h3S : 300 * (S' * (X : ℤ)) ≤ 3 * (X : ℤ) ^ 2 := by
          have h := mul_le_mul_of_nonneg_right hX100 (show (0:ℤ) ≤ X by linarith)
          nlinarith [h]
        have hSX2' : 100 * S' ≤ (X : ℤ) * (X : ℤ) := by nlinarith [hX100, hX1]
        nlinarith [hc2, hc3, hc4, hc4pos, h3S, hSX2', hX1, hX2pos]
      linarith [htri, hrest]
    have hB3le : |4 * c 4 * (X : ℤ) + c 3| ≤ 5 * S' * (X : ℤ) := by
      have h1 := abs_add_le (4 * c 4 * (X : ℤ)) (c 3)
      have ha : |4 * c 4 * (X : ℤ)| = 4 * |c 4| * (X : ℤ) := by
        rw [norm3 (4 * c 4), abs_mul]
        norm_num
      have h3 : |4 * c 4 * (X : ℤ) + c 3| ≤ 4 * |c 4| * (X : ℤ) + |c 3| := by
        calc _ ≤ |4 * c 4 * (X : ℤ)| + |c 3| := h1
          _ = _ := by rw [ha]
      nlinarith [h3, hc3, hc4, hS'pos, hX1, hXpos]
    have hd3b : |d 3| ≤ 4 * ((H : ℤ) + 1) ^ 3 := hd 3 (by norm_num)
    have hd4b : |d 4| ≤ 4 * ((H : ℤ) + 1) ^ 4 := hd 4 (by norm_num)
    have hrest : |(4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| ≤
        20 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) + 4 * S' * ((H : ℤ) + 1) ^ 4 := by
      have h1 : |(4 * c 4 * (X : ℤ) + c 3) * d 3| ≤
          5 * S' * (X : ℤ) * (4 * ((H : ℤ) + 1) ^ 3) := by
        rw [abs_mul]
        exact mul_le_mul hB3le hd3b (abs_nonneg _) (by positivity)
      have h2 : |c 4 * d 4| ≤ S' * (4 * ((H : ℤ) + 1) ^ 4) := by
        rw [abs_mul]
        exact mul_le_mul hc4 hd4b (abs_nonneg _) (by positivity)
      have htri : |(4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| ≤
          |(4 * c 4 * (X : ℤ) + c 3) * d 3| + |c 4 * d 4| := abs_add_le _ _
      nlinarith [htri, h1, h2]
    have hrest24 : |(4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| ≤
        24 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) := by
      have hK4 : ((H : ℤ) + 1) ^ 4 ≤ ((H : ℤ) + 1) ^ 3 * (X : ℤ) := by
        have h := mul_le_mul_of_nonneg_left hKleX (show (0 : ℤ) ≤ ((H : ℤ) + 1) ^ 3 by positivity)
        nlinarith [h]
      have hS'nonneg : (0 : ℤ) ≤ S' := by linarith
      nlinarith [hrest, hK4, hS'nonneg, hKnonneg]
    have habs : |(6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2| =
        |(4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| := by
      have h : (6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2) * d 2 =
          -((4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4) := by linarith [hEq2]
      rw [h, abs_neg]
    have hmain : (X : ℤ) ^ 2 * |d 2| ≤ 24 * S' * ((X : ℤ) * ((H : ℤ) + 1) ^ 3) := by
      have h1 : (X : ℤ) ^ 2 * |d 2| ≤
          |6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2| * |d 2| :=
        mul_le_mul_of_nonneg_right hB2 (abs_nonneg _)
      have h2 : |6 * c 4 * (X : ℤ) ^ 2 + 3 * c 3 * (X : ℤ) + c 2| * |d 2| =
          |(4 * c 4 * (X : ℤ) + c 3) * d 3 + c 4 * d 4| := by
        rw [← abs_mul]
        exact habs
      linarith [h1, h2, hrest24]
    have hXposZ : (0 : ℤ) < (X : ℤ) := by linarith
    have hfac : (X : ℤ) * ((X : ℤ) * |d 2|) ≤ (X : ℤ) * (24 * S' * ((H : ℤ) + 1) ^ 3) := by
      nlinarith [hmain]
    have hfinal : (X : ℤ) * |d 2| ≤ 24 * S' * ((H : ℤ) + 1) ^ 3 :=
      le_of_mul_le_mul_left hfac hXposZ
    dsimp [d] at hfinal
    simpa [u, v, S'] using hfinal

end Quartic8H2


namespace Quartic8H2

open QuarticWindowResearch Quartic8 Quartic8Restricted Quartic8RestrictedTwo Quartic8RestrictedThree




set_option maxHeartbeats 4000000 in
def windowFiber (P : Polynomial ℤ) (A : Finset ℕ) (E : ℕ) (x : Fin 4 → ℕ) :
    Finset (Fin 4 → ℕ) :=
  (tuples A).filter (fun y =>
    value P y = value P x ∧
    moment (fun i => (y i : ℤ)) 1 = moment (fun i => (x i : ℤ)) 1 ∧
    |moment (fun i => (y i : ℤ)) 2 - moment (fun i => (x i : ℤ)) 2| ≤ (E : ℤ))


set_option maxHeartbeats 4000000 in
theorem windowFiber_card_le (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (h4 : P.coeff 4 ≠ 0) (ε : ℝ) (hε : 0 < ε)
    (C : ℝ) (hCpos : 0 < C)
    (hC : ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      ∀ r1 r2 q : ℤ, ((targetFiber P A r1 r2 q).card : ℝ) ≤ C * (M : ℝ) ^ ε)
    (M : ℕ) (A : Finset ℕ) (hM : 2 ≤ M) (hA : A ⊆ Finset.Icc 1 M)
    (E : ℕ) (x : Fin 4 → ℕ) (hx : x ∈ tuples A) :
    ((windowFiber P A E x).card : ℝ) ≤ ((2 * E + 1 : ℕ) : ℝ) * C * (M : ℝ) ^ ε := by
  classical
  let F : Finset ℤ := Finset.Icc (-(E : ℤ)) (E : ℤ)
  have hFcard : F.card = 2 * E + 1 := by
    have h : (E : ℤ) + 1 - (-(E : ℤ)) = ((2 * E + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [show F = Finset.Icc (-(E : ℤ)) (E : ℤ) from rfl, Int.card_Icc, h, Int.toNat_natCast]
  let cls : ℤ → Finset (Fin 4 → ℕ) := fun e =>
    (windowFiber P A E x).filter (fun y =>
      moment (fun i => (y i : ℤ)) 2 - moment (fun i => (x i : ℤ)) 2 = e)
  have hsub : windowFiber P A E x ⊆ F.biUnion cls := by
    intro y hy
    have hy0 : y ∈ windowFiber P A E x := hy
    rw [windowFiber, Finset.mem_filter] at hy
    obtain ⟨-, -, -, hyabs⟩ := hy
    rw [Finset.mem_biUnion]
    refine ⟨moment (fun i => (y i : ℤ)) 2 - moment (fun i => (x i : ℤ)) 2, ?_, ?_⟩
    · rw [show F = Finset.Icc (-(E : ℤ)) (E : ℤ) from rfl, Finset.mem_Icc]
      rw [abs_le] at hyabs
      exact hyabs
    · exact Finset.mem_filter.mpr ⟨hy0, rfl⟩
  have hcls : ∀ e ∈ F, ((cls e).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
    intro e he
    have hcls_sub : cls e ⊆ targetFiber P A (moment (fun i => (x i : ℤ)) 1)
        (moment (fun i => (x i : ℤ)) 2 + e) (value P x) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hywin, hye⟩ := hy
      rw [windowFiber, Finset.mem_filter] at hywin
      obtain ⟨hytup, hyval, hym1, -⟩ := hywin
      rw [targetFiber, Finset.mem_filter]
      refine ⟨hytup, hym1, ?_, hyval⟩
      linarith [hye]
    calc ((cls e).card : ℝ) ≤
          ((targetFiber P A (moment (fun i => (x i : ℤ)) 1)
            (moment (fun i => (x i : ℤ)) 2 + e) (value P x)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcls_sub
      _ ≤ C * (M : ℝ) ^ ε := hC M A hM hA _ _ _
  have hcardle : ((windowFiber P A E x).card : ℝ) ≤ ∑ e ∈ F, ((cls e).card : ℝ) := by
    calc ((windowFiber P A E x).card : ℝ) ≤ ((F.biUnion cls).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((∑ e ∈ F, (cls e).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ e ∈ F, ((cls e).card : ℝ) := by push_cast; ring
  have hsum : ∑ e ∈ F, ((cls e).card : ℝ) ≤ ∑ _e ∈ F, C * (M : ℝ) ^ ε :=
    Finset.sum_le_sum hcls
  have hconst : ∑ _e ∈ F, C * (M : ℝ) ^ ε = (F.card : ℝ) * (C * (M : ℝ) ^ ε) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2E : ((F.card : ℕ) : ℝ) = ((2 * E + 1 : ℕ) : ℝ) := by rw [hFcard]
  calc ((windowFiber P A E x).card : ℝ)
      ≤ ∑ e ∈ F, ((cls e).card : ℝ) := hcardle
    _ ≤ ∑ _e ∈ F, C * (M : ℝ) ^ ε := hsum
    _ = (F.card : ℝ) * (C * (M : ℝ) ^ ε) := hconst
    _ = ((2 * E + 1 : ℕ) : ℝ) * C * (M : ℝ) ^ ε := by rw [h2E]; ring


set_option maxHeartbeats 4000000 in
theorem H2_window_bound (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (h4 : P.coeff 4 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      ∀ (X H : ℕ), A ⊆ Finset.Icc X (X + H) → thresholdSq P * (H + 1) ^ 2 ≤ X →
        eighthMoment P A ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 *
          (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ)) := by
  obtain ⟨C1, hC1pos, hC1⟩ := targetFiber_card_bound P hP h4 ε hε
  have hSpos_nat : 0 < S P := by simp only [S]; omega
  have hSpos : (0 : ℝ) < (S P : ℝ) := by exact_mod_cast hSpos_nat
  refine ⟨C1 * (48 * (S P : ℝ) + 3), by positivity, ?_⟩
  intro M A hM hA X H hAwin hX
  have hXposNat : 0 < X := by
    have h1 : 1 ≤ S P := by omega
    have h2 : 1 ≤ (H + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hX' : thresholdSq P * (H + 1) ^ 2 ≤ X := hX
    simp only [thresholdSq] at hX'
    have h3 : 100 ≤ X := by
      calc 100 = 100 * 1 * 1 := by ring
        _ ≤ 100 * S P * (H + 1) ^ 2 := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2
        _ ≤ X := hX'
    omega
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXposNat
  set D : ℝ := 24 * (S P : ℝ) * ((H : ℝ) + 1) ^ 3 / (X : ℝ) with hD
  have hDnonneg : 0 ≤ D := by
    rw [hD]
    exact div_nonneg (by positivity) (le_of_lt hXR)
  set E : ℕ := Nat.ceil D with hE
  have hElt : (E : ℝ) < D + 1 := Nat.ceil_lt_add_one hDnonneg
  have hDle : D ≤ (E : ℝ) := Nat.le_ceil D
  have hco : QuarticWindowResearch.collisionCount P A ≤
      ∑ x ∈ tuples A, (windowFiber P A E x).card := by
    classical
    have hsub : (((tuples A).product (tuples A)).filter
          (fun z => value P z.1 = value P z.2)) ⊆
        (tuples A).biUnion (fun x => ((tuples A).filter (fun y =>
          value P y = value P x ∧
          moment (fun i => (y i : ℤ)) 1 = moment (fun i => (x i : ℤ)) 1 ∧
          |moment (fun i => (y i : ℤ)) 2 - moment (fun i => (x i : ℤ)) 2| ≤ (E : ℤ))).image
            (fun y => (x, y))) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzprod, hzval⟩ := hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzprod
      have hz1win : ∀ i, z.1 i ∈ Finset.Icc X (X + H) :=
        fun i => hAwin (Fintype.mem_piFinset.mp hz1 i)
      have hz2win : ∀ i, z.2 i ∈ Finset.Icc X (X + H) :=
        fun i => hAwin (Fintype.mem_piFinset.mp hz2 i)
      obtain ⟨hoff1, hoff2⟩ :=
        window_moment_quantitative P hP X H hX z.1 z.2 (fun i => ⟨hz1win i, hz2win i⟩) hzval
      have hraw1 : moment (fun i => (z.1 i : ℤ)) 1 = moment (fun i => (z.2 i : ℤ)) 1 := by
        have ha := moment_one_sub_cast (fun i => (z.1 i : ℤ)) X
        have hb := moment_one_sub_cast (fun i => (z.2 i : ℤ)) X
        rw [ha, hb] at hoff1
        linarith
      have hraw2 : moment (fun i => ((z.1 i : ℤ) - X)) 2 - moment (fun i => ((z.2 i : ℤ) - X)) 2 =
          moment (fun i => (z.1 i : ℤ)) 2 - moment (fun i => (z.2 i : ℤ)) 2 :=
        raw_moment_two_diff_eq_offset z.1 z.2 X hoff1
      have hEabs : |moment (fun i => ((z.1 i : ℤ) - X)) 2 - moment (fun i => ((z.2 i : ℤ) - X)) 2| ≤
          (E : ℤ) := by
        have hEX : 24 * (S P : ℤ) * ((H : ℤ) + 1) ^ 3 ≤ (E : ℤ) * (X : ℤ) := by
          have hmul : 24 * (S P : ℝ) * ((H : ℝ) + 1) ^ 3 = D * (X : ℝ) := by
            rw [hD]
            field_simp
          have hreal : 24 * (S P : ℝ) * ((H : ℝ) + 1) ^ 3 ≤ (E : ℝ) * (X : ℝ) := by
            rw [hmul]
            exact mul_le_mul_of_nonneg_right hDle (le_of_lt hXR)
          exact_mod_cast hreal
        have hcancel : (X : ℤ) *
            |moment (fun i => ((z.1 i : ℤ) - X)) 2 - moment (fun i => ((z.2 i : ℤ) - X)) 2| ≤
            (X : ℤ) * (E : ℤ) := by
          have hEX' : 24 * (S P : ℤ) * ((H : ℤ) + 1) ^ 3 ≤ (X : ℤ) * (E : ℤ) := by
            nlinarith [hEX]
          linarith [hoff2, hEX']
        exact le_of_mul_le_mul_left hcancel (by omega : (0 : ℤ) < (X : ℤ))
      apply Finset.mem_biUnion.mpr
      refine ⟨z.1, hz1, ?_⟩
      rw [Finset.mem_image]
      refine ⟨z.2, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨hz2, hzval.symm, hraw1.symm, ?_⟩
      have hrawAbs : |moment (fun i => (z.1 i : ℤ)) 2 - moment (fun i => (z.2 i : ℤ)) 2| ≤ (E : ℤ) := by
        rw [← hraw2]
        exact hEabs
      rw [abs_sub_comm]
      exact hrawAbs
    calc QuarticWindowResearch.collisionCount P A
        = (((tuples A).product (tuples A)).filter
            (fun z => value P z.1 = value P z.2)).card := rfl
      _ ≤ ((tuples A).biUnion (fun x => ((tuples A).filter (fun y =>
            value P y = value P x ∧
            moment (fun i => (y i : ℤ)) 1 = moment (fun i => (x i : ℤ)) 1 ∧
            |moment (fun i => (y i : ℤ)) 2 - moment (fun i => (x i : ℤ)) 2| ≤ (E : ℤ))).image
              (fun y => (x, y)))).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ tuples A, (((tuples A).filter (fun y =>
            value P y = value P x ∧
            moment (fun i => (y i : ℤ)) 1 = moment (fun i => (x i : ℤ)) 1 ∧
            |moment (fun i => (y i : ℤ)) 2 - moment (fun i => (x i : ℤ)) 2| ≤ (E : ℤ))).image
              (fun y => (x, y))).card := Finset.card_biUnion_le
      _ = ∑ x ∈ tuples A, (windowFiber P A E x).card := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.card_image_of_injOn]
          · rfl
          · intro y _ y' _ heq
            exact (Prod.ext_iff.mp heq).2
  have hfib : ∀ x ∈ tuples A, ((windowFiber P A E x).card : ℝ) ≤
      ((2 * E + 1 : ℕ) : ℝ) * C1 * (M : ℝ) ^ ε :=
    fun x hx => windowFiber_card_le P hP h4 ε hε C1 hC1pos hC1 M A hM hA E x hx
  have hcard : ((tuples A).card : ℝ) = (A.card : ℝ) ^ 4 := by
    rw [tuples, Fintype.card_piFinset, Finset.prod_const]
    simp
  have hsum_eq : ∑ x ∈ tuples A, (((2 * E + 1 : ℕ) : ℝ) * C1 * (M : ℝ) ^ ε) =
      ((tuples A).card : ℝ) * (((2 * E + 1 : ℕ) : ℝ) * C1 * (M : ℝ) ^ ε) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hEbound : ((2 * E + 1 : ℕ) : ℝ) ≤
      (48 * (S P : ℝ) + 3) * (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ)) := by
    have hcast : ((2 * E + 1 : ℕ) : ℝ) = 2 * (E : ℝ) + 1 := by push_cast; ring
    have hK3nn : 0 ≤ ((H : ℝ) + 1) ^ 3 / (X : ℝ) :=
      div_nonneg (by positivity) (le_of_lt hXR)
    have hkey : 2 * D + 3 ≤
        (48 * (S P : ℝ) + 3) * (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ)) := by
      have h1 : D = 24 * (S P : ℝ) * ((H : ℝ) + 1) ^ 3 / (X : ℝ) := hD
      have h2 : 24 * (S P : ℝ) * ((H : ℝ) + 1) ^ 3 / (X : ℝ) ≤
          24 * (S P : ℝ) * (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ)) := by
        have h3 : ((H : ℝ) + 1) ^ 3 / (X : ℝ) ≤ 1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ) := by
          linarith [hK3nn]
        calc 24 * (S P : ℝ) * ((H : ℝ) + 1) ^ 3 / (X : ℝ)
            = 24 * (S P : ℝ) * (((H : ℝ) + 1) ^ 3 / (X : ℝ)) := by ring
          _ ≤ 24 * (S P : ℝ) * (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
      rw [h1]
      have h4 : 0 ≤ 24 * (S P : ℝ) := by positivity
      have h5 : 0 ≤ 1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ) := by linarith [hK3nn]
      nlinarith [h2, h4, h5]
    linarith [hcast, hElt, hkey]
  calc eighthMoment P A
      = (QuarticWindowResearch.collisionCount P A : ℝ) :=
        QuarticWindowResearch.eighthMoment_eq_collisionCount P A
    _ ≤ (∑ x ∈ tuples A, (windowFiber P A E x).card : ℝ) := by exact_mod_cast hco
    _ = ∑ x ∈ tuples A, ((windowFiber P A E x).card : ℝ) := by push_cast; ring
    _ ≤ ∑ x ∈ tuples A, (((2 * E + 1 : ℕ) : ℝ) * C1 * (M : ℝ) ^ ε) :=
        Finset.sum_le_sum hfib
    _ = ((tuples A).card : ℝ) * (((2 * E + 1 : ℕ) : ℝ) * C1 * (M : ℝ) ^ ε) := hsum_eq
    _ = (A.card : ℝ) ^ 4 * (((2 * E + 1 : ℕ) : ℝ) * C1 * (M : ℝ) ^ ε) := by rw [hcard]
    _ ≤ (A.card : ℝ) ^ 4 * (((48 * (S P : ℝ) + 3) *
          (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ))) * C1 * (M : ℝ) ^ ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hEbound (show (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε by positivity)
        nlinarith [hmul]
    _ = C1 * (48 * (S P : ℝ) + 3) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 *
          (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ)) := by ring

end Quartic8H2


namespace Quartic8

open QuarticWindowResearch




set_option maxHeartbeats 4000000 in
theorem product_identity_general (a b c : ℤ) (x y : Fin 4 → ℤ)
    (h1 : moment x 1 = moment y 1)
    (hval : a * moment x 4 + b * moment x 3 + c * moment x 2 =
      a * moment y 4 + b * moment y 3 + c * moment y 2) :
    (∏ i : Fin 4, (4 * a * moment x 1 + 3 * b - 4 * a * x i)) -
        (∏ i : Fin 4, (4 * a * moment x 1 + 3 * b - 4 * a * y i)) =
      8 * a ^ 2 * ((moment x 1 ^ 2 - moment x 2) - (moment y 1 ^ 2 - moment y 2)) *
        (4 * a ^ 2 * ((moment x 1 ^ 2 - moment x 2) + (moment y 1 ^ 2 - moment y 2)) +
          12 * a * b * moment x 1 + 9 * b ^ 2 - 8 * a * c) := by
  set A : ℤ := 4 * a * moment x 1 + 3 * b with hA
  have hx := QuarticWindowResearch.characteristic_identity (fun i : Fin 4 => 4 * a * x i) A
  have hy := QuarticWindowResearch.characteristic_identity (fun i : Fin 4 => 4 * a * y i) A
  simp only [scaled_moment] at hx hy
  have h24 : 24 * ((∏ i : Fin 4, (A - 4 * a * x i)) - (∏ i : Fin 4, (A - 4 * a * y i))) =
      24 * (8 * a ^ 2 * ((moment x 1 ^ 2 - moment x 2) - (moment y 1 ^ 2 - moment y 2)) *
        (4 * a ^ 2 * ((moment x 1 ^ 2 - moment x 2) + (moment y 1 ^ 2 - moment y 2)) +
          12 * a * b * moment x 1 + 9 * b ^ 2 - 8 * a * c)) := by
    rw [mul_sub, hx, hy]
    rw [hA]
    rw [← h1]
    linear_combination (-1536 * a ^ 3) * hval
  have hcancel : (24 : ℤ) ≠ 0 := by norm_num
  have hmain := mul_left_cancel₀ hcancel h24
  simpa [hA, h1] using hmain

end Quartic8

namespace Quartic8H2

open QuarticWindowResearch Quartic8


set_option maxHeartbeats 4000000 in
theorem H3_window_bound_from_H2 (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (h4 : P.coeff 4 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      ∀ (X H : ℕ), A ⊆ Finset.Icc X (X + H) → thresholdCube P * (H + 1) ^ 3 ≤ X →
        eighthMoment P A ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  obtain ⟨C2, hC2pos, hC2⟩ := H2_window_bound P hP h4 ε hε
  refine ⟨2 * C2, by linarith, ?_⟩
  intro M A hM hA X H hAwin hX
  have h1S : (1 : ℕ) ≤ S P := by simp only [S]; omega
  have hX' := hX
  simp only [thresholdCube] at hX'
  have hXposNat : 0 < X := by
    have h2 : 1 ≤ (H + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h3 : 100 ≤ X := by
      calc 100 = 100 * 1 * 1 := by ring
        _ ≤ 100 * S P * (H + 1) ^ 3 := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1S) h2
        _ ≤ X := hX'
    omega
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXposNat
  have hSq : thresholdSq P * (H + 1) ^ 2 ≤ X := by
    have h1 : (H + 1) ^ 2 ≤ (H + 1) ^ 3 := by
      calc (H + 1) ^ 2 = (H + 1) ^ 2 * 1 := by ring
        _ ≤ (H + 1) ^ 2 * (H + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (H + 1) ^ 3 := by ring
    calc thresholdSq P * (H + 1) ^ 2 ≤ thresholdSq P * (H + 1) ^ 3 :=
          Nat.mul_le_mul_left _ h1
      _ = thresholdCube P * (H + 1) ^ 3 := rfl
      _ ≤ X := hX
  have hbase := hC2 M A hM hA X H hAwin hSq
  have hK3le : ((H : ℝ) + 1) ^ 3 ≤ (X : ℝ) := by
    have hcast : ((100 * S P : ℕ) : ℝ) * (((H : ℕ) + 1 : ℕ) : ℝ) ^ 3 ≤ (X : ℝ) := by
      exact_mod_cast hX'
    push_cast at hcast
    have hS1R : (1 : ℝ) ≤ (S P : ℝ) := by exact_mod_cast h1S
    nlinarith [hcast, hS1R]
  have hdiv : ((H : ℝ) + 1) ^ 3 / (X : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hXR]
    linarith [hK3le]
  have hfactor : 1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ) ≤ 2 := by linarith
  calc eighthMoment P A ≤ C2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 *
        (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ)) := hbase
    _ ≤ C2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 * 2 := by
        have hnn : (0 : ℝ) ≤ C2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
          have hMnn : (0 : ℝ) ≤ (M : ℝ) := by positivity
          have hMε : (0 : ℝ) ≤ (M : ℝ) ^ ε := Real.rpow_nonneg hMnn ε
          positivity
        exact mul_le_mul_of_nonneg_left hfactor hnn
    _ = 2 * C2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring

end Quartic8H2



set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.QuarticWindowQuantitative
    (P : Polynomial ℤ) (hP : P.natDegree = 4) (h4 : P.coeff 4 ≠ 0)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      ∀ (X H : ℕ), A ⊆ Finset.Icc X (X + H) →
      Quartic8.thresholdSq P * (H + 1) ^ 2 ≤ X →
      QuarticWindowResearch.eighthMoment P A
        ≤ C * (M : ℝ) ^ eps * (A.card : ℝ) ^ 4 *
            (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ)) :=
  Quartic8H2.H2_window_bound P hP h4 eps heps
