import Mathlib
import Conjectures.Cuts.Task26b9405310c4ec0b408157f6
import Conjectures.Goldbach.Type2MovingDiagonalMoment

/-!
Quartic eighth moment: restricted collision count

Fixed-fibre divisor-counting route for the quartic eighth-moment problem:

* integer product identity: equal first and second power sums plus equal
  sums of `a X^4 + b X^3` force equal products
  `prod_i (4 a s + 3 b - 4 a x_i)`;
* ordered integer four-factor counting `at most 8 * tau(|N|)^3`;
* uniform fixed-target fibre bound `F(r1, r2, q) at most C(P, eps) M^eps`;
* restricted collision count `N12(P,A) at most C(P,eps) M^eps |A|^4`.

The divisor-growth input is the verified project lemma
`GoldbachTransitionSquare.divisorPower`; the product identity, factor
counting and fibre bounds are formalised in this module.
-/

open Finset
open scoped BigOperators





open Finset
open scoped BigOperators



















namespace FactorTuples


set_option maxHeartbeats 4000000 in
def signedDivisors (N : ℤ) : Finset ℤ :=
  (N.natAbs.divisors.image (fun d : ℕ => (d : ℤ))) ∪
    (N.natAbs.divisors.image (fun d : ℕ => -(d : ℤ)))


set_option maxHeartbeats 4000000 in
theorem card_signedDivisors_le (N : ℤ) :
    (signedDivisors N).card ≤ 2 * N.natAbs.divisors.card := by
  unfold signedDivisors
  have h1 : (N.natAbs.divisors.image (fun d : ℕ => (d : ℤ))).card ≤ N.natAbs.divisors.card :=
    Finset.card_image_le
  have h2 : (N.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))).card ≤ N.natAbs.divisors.card :=
    Finset.card_image_le
  calc ((N.natAbs.divisors.image (fun d : ℕ => (d : ℤ))) ∪
        (N.natAbs.divisors.image (fun d : ℕ => -(d : ℤ)))).card
      ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ N.natAbs.divisors.card + N.natAbs.divisors.card := by linarith
    _ = 2 * N.natAbs.divisors.card := by ring


set_option maxHeartbeats 4000000 in
theorem mem_signedDivisors {N w : ℤ} (hN : N ≠ 0) (hdiv : w ∣ N) (hw : w ≠ 0) :
    w ∈ signedDivisors N := by
  obtain ⟨c, hc⟩ := hdiv
  have hnat : w.natAbs ∣ N.natAbs := by
    rw [hc, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hNnat : N.natAbs ≠ 0 := by
    intro h
    exact hN (Int.natAbs_eq_zero.mp h)
  have hmem : w.natAbs ∈ N.natAbs.divisors := Nat.mem_divisors.mpr ⟨hnat, hNnat⟩
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · -- `w < 0`: `w = -(w.natAbs : ℤ)`
    have hna : ((-w).natAbs : ℤ) = -w := Int.natAbs_of_nonneg (by linarith)
    rw [Int.natAbs_neg] at hna
    unfold signedDivisors
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨w.natAbs, hmem, by rw [hna]; ring⟩
  · -- `0 < w`: `w = (w.natAbs : ℤ)`
    have hna : ((w.natAbs : ℕ) : ℤ) = w := Int.natAbs_of_nonneg (by linarith)
    unfold signedDivisors
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨w.natAbs, hmem, hna⟩


set_option maxHeartbeats 4000000 in
theorem factor_card_le (N : ℤ) (hN : N ≠ 0) (S : Finset (Fin 4 → ℤ))
    (hS : ∀ w ∈ S, w 0 * w 1 * w 2 * w 3 = N) :
    S.card ≤ 2 ^ 3 * N.natAbs.divisors.card ^ 3 := by
  classical
  let f : (Fin 4 → ℤ) → (Fin 3 → ℤ) := fun w i => w i.castSucc
  have hmem0 : ∀ w ∈ S, w 0 ∣ N := by
    intro w hw
    exact ⟨w 1 * w 2 * w 3, by rw [← hS w hw]; ring⟩
  have hmem1 : ∀ w ∈ S, w 1 ∣ N := by
    intro w hw
    exact ⟨w 0 * w 2 * w 3, by rw [← hS w hw]; ring⟩
  have hmem2 : ∀ w ∈ S, w 2 ∣ N := by
    intro w hw
    exact ⟨w 0 * w 1 * w 3, by rw [← hS w hw]; ring⟩
  have hnz0 : ∀ w ∈ S, w 0 ≠ 0 := by
    intro w hw h
    exact hN (by rw [← hS w hw, h]; ring)
  have hnz1 : ∀ w ∈ S, w 1 ≠ 0 := by
    intro w hw h
    exact hN (by rw [← hS w hw, h]; ring)
  have hnz2 : ∀ w ∈ S, w 2 ≠ 0 := by
    intro w hw h
    exact hN (by rw [← hS w hw, h]; ring)
  have hinj : Set.InjOn f (S : Set (Fin 4 → ℤ)) := by
    intro w hw v hv heq
    have h0 : w 0 = v 0 := congrFun heq 0
    have h1 : w 1 = v 1 := congrFun heq 1
    have h2 : w 2 = v 2 := congrFun heq 2
    have hprod : w 0 * w 1 * w 2 * w 3 = v 0 * v 1 * v 2 * v 3 := by
      rw [hS w hw, hS v hv]
    rw [h0, h1, h2] at hprod
    have hne : v 0 * v 1 * v 2 ≠ 0 := by
      intro h
      have h' : v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0 := by
        rcases mul_eq_zero.mp h with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h2)
      rcases h' with h1 | h1 | h1
      · exact hnz0 v hv h1
      · exact hnz1 v hv h1
      · exact hnz2 v hv h1
    have h3 : w 3 = v 3 := mul_left_cancel₀ hne hprod
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have himage : S.image f ⊆ Fintype.piFinset (fun _ : Fin 3 => signedDivisors N) := by
    intro g hg
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hg
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · exact mem_signedDivisors hN (hmem0 w hw) (hnz0 w hw)
    · exact mem_signedDivisors hN (hmem1 w hw) (hnz1 w hw)
    · exact mem_signedDivisors hN (hmem2 w hw) (hnz2 w hw)
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fintype.piFinset (fun _ : Fin 3 => signedDivisors N)).card :=
        Finset.card_le_card himage
    _ = (signedDivisors N).card ^ 3 := by
        rw [Fintype.card_piFinset]
        simp
    _ ≤ (2 * N.natAbs.divisors.card) ^ 3 := by
        apply Nat.pow_le_pow_left (card_signedDivisors_le N) 3
    _ = 2 ^ 3 * N.natAbs.divisors.card ^ 3 := by ring

end FactorTuples







namespace Quartic8

open QuarticWindowResearch


set_option maxHeartbeats 4000000 in
theorem scaled_moment (a : ℤ) (x : Fin 4 → ℤ) (j : ℕ) :
    moment (fun i : Fin 4 => 4 * a * x i) j = (4 * a) ^ j * moment x j := by
  simp only [moment, mul_pow, Finset.mul_sum]


set_option maxHeartbeats 4000000 in
theorem product_identity (a b : ℤ) (x y : Fin 4 → ℤ)
    (h1 : moment x 1 = moment y 1)
    (h2 : moment x 2 = moment y 2)
    (hP : a * moment x 4 + b * moment x 3 = a * moment y 4 + b * moment y 3) :
    (∏ i : Fin 4, (4 * a * moment x 1 + 3 * b - 4 * a * x i)) =
      (∏ i : Fin 4, (4 * a * moment x 1 + 3 * b - 4 * a * y i)) := by
  set A : ℤ := 4 * a * moment x 1 + 3 * b with hA
  have hx := QuarticWindowResearch.characteristic_identity (fun i : Fin 4 => 4 * a * x i) A
  have hy := QuarticWindowResearch.characteristic_identity (fun i : Fin 4 => 4 * a * y i) A
  simp only [scaled_moment] at hx hy
  have h24 : 24 * (∏ i : Fin 4, (A - 4 * a * x i)) =
      24 * (∏ i : Fin 4, (A - 4 * a * y i)) := by
    rw [hx, hy]
    have hA' : A = 4 * a * moment x 1 + 3 * b := hA
    rw [hA']
    rw [← h1, ← h2]
    linear_combination (-24 * (4 * a) ^ 3) * hP
  have hcancel : (24 : ℤ) ≠ 0 := by norm_num
  have := mul_left_cancel₀ hcancel h24
  simpa only [hA] using this

end Quartic8






namespace TauGrowth

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem tau_le_rpow (delta : ℝ) (hdelta : 0 < delta) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ delta := by
  have hdelta_pos : 0 < 1 / delta := div_pos one_pos hdelta
  obtain ⟨K, hK1, hKdelta⟩ : ∃ K : ℕ, 1 ≤ K ∧ (1 : ℝ) / K ≤ delta := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / delta)
    have hK1 : 0 < K := by
      have : (0 : ℝ) < (K : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨K + 1, by omega, ?_⟩
    have hKpos_c : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    have hKmul : (1 : ℝ) < (K : ℝ) * delta := by
      rw [div_lt_iff₀ hdelta] at hK
      linarith
    rw [div_le_iff₀ hKpos_c]
    rw [hcast]
    nlinarith [hKmul, hdelta]
  obtain ⟨C0, hC0, hC0b⟩ := GoldbachTransitionSquare.divisorPower K (by omega : 0 < K)
  have hC0pos : (0 : ℝ) < C0 := lt_of_lt_of_le (by norm_num) hC0
  refine ⟨C0 ^ ((K : ℝ)⁻¹), by positivity, fun n hn => ?_⟩
  have hnpos : 0 < n := by omega
  have hcard_nonneg : (0 : ℝ) ≤ (n.divisors.card : ℝ) := by positivity
  have hKne : (K : ℝ) ≠ 0 := by
    have : K ≠ 0 := by omega
    exact_mod_cast this
  have htau : (n.divisors.card : ℝ) = ((n.divisors.card : ℝ) ^ K) ^ ((K : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast (x := (n.divisors.card : ℝ)) (n := K)]
    rw [← Real.rpow_mul hcard_nonneg]
    rw [show (K : ℝ) * (K : ℝ)⁻¹ = 1 by rw [mul_inv_cancel₀ hKne]]
    rw [Real.rpow_one]
  have hpow := hC0b n hnpos
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hKdelta' : (K : ℝ)⁻¹ ≤ delta := by
    simpa [one_div] using hKdelta
  calc (n.divisors.card : ℝ)
      = ((n.divisors.card : ℝ) ^ K) ^ ((K : ℝ)⁻¹) := htau
    _ ≤ (C0 * (n : ℝ)) ^ ((K : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hcard_nonneg K) hpow (by positivity)
    _ = C0 ^ ((K : ℝ)⁻¹) * (n : ℝ) ^ ((K : ℝ)⁻¹) :=
        Real.mul_rpow hC0pos.le hnnonneg
    _ ≤ C0 ^ ((K : ℝ)⁻¹) * (n : ℝ) ^ delta := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2 : (n : ℝ) ^ ((K : ℝ)⁻¹) ≤ (n : ℝ) ^ delta :=
          Real.rpow_le_rpow_of_exponent_le h1 hKdelta'
        exact mul_le_mul_of_nonneg_left h2 (by positivity)

end TauGrowth


namespace Quartic8Restricted

open QuarticWindowResearch




set_option maxHeartbeats 4000000 in
def valueZ (P : Polynomial ℤ) (z : Fin 4 → ℤ) : ℤ := ∑ i, P.eval (z i)


set_option maxHeartbeats 4000000 in
def sx (x : Fin 4 → ℕ) : ℤ := moment (fun i => (x i : ℤ)) 1


set_option maxHeartbeats 4000000 in
def Nx (P : Polynomial ℤ) (x : Fin 4 → ℕ) : ℤ :=
  ∏ i : Fin 4, (4 * P.coeff 4 * sx x + 3 * P.coeff 3 - 4 * P.coeff 4 * (x i : ℤ))


set_option maxHeartbeats 4000000 in
def gmap (P : Polynomial ℤ) (x y : Fin 4 → ℕ) : Fin 4 → ℤ :=
  fun i => 4 * P.coeff 4 * sx x + 3 * P.coeff 3 - 4 * P.coeff 4 * (y i : ℤ)


set_option maxHeartbeats 4000000 in
def restrictedCount (P : Polynomial ℤ) (A : Finset ℕ) : ℕ :=
  (((tuples A).product (tuples A)).filter (fun z =>
    value P z.1 = value P z.2 ∧
    moment (fun i => (z.1 i : ℤ)) 1 = moment (fun i => (z.2 i : ℤ)) 1 ∧
    moment (fun i => (z.1 i : ℤ)) 2 = moment (fun i => (z.2 i : ℤ)) 2)).card


set_option maxHeartbeats 4000000 in
def fiber (P : Polynomial ℤ) (A : Finset ℕ) (x : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) :=
  (tuples A).filter (fun y =>
    value P y = value P x ∧
    moment (fun i => (y i : ℤ)) 1 = moment (fun i => (x i : ℤ)) 1 ∧
    moment (fun i => (y i : ℤ)) 2 = moment (fun i => (x i : ℤ)) 2)

set_option maxHeartbeats 4000000 in
theorem value_valueZ (P : Polynomial ℤ) (x : Fin 4 → ℕ) :
    value P x = valueZ P (fun i => (x i : ℤ)) := rfl


set_option maxHeartbeats 4000000 in
theorem eval_quartic (P : Polynomial ℤ) (hP : P.natDegree = 4) (y : ℤ) :
    P.eval y = P.coeff 0 + P.coeff 1 * y + P.coeff 2 * y ^ 2 + P.coeff 3 * y ^ 3 +
      P.coeff 4 * y ^ 4 := by
  rw [Polynomial.eval_eq_sum_range, hP]
  simp [Finset.sum_range_succ]


set_option maxHeartbeats 4000000 in
theorem valueZ_eq (P : Polynomial ℤ) (hP : P.natDegree = 4) (z : Fin 4 → ℤ) :
    valueZ P z = 4 * P.coeff 0 + P.coeff 1 * moment z 1 + P.coeff 2 * moment z 2 +
      P.coeff 3 * moment z 3 + P.coeff 4 * moment z 4 := by
  unfold valueZ moment
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, eval_quartic P hP]
  ring


set_option maxHeartbeats 4000000 in
theorem coeff_relation (P : Polynomial ℤ) (hP : P.natDegree = 4) (z w : Fin 4 → ℤ)
    (hval : valueZ P z = valueZ P w)
    (h1 : moment z 1 = moment w 1) (h2 : moment z 2 = moment w 2) :
    P.coeff 4 * moment z 4 + P.coeff 3 * moment z 3 =
      P.coeff 4 * moment w 4 + P.coeff 3 * moment w 3 := by
  have hz := valueZ_eq P hP z
  have hw := valueZ_eq P hP w
  rw [h1, h2] at hz
  linarith


set_option maxHeartbeats 4000000 in
theorem Nx_eq_prod_gmap (P : Polynomial ℤ) (x : Fin 4 → ℕ) :
    Nx P x = ∏ i, gmap P x x i := rfl


set_option maxHeartbeats 4000000 in
theorem fiber_prod_eq (P : Polynomial ℤ) (hP : P.natDegree = 4) (x y : Fin 4 → ℕ)
    (hval : valueZ P (fun i => (x i : ℤ)) = valueZ P (fun i => (y i : ℤ)))
    (hm1 : moment (fun i => (x i : ℤ)) 1 = moment (fun i => (y i : ℤ)) 1)
    (hm2 : moment (fun i => (x i : ℤ)) 2 = moment (fun i => (y i : ℤ)) 2) :
    ∏ i, gmap P x y i = Nx P x := by
  have hPc := coeff_relation P hP (fun i => (x i : ℤ)) (fun i => (y i : ℤ)) hval hm1 hm2
  have hprod := Quartic8.product_identity (P.coeff 4) (P.coeff 3)
    (fun i => (x i : ℤ)) (fun i => (y i : ℤ)) hm1 hm2 hPc
  unfold Nx gmap sx
  rw [hprod.symm]


set_option maxHeartbeats 4000000 in
theorem gmap_inj (P : Polynomial ℤ) (h4 : P.coeff 4 ≠ 0) (x y y' : Fin 4 → ℕ)
    (heq : gmap P x y = gmap P x y') : y = y' := by
  have hne : (4 * P.coeff 4 : ℤ) ≠ 0 := by
    intro h
    exact h4 (by nlinarith)
  funext i
  have hi := congrFun heq i
  have hlin : (4 * P.coeff 4) * (y i : ℤ) = (4 * P.coeff 4) * (y' i : ℤ) := by
    unfold gmap at hi
    linarith
  have hZ : (y i : ℤ) = (y' i : ℤ) := mul_left_cancel₀ hne hlin
  exact_mod_cast hZ


set_option maxHeartbeats 4000000 in
theorem Nx_natAbs_le (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M) (x : Fin 4 → ℕ)
    (hx1 : ∀ i, 1 ≤ x i) (hxM : ∀ i, x i ≤ M) :
    (Nx P x).natAbs ≤ (12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) ^ 4 * M ^ 4 := by
  have hs_val (i : Fin 4) : sx x - (x i : ℤ) = ∑ j ∈ Finset.univ.erase i, (x j : ℤ) := by
    have hsum : sx x = (x i : ℤ) + ∑ j ∈ Finset.univ.erase i, (x j : ℤ) := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) (fun j => (x j : ℤ))
        (Finset.mem_univ i)
      unfold sx moment
      simp only [pow_one]
      rw [← h]
      ring
    rw [hsum]
    ring
  have hbound (i : Fin 4) :
      |4 * P.coeff 4 * (sx x - (x i : ℤ)) + 3 * P.coeff 3| ≤
        12 * ((P.coeff 4).natAbs : ℤ) * (M : ℤ) + 3 * ((P.coeff 3).natAbs : ℤ) := by
    have hsle : sx x - (x i : ℤ) ≤ 3 * (M : ℤ) := by
      rw [hs_val i]
      have hcard : (Finset.univ.erase i).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
      calc ∑ j ∈ Finset.univ.erase i, (x j : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, (M : ℤ) := by
              apply Finset.sum_le_sum
              intro j _
              exact_mod_cast hxM j
        _ = (Finset.univ.erase i).card * (M : ℤ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = 3 * (M : ℤ) := by
            rw [hcard]
            norm_num
    have hsnn : 0 ≤ sx x - (x i : ℤ) := by
      rw [hs_val i]
      exact Finset.sum_nonneg fun j _ => by positivity
    have habs : |4 * P.coeff 4 * (sx x - (x i : ℤ))| ≤
        12 * ((P.coeff 4).natAbs : ℤ) * (M : ℤ) := by
      rw [abs_mul]
      have ha : |4 * (P.coeff 4 : ℤ)| = 4 * ((P.coeff 4).natAbs : ℤ) := by
        rw [abs_mul]
        simp [Int.natCast_natAbs]
      rw [ha, abs_of_nonneg hsnn]
      have hmul : (4 * ((P.coeff 4).natAbs : ℤ)) * (sx x - (x i : ℤ)) ≤
          (4 * ((P.coeff 4).natAbs : ℤ)) * (3 * (M : ℤ)) :=
        mul_le_mul_of_nonneg_left hsle (by positivity)
      nlinarith [hmul]
    have hb : |3 * (P.coeff 3 : ℤ)| = 3 * ((P.coeff 3).natAbs : ℤ) := by
      rw [abs_mul]
      simp [Int.natCast_natAbs]
    calc |4 * P.coeff 4 * (sx x - (x i : ℤ)) + 3 * P.coeff 3|
        ≤ |4 * P.coeff 4 * (sx x - (x i : ℤ))| + |3 * P.coeff 3| := abs_add_le _ _
      _ ≤ 12 * ((P.coeff 4).natAbs : ℤ) * (M : ℤ) + 3 * ((P.coeff 3).natAbs : ℤ) := by
          rw [hb]
          linarith [habs]
  have hkey (i : Fin 4) :
      (4 * P.coeff 4 * sx x + 3 * P.coeff 3 - 4 * P.coeff 4 * (x i : ℤ)).natAbs ≤
        (12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) * M := by
    have hfac : 4 * P.coeff 4 * sx x + 3 * P.coeff 3 - 4 * P.coeff 4 * (x i : ℤ) =
        4 * P.coeff 4 * (sx x - (x i : ℤ)) + 3 * P.coeff 3 := by ring
    rw [hfac]
    have h1 := hbound i
    have h2 : ((12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) * M : ℕ) =
        12 * (P.coeff 4).natAbs * M + 3 * (P.coeff 3).natAbs * M := by ring
    have hR : 12 * ((P.coeff 4).natAbs : ℤ) * (M : ℤ) + 3 * ((P.coeff 3).natAbs : ℤ) ≤
        (((12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) * M : ℕ) : ℤ) := by
      have hcast : (((12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) * M : ℕ) : ℤ) =
          12 * ((P.coeff 4).natAbs : ℤ) * (M : ℤ) + 3 * ((P.coeff 3).natAbs : ℤ) * (M : ℤ) := by
        push_cast
        ring
      rw [hcast]
      have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
      have ha : (0 : ℤ) ≤ ((P.coeff 4).natAbs : ℤ) := by positivity
      have hb : (0 : ℤ) ≤ ((P.coeff 3).natAbs : ℤ) := by positivity
      nlinarith [mul_nonneg ha (by linarith : (0 : ℤ) ≤ (M : ℤ) - 1),
        mul_nonneg hb (by linarith : (0 : ℤ) ≤ (M : ℤ) - 1)]
    have h2' : ((4 * P.coeff 4 * (sx x - (x i : ℤ)) + 3 * P.coeff 3).natAbs : ℤ) ≤
        (((12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) * M : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact le_trans h1 hR
    exact_mod_cast h2'
  unfold Nx
  rw [Int.natAbs_prod]
  calc ∏ i : Fin 4, (4 * P.coeff 4 * sx x + 3 * P.coeff 3 - 4 * P.coeff 4 * (x i : ℤ)).natAbs
      ≤ ∏ _i : Fin 4, ((12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) * M) := by
        apply Finset.prod_le_prod
        intro i _
        exact hkey i
    _ = ((12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) * M) ^ 4 := by
        rw [Fin.prod_univ_four]
        ring
    _ = (12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) ^ 4 * M ^ 4 := by ring

end Quartic8Restricted







namespace Quartic8RestrictedTwo

open Quartic8Restricted
open QuarticWindowResearch




set_option maxHeartbeats 4000000 in
theorem restrictedCount_le_sum_fiber (P : Polynomial ℤ) (A : Finset ℕ) :
    restrictedCount P A ≤ ∑ x ∈ tuples A, (fiber P A x).card := by
  classical
  have hsub : ((tuples A).product (tuples A)).filter (fun z =>
      value P z.1 = value P z.2 ∧
      moment (fun i => (z.1 i : ℤ)) 1 = moment (fun i => (z.2 i : ℤ)) 1 ∧
      moment (fun i => (z.1 i : ℤ)) 2 = moment (fun i => (z.2 i : ℤ)) 2) ⊆
    (tuples A).biUnion (fun x => ((tuples A).filter (fun y =>
      value P y = value P x ∧
      moment (fun i => (y i : ℤ)) 1 = moment (fun i => (x i : ℤ)) 1 ∧
      moment (fun i => (y i : ℤ)) 2 = moment (fun i => (x i : ℤ)) 2)).image (fun y => (x, y))) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzprod, hzcond⟩ := hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzprod
    exact Finset.mem_biUnion.mpr
      ⟨z.1, hz1, Finset.mem_image.mpr ⟨z.2, Finset.mem_filter.mpr ⟨hz2, hzcond.1.symm, hzcond.2.1.symm, hzcond.2.2.symm⟩, rfl⟩⟩
  calc restrictedCount P A
      = (((tuples A).product (tuples A)).filter (fun z =>
          value P z.1 = value P z.2 ∧
          moment (fun i => (z.1 i : ℤ)) 1 = moment (fun i => (z.2 i : ℤ)) 1 ∧
          moment (fun i => (z.1 i : ℤ)) 2 = moment (fun i => (z.2 i : ℤ)) 2)).card := rfl
    _ ≤ ((tuples A).biUnion (fun x => ((tuples A).filter (fun y =>
          value P y = value P x ∧
          moment (fun i => (y i : ℤ)) 1 = moment (fun i => (x i : ℤ)) 1 ∧
          moment (fun i => (y i : ℤ)) 2 = moment (fun i => (x i : ℤ)) 2)).image
            (fun y => (x, y)))).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ tuples A, (((tuples A).filter (fun y =>
          value P y = value P x ∧
          moment (fun i => (y i : ℤ)) 1 = moment (fun i => (x i : ℤ)) 1 ∧
          moment (fun i => (y i : ℤ)) 2 = moment (fun i => (x i : ℤ)) 2)).image
            (fun y => (x, y))).card := Finset.card_biUnion_le
    _ = ∑ x ∈ tuples A, (fiber P A x).card := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.card_image_of_injOn]
        · rfl
        · intro y _ y' _ heq
          exact (Prod.ext_iff.mp heq).2


set_option maxHeartbeats 4000000 in
theorem fiber_card_le_nonzero (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (h4 : P.coeff 4 ≠ 0) (A : Finset ℕ) (x : Fin 4 → ℕ) (hx : x ∈ tuples A)
    (hN : Nx P x ≠ 0) :
    (fiber P A x).card ≤ 2 ^ 3 * (Nx P x).natAbs.divisors.card ^ 3 := by
  classical
  have hinj : Set.InjOn (gmap P x) ↑(fiber P A x) := by
    intro y _ y' _ heq
    exact gmap_inj P h4 x y y' heq
  have hcard : ((fiber P A x).image (gmap P x)).card = (fiber P A x).card :=
    Finset.card_image_of_injOn hinj
  have hprod : ∀ w ∈ (fiber P A x).image (gmap P x),
      w 0 * w 1 * w 2 * w 3 = Nx P x := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    rw [fiber, Finset.mem_filter] at hy
    obtain ⟨-, hval, hm1, hm2⟩ := hy
    have hvalZ : valueZ P (fun i => (x i : ℤ)) = valueZ P (fun i => (y i : ℤ)) := by
      rw [← value_valueZ, ← value_valueZ]
      exact hval.symm
    have h1 : moment (fun i => (x i : ℤ)) 1 = moment (fun i => (y i : ℤ)) 1 := hm1.symm
    have h2 : moment (fun i => (x i : ℤ)) 2 = moment (fun i => (y i : ℤ)) 2 := hm2.symm
    have hp := fiber_prod_eq P hP x y hvalZ h1 h2
    rw [Fin.prod_univ_four] at hp
    exact hp
  calc (fiber P A x).card = ((fiber P A x).image (gmap P x)).card := hcard.symm
    _ ≤ 2 ^ 3 * (Nx P x).natAbs.divisors.card ^ 3 :=
        FactorTuples.factor_card_le (Nx P x) hN _ hprod


set_option maxHeartbeats 4000000 in
theorem sum_erase_eq (y : Fin 4 → ℕ) (j : Fin 4) :
    ∑ k ∈ Finset.univ.erase j, (y k : ℤ) = sx y - (y j : ℤ) := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) (fun k => (y k : ℤ))
    (Finset.mem_univ j)
  unfold sx moment
  simp only [pow_one] at h ⊢
  linarith


set_option maxHeartbeats 4000000 in
theorem fiber_card_le_zero (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (h4 : P.coeff 4 ≠ 0) (A : Finset ℕ) (M : ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (x : Fin 4 → ℕ) (hx : x ∈ tuples A) (hN : Nx P x = 0) :
    (fiber P A x).card ≤ 4 * (3 * (P.coeff 3).natAbs + 2) ^ 3 := by
  classical
  set K : ℕ := 3 * (P.coeff 3).natAbs + 2 with hK
  have hne4 : (4 * P.coeff 4 : ℤ) ≠ 0 := by
    intro h
    exact h4 (by nlinarith)
  have hpos : ∀ y ∈ fiber P A x, ∀ k, 1 ≤ y k := by
    intro y hy k
    rw [fiber, Finset.mem_filter] at hy
    have hmem : y ∈ tuples A := hy.1
    have hk : y k ∈ A := Fintype.mem_piFinset.mp hmem k
    have := hA hk
    simp only [Finset.mem_Icc] at this
    exact this.1
  have hex : ∀ y ∈ fiber P A x, ∃ j : Fin 4, gmap P x y j = 0 := by
    intro y hy
    rw [fiber, Finset.mem_filter] at hy
    obtain ⟨-, hval, hm1, hm2⟩ := hy
    have hvalZ : valueZ P (fun i => (x i : ℤ)) = valueZ P (fun i => (y i : ℤ)) := by
      rw [← value_valueZ, ← value_valueZ]
      exact hval.symm
    have h1 : moment (fun i => (x i : ℤ)) 1 = moment (fun i => (y i : ℤ)) 1 := hm1.symm
    have h2 : moment (fun i => (x i : ℤ)) 2 = moment (fun i => (y i : ℤ)) 2 := hm2.symm
    have hp := fiber_prod_eq P hP x y hvalZ h1 h2
    have hzero : ∏ i, gmap P x y i = 0 := by rw [hp, hN]
    rw [Finset.prod_eq_zero_iff] at hzero
    obtain ⟨j, -, hj⟩ := hzero
    exact ⟨j, hj⟩
  let T : Fin 4 → Finset (Fin 4 → ℕ) := fun j =>
    (fiber P A x).filter (fun y => gmap P x y j = 0)
  have hsub : fiber P A x ⊆ Finset.univ.biUnion T := by
    intro y hy
    obtain ⟨j, hj⟩ := hex y hy
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hy, hj⟩⟩
  have hcardT : ∀ j : Fin 4, (T j).card ≤ K ^ 3 := by
    intro j
    have hmaps : Set.MapsTo (fun y : Fin 4 → ℕ => fun i : Fin 3 => y (j.succAbove i))
        ↑(T j) ↑(Fintype.piFinset (fun _ : Fin 3 => Finset.range K)) := by
      intro y hy
      change (fun i : Fin 3 => y (j.succAbove i)) ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range K)
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hyfib : y ∈ fiber P A x := (Finset.mem_filter.mp hy).1
      have hzero : gmap P x y j = 0 := (Finset.mem_filter.mp hy).2
      have hS : (4 * P.coeff 4) * (∑ k ∈ Finset.univ.erase j, (y k : ℤ)) =
          -3 * P.coeff 3 := by
        obtain ⟨-, hm1, -⟩ := (Finset.mem_filter.mp hyfib).2
        have hsy : sx y = sx x := hm1
        unfold gmap at hzero
        rw [← hsy] at hzero
        have hsum := sum_erase_eq y j
        rw [hsum]
        linear_combination hzero
      have hSabs : |∑ k ∈ Finset.univ.erase j, (y k : ℤ)| ≤ 3 * ((P.coeff 3).natAbs : ℤ) := by
        have h1 : |(4 * P.coeff 4 : ℤ)| * |∑ k ∈ Finset.univ.erase j, (y k : ℤ)| =
            3 * ((P.coeff 3).natAbs : ℤ) := by
          rw [← abs_mul, hS]
          have : |(-3 * P.coeff 3 : ℤ)| = 3 * ((P.coeff 3).natAbs : ℤ) := by
            rw [abs_mul]
            simp [Int.natCast_natAbs]
          rw [this]
        have h2 : (1 : ℤ) ≤ |(4 * P.coeff 4 : ℤ)| := by
          have ha : |(4 * P.coeff 4 : ℤ)| = 4 * ((P.coeff 4).natAbs : ℤ) := by
            rw [abs_mul]
            simp [Int.natCast_natAbs]
          rw [ha]
          have hpos : 1 ≤ (P.coeff 4).natAbs := by
            have h4' : P.coeff 4 ≠ 0 := h4
            omega
          have hcast : (1 : ℤ) ≤ ((P.coeff 4).natAbs : ℤ) := by exact_mod_cast hpos
          linarith
        nlinarith [h1, h2, abs_nonneg (∑ k ∈ Finset.univ.erase j, (y k : ℤ))]
      have hcoord : (y (j.succAbove i) : ℤ) ≤ 3 * ((P.coeff 3).natAbs : ℤ) := by
        have hmem : j.succAbove i ∈ Finset.univ.erase j := by
          rw [Finset.mem_erase]
          exact ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩
        have hypos : ∀ k ∈ Finset.univ.erase j, (0 : ℤ) ≤ (y k : ℤ) := fun k _ => by positivity
        have hsingle := Finset.single_le_sum (s := Finset.univ.erase j)
          (f := fun k => (y k : ℤ)) hypos hmem
        linarith [hSabs, le_abs_self (∑ k ∈ Finset.univ.erase j, (y k : ℤ))]
      have : (y (j.succAbove i)) ≤ 3 * (P.coeff 3).natAbs := by
        exact_mod_cast hcoord
      omega
    have hinj : Set.InjOn (fun y : Fin 4 → ℕ => fun i : Fin 3 => y (j.succAbove i))
        ↑(T j) := by
      intro y hy y' hy' heq
      funext k
      by_cases hk : k = j
      · rw [hk]
        have h1 : gmap P x y j = 0 := (Finset.mem_filter.mp hy).2
        have h2 : gmap P x y' j = 0 := (Finset.mem_filter.mp hy').2
        unfold gmap at h1 h2
        have hZ : (y j : ℤ) = (y' j : ℤ) := by
          have : (4 * P.coeff 4) * (y j : ℤ) = (4 * P.coeff 4) * (y' j : ℤ) := by
            linarith
          exact mul_left_cancel₀ hne4 this
        exact_mod_cast hZ
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := k) (y := j) hk
        have h := congrFun heq i
        change y (j.succAbove i) = y' (j.succAbove i) at h
        rwa [hi] at h
    have hle := Finset.card_le_card_of_injOn _ hmaps hinj
    calc (T j).card ≤ (Fintype.piFinset (fun _ : Fin 3 => Finset.range K)).card := hle
      _ = K ^ 3 := by
          rw [Fintype.card_piFinset]
          simp
  calc (fiber P A x).card ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.univ, (T j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.univ, K ^ 3 := Finset.sum_le_sum fun j _ => hcardT j
    _ = 4 * K ^ 3 := by simp

end Quartic8RestrictedTwo






namespace Quartic8RestrictedThree

open Quartic8Restricted Quartic8RestrictedTwo QuarticWindowResearch



set_option maxHeartbeats 4000000 in
theorem fiber_uniform_bound (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (h4 : P.coeff 4 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      ∀ x ∈ tuples A, ((fiber P A x).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨Cτ, hCτpos, hCτ⟩ := TauGrowth.tau_le_rpow (ε / 12) (by positivity)
  set Cp : ℕ := (12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs) ^ 4 with hCp
  set K : ℕ := 3 * (P.coeff 3).natAbs + 2 with hK
  have hCp_pos_nat : 0 < Cp := by
    have hpos4 : 0 < (P.coeff 4).natAbs := Int.natAbs_pos.mpr h4
    have : 0 < 12 * (P.coeff 4).natAbs + 3 * (P.coeff 3).natAbs := by omega
    exact pow_pos this 4
  have hCp_pos : (0 : ℝ) < (Cp : ℝ) := by exact_mod_cast hCp_pos_nat
  have hC1 : (0 : ℝ) < 8 * Cτ ^ 3 * (Cp : ℝ) ^ (ε / 4) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hCτpos 3)) (Real.rpow_pos_of_pos hCp_pos _)
  have hC2 : (0 : ℝ) ≤ 4 * (K : ℝ) ^ 3 := by positivity
  refine ⟨8 * Cτ ^ 3 * (Cp : ℝ) ^ (ε / 4) + 4 * (K : ℝ) ^ 3, by linarith, ?_⟩
  intro M A hM hA
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMε1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hM1) (le_of_lt hε)
  have hbase_nonneg : (0 : ℝ) ≤ (Cp : ℝ) * (M : ℝ) ^ 4 :=
    le_of_lt (mul_pos hCp_pos (pow_pos hMpos 4))
  intro x hx
  have hxmem : ∀ i, x i ∈ A := fun i => Fintype.mem_piFinset.mp hx i
  have hx1 : ∀ i, 1 ≤ x i := fun i => (Finset.mem_Icc.mp (hA (hxmem i))).1
  have hxM : ∀ i, x i ≤ M := fun i => (Finset.mem_Icc.mp (hA (hxmem i))).2
  by_cases hN : Nx P x = 0
  · -- zero product: bounded by the constant `4·K³`
    have hz := fiber_card_le_zero P hP h4 A M hA x hx hN
    have hz' : ((fiber P A x).card : ℝ) ≤ 4 * (K : ℝ) ^ 3 := by
      have hcast : ((fiber P A x).card : ℝ) ≤ ((4 * K ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [hK] using hz)
      have h4K : ((4 * K ^ 3 : ℕ) : ℝ) = 4 * (K : ℝ) ^ 3 := by push_cast; ring
      rw [h4K] at hcast
      exact hcast
    calc ((fiber P A x).card : ℝ) ≤ 4 * (K : ℝ) ^ 3 := hz'
      _ ≤ 4 * (K : ℝ) ^ 3 * (M : ℝ) ^ ε := by
          have := mul_le_mul_of_nonneg_left hMε1 hC2
          simpa using this
      _ ≤ (8 * Cτ ^ 3 * (Cp : ℝ) ^ (ε / 4) + 4 * (K : ℝ) ^ 3) * (M : ℝ) ^ ε := by
          have h1 : (0 : ℝ) ≤ 8 * Cτ ^ 3 * (Cp : ℝ) ^ (ε / 4) * (M : ℝ) ^ ε := by
            have := Real.rpow_pos_of_pos hCp_pos (ε / 4)
            have h2 := Real.rpow_pos_of_pos hMpos ε
            positivity
          nlinarith [h1]
  · -- nonzero product: divisor growth
    have hNpos : 1 ≤ (Nx P x).natAbs := by
      have hne : (Nx P x).natAbs ≠ 0 := fun h => hN (Int.natAbs_eq_zero.mp h)
      omega
    have hτ := hCτ (Nx P x).natAbs hNpos
    have hNz := Nx_natAbs_le P M hM1 x hx1 hxM
    have hNℝ : ((Nx P x).natAbs : ℝ) ≤ (Cp : ℝ) * (M : ℝ) ^ 4 := by
      have hcast : ((Nx P x).natAbs : ℝ) ≤ ((Cp * M ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [hCp] using hNz)
      have hnat : ((Cp * M ^ 4 : ℕ) : ℝ) = (Cp : ℝ) * (M : ℝ) ^ 4 := by push_cast; ring
      rw [hnat] at hcast
      exact hcast
    have hstep : (((Nx P x).natAbs : ℝ) ^ (ε / 12)) ^ 3 ≤ (Cp : ℝ) ^ (ε / 4) * (M : ℝ) ^ ε := by
      have hNnn : (0 : ℝ) ≤ ((Nx P x).natAbs : ℝ) := by positivity
      have h1 : ((Nx P x).natAbs : ℝ) ^ (ε / 12) ≤ ((Cp : ℝ) * (M : ℝ) ^ 4) ^ (ε / 12) :=
        Real.rpow_le_rpow hNnn hNℝ (by positivity)
      have h2 : (((Nx P x).natAbs : ℝ) ^ (ε / 12)) ^ 3 ≤
          (((Cp : ℝ) * (M : ℝ) ^ 4) ^ (ε / 12)) ^ 3 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hNnn _) h1 3
      have h3 : (((Cp : ℝ) * (M : ℝ) ^ 4) ^ (ε / 12)) ^ 3 =
          (Cp : ℝ) ^ (ε / 4) * (M : ℝ) ^ ε := by
        have h31 : (((Cp : ℝ) * (M : ℝ) ^ 4) ^ (ε / 12)) ^ 3 =
            ((Cp : ℝ) * (M : ℝ) ^ 4) ^ (ε / 4) := by
          rw [← Real.rpow_natCast (x := ((Cp : ℝ) * (M : ℝ) ^ 4) ^ (ε / 12)) (n := 3)]
          rw [← Real.rpow_mul hbase_nonneg]
          congr 1
          push_cast
          ring
        have h32 : ((Cp : ℝ) * (M : ℝ) ^ 4) ^ (ε / 4) =
            (Cp : ℝ) ^ (ε / 4) * (M : ℝ) ^ ε := by
          rw [Real.mul_rpow hCp_pos.le (pow_nonneg hMpos.le 4)]
          congr 1
          rw [← Real.rpow_natCast (x := (M : ℝ)) (n := 4)]
          rw [← Real.rpow_mul hMpos.le]
          congr 1
          push_cast
          ring
        rw [h31, h32]
      calc _ ≤ _ := h2
        _ = _ := h3
    have hτ3 : ((Nx P x).natAbs.divisors.card : ℝ) ^ 3 ≤
        Cτ ^ 3 * (Cp : ℝ) ^ (ε / 4) * (M : ℝ) ^ ε := by
      have hτ' : ((Nx P x).natAbs.divisors.card : ℝ) ≤
          Cτ * ((Nx P x).natAbs : ℝ) ^ (ε / 12) := hτ
      have hcube : ((Nx P x).natAbs.divisors.card : ℝ) ^ 3 ≤
          (Cτ * ((Nx P x).natAbs : ℝ) ^ (ε / 12)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hτ' 3
      calc ((Nx P x).natAbs.divisors.card : ℝ) ^ 3
          ≤ (Cτ * ((Nx P x).natAbs : ℝ) ^ (ε / 12)) ^ 3 := hcube
        _ = Cτ ^ 3 * (((Nx P x).natAbs : ℝ) ^ (ε / 12)) ^ 3 := by ring
        _ ≤ Cτ ^ 3 * ((Cp : ℝ) ^ (ε / 4) * (M : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = Cτ ^ 3 * (Cp : ℝ) ^ (ε / 4) * (M : ℝ) ^ ε := by ring
    have hfib := fiber_card_le_nonzero P hP h4 A x hx hN
    have hfibℝ : ((fiber P A x).card : ℝ) ≤
        8 * ((Nx P x).natAbs.divisors.card : ℝ) ^ 3 := by
      have hcast : ((fiber P A x).card : ℝ) ≤
          ((2 ^ 3 * (Nx P x).natAbs.divisors.card ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hfib
      have h8 : ((2 ^ 3 * (Nx P x).natAbs.divisors.card ^ 3 : ℕ) : ℝ) =
          8 * ((Nx P x).natAbs.divisors.card : ℝ) ^ 3 := by push_cast; ring
      rw [h8] at hcast
      exact hcast
    calc ((fiber P A x).card : ℝ) ≤ 8 * ((Nx P x).natAbs.divisors.card : ℝ) ^ 3 := hfibℝ
      _ ≤ 8 * (Cτ ^ 3 * (Cp : ℝ) ^ (ε / 4) * (M : ℝ) ^ ε) := by
          have := mul_le_mul_of_nonneg_left hτ3 (by norm_num : (0:ℝ) ≤ 8)
          linarith [this]
      _ = 8 * Cτ ^ 3 * (Cp : ℝ) ^ (ε / 4) * (M : ℝ) ^ ε := by ring
      _ ≤ (8 * Cτ ^ 3 * (Cp : ℝ) ^ (ε / 4) + 4 * (K : ℝ) ^ 3) * (M : ℝ) ^ ε := by
          have h1 : (0 : ℝ) ≤ 4 * (K : ℝ) ^ 3 * (M : ℝ) ^ ε := by positivity
          nlinarith [h1]


set_option maxHeartbeats 4000000 in
theorem restrictedCount_bound (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (h4 : P.coeff 4 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      (restrictedCount P A : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  obtain ⟨C, hCpos, hCbound⟩ := fiber_uniform_bound P hP h4 ε hε
  refine ⟨C, hCpos, ?_⟩
  intro M A hM hA
  have hsum := restrictedCount_le_sum_fiber P A
  have hcastsum : (restrictedCount P A : ℝ) ≤ ∑ x ∈ tuples A, ((fiber P A x).card : ℝ) := by
    have hc : ((restrictedCount P A : ℕ) : ℝ) ≤
        ((∑ x ∈ tuples A, (fiber P A x).card : ℕ) : ℝ) := by exact_mod_cast hsum
    simpa [Nat.cast_sum] using hc
  have hsum2 : ∑ x ∈ tuples A, ((fiber P A x).card : ℝ) ≤
      ∑ _x ∈ tuples A, C * (M : ℝ) ^ ε :=
    Finset.sum_le_sum (fun x hx => hCbound M A hM hA x hx)
  have hconst : ∑ _x ∈ tuples A, C * (M : ℝ) ^ ε =
      ((tuples A).card : ℝ) * (C * (M : ℝ) ^ ε) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((tuples A).card : ℝ) = (A.card : ℝ) ^ 4 := by
    rw [tuples, Fintype.card_piFinset, Finset.prod_const]
    simp
  calc (restrictedCount P A : ℝ)
      ≤ ∑ x ∈ tuples A, ((fiber P A x).card : ℝ) := hcastsum
    _ ≤ ∑ _x ∈ tuples A, C * (M : ℝ) ^ ε := hsum2
    _ = ((tuples A).card : ℝ) * (C * (M : ℝ) ^ ε) := hconst
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by rw [hcard]; ring

end Quartic8RestrictedThree




set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.QuarticEighthMomentRestricted
    (P : Polynomial ℤ) (hP : P.natDegree = 4) (h4 : P.coeff 4 ≠ 0)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      (Quartic8Restricted.restrictedCount P A : ℝ)
        ≤ C * (M : ℝ) ^ eps * (A.card : ℝ) ^ 4 :=
  Quartic8RestrictedThree.restrictedCount_bound P hP h4 eps heps
