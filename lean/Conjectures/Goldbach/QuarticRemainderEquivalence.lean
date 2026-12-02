import Mathlib
import Conjectures.Cuts.Task26b9405310c4ec0b408157f6
import Conjectures.Goldbach.Type2MovingDiagonalMoment

/-!
Frozen remainder task is equivalent to the full target (separate artifact)

Kept outside the two proposed modules on purpose. Verified with the same
pinned toolchain.
-/

open Finset
open scoped BigOperators





open Finset
open scoped BigOperators

namespace Quartic8Equiv

open QuarticWindowResearch


set_option maxHeartbeats 4000000 in
def SP (P : Polynomial ℤ) : ℕ :=
  (P.coeff 1).natAbs + (P.coeff 2).natAbs + (P.coeff 3).natAbs + (P.coeff 4).natAbs + 1


set_option maxHeartbeats 4000000 in
def IsRemainder (P : Polynomial ℤ) (A : Finset ℕ) : Prop :=
  ¬ ∃ X H : ℕ, 32 * SP P * (H + 1) ^ 4 ≤ X ∧ A ⊆ Finset.Icc X (X + H)


set_option maxHeartbeats 4000000 in
theorem tuples_subset {A B : Finset ℕ} (hAB : A ⊆ B) :
    QuarticWindowResearch.tuples A ⊆ QuarticWindowResearch.tuples B := by
  intro f hf
  simp only [QuarticWindowResearch.tuples, Fintype.mem_piFinset] at hf ⊢
  exact fun i => hAB (hf i)


set_option maxHeartbeats 4000000 in
theorem collisionCount_mono (P : Polynomial ℤ) {A B : Finset ℕ} (hAB : A ⊆ B) :
    QuarticWindowResearch.collisionCount P A ≤ QuarticWindowResearch.collisionCount P B := by
  classical
  change ((((QuarticWindowResearch.tuples A).product (QuarticWindowResearch.tuples A)).filter
      (fun z => QuarticWindowResearch.value P z.1 = QuarticWindowResearch.value P z.2)).card) ≤
    ((((QuarticWindowResearch.tuples B).product (QuarticWindowResearch.tuples B)).filter
      (fun z => QuarticWindowResearch.value P z.1 = QuarticWindowResearch.value P z.2)).card)
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_filter] at hz
  rw [Finset.mem_filter]
  constructor
  · have hzp := Finset.mem_product.mp hz.1
    exact Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => hAB (Fintype.mem_piFinset.mp hzp.1 i)),
       Fintype.mem_piFinset.mpr (fun i => hAB (Fintype.mem_piFinset.mp hzp.2 i))⟩
  · exact hz.2


set_option maxHeartbeats 4000000 in
theorem eighthMoment_mono (P : Polynomial ℤ) {A B : Finset ℕ} (hAB : A ⊆ B) :
    QuarticWindowResearch.eighthMoment P A ≤ QuarticWindowResearch.eighthMoment P B := by
  rw [QuarticWindowResearch.eighthMoment_eq_collisionCount P A,
    QuarticWindowResearch.eighthMoment_eq_collisionCount P B]
  exact_mod_cast collisionCount_mono P hAB


set_option maxHeartbeats 4000000 in
theorem collisionCount_empty (P : Polynomial ℤ) :
    QuarticWindowResearch.collisionCount P ∅ = 0 := by
  classical
  unfold QuarticWindowResearch.collisionCount QuarticWindowResearch.tuples
  have hcard : (Fintype.piFinset (fun _ : Fin 4 => (∅ : Finset ℕ))).card = 0 := by
    rw [Fintype.card_piFinset]
    simp
  have hempty : (Fintype.piFinset (fun _ : Fin 4 => (∅ : Finset ℕ))) = ∅ :=
    Finset.card_eq_zero.mp hcard
  simp [hempty]


set_option maxHeartbeats 4000000 in
theorem eighthMoment_empty (P : Polynomial ℤ) :
    QuarticWindowResearch.eighthMoment P ∅ = 0 := by
  rw [QuarticWindowResearch.eighthMoment_eq_collisionCount, collisionCount_empty]
  norm_num


set_option maxHeartbeats 4000000 in
theorem isRemainder_union_one (P : Polynomial ℤ) (A : Finset ℕ) :
    IsRemainder P (A ∪ {1}) := by
  intro h
  obtain ⟨X, H, hcond, hsub⟩ := h
  have h1mem : (1 : ℕ) ∈ A ∪ {1} := Finset.mem_union_right _ (Finset.mem_singleton_self 1)
  have hX1 : X ≤ 1 := by
    have := hsub h1mem
    simp only [Finset.mem_Icc] at this
    exact this.1
  have hSpos : 1 ≤ SP P := by
    simp only [SP]
    omega
  have hpow : 1 ≤ (H + 1) ^ 4 := by
    have : 1 ≤ H + 1 := Nat.one_le_iff_ne_zero.mpr (by omega)
    exact Nat.one_le_pow 4 (H + 1) this
  have h32 : 32 ≤ 32 * SP P * (H + 1) ^ 4 := by
    have h1 : 32 ≤ 32 * SP P := Nat.mul_le_mul_left 32 hSpos
    have h2 : 32 * SP P ≤ 32 * SP P * (H + 1) ^ 4 :=
      Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one hpow)
    linarith
  have : 32 ≤ X := le_trans h32 hcond
  omega


set_option maxHeartbeats 4000000 in
theorem remainder_bound_implies_full (P : Polynomial ℤ)
    (ε : ℝ) (C : ℝ) (hC : 0 < C)
    (hrem : ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M → IsRemainder P A →
      QuarticWindowResearch.eighthMoment P A ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :
    ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      QuarticWindowResearch.eighthMoment P A ≤ 16 * C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  intro M hM A hA
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · subst hAe
    rw [eighthMoment_empty]
    have hMpos : (0 : ℝ) < (M : ℝ) ^ ε :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < M)) ε
    positivity
  · -- the enlarged support `B = A ∪ {1}`
    set B : Finset ℕ := A ∪ {1} with hB
    have hAB : A ⊆ B := Finset.subset_union_left
    have hBsub : B ⊆ Finset.Icc 1 M := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hA hx
      · rw [Finset.mem_singleton.mp hx]
        simp only [Finset.mem_Icc]
        exact ⟨le_refl 1, by omega⟩
    have hBcard : B.card ≤ 2 * A.card := by
      have h1 : B.card ≤ A.card + 1 := by
        calc B.card ≤ A.card + ({1} : Finset ℕ).card := Finset.card_union_le _ _
          _ = A.card + 1 := by simp
      have hA1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
      omega
    have hMpos : (0 : ℝ) < (M : ℝ) ^ ε :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < M)) ε
    calc QuarticWindowResearch.eighthMoment P A
        ≤ QuarticWindowResearch.eighthMoment P B := eighthMoment_mono P hAB
      _ ≤ C * (M : ℝ) ^ ε * (B.card : ℝ) ^ 4 := hrem M hM B hBsub (isRemainder_union_one P A)
      _ ≤ C * (M : ℝ) ^ ε * (2 * A.card : ℝ) ^ 4 := by
          have hCB : 0 ≤ C * (M : ℝ) ^ ε := by positivity
          have hpow : (B.card : ℝ) ^ 4 ≤ (2 * A.card : ℝ) ^ 4 := by
            have hBcard' : (B.card : ℝ) ≤ (2 * A.card : ℝ) := by exact_mod_cast hBcard
            have h2A : (0 : ℝ) ≤ (2 * A.card : ℝ) := by positivity
            exact pow_le_pow_left₀ (by positivity) hBcard' 4
          exact mul_le_mul_of_nonneg_left hpow hCB
      _ = 16 * C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by push_cast; ring


set_option maxHeartbeats 4000000 in
theorem full_bound_implies_remainder (P : Polynomial ℤ)
    (ε : ℝ) (C : ℝ)
    (hfull : ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      QuarticWindowResearch.eighthMoment P A ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :
    ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M → IsRemainder P A →
      QuarticWindowResearch.eighthMoment P A ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  intro M hM A hA _
  exact hfull M hM A hA

end Quartic8Equiv









