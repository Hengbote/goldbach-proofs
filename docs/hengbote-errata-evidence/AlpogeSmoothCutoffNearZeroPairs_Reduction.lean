import Mathlib

/-!
Exact reduction for the near-ordinate zero-pair task (no proof of the frozen target).

For one odd character write `f` for the truncated zero weight
(`f z = zeroTerm z` when `0 < |Im z| ≤ (log N)^4`, and `0` otherwise).
Under the absolute-convergence premise of the frozen statement this file proves

* `near + far = Clow`: the near pairs (ordinate difference at most one) and the far pairs
  add up to the truncated second moment of the zero sum;
* the frozen inequality `near ≤ D - 3/16` is equivalent to the lower bound
  `Clow - (D - 3/16) ≤ far` for the far pairs;
* the frozen inequality together with `far ≤ 1/32` gives `Clow ≤ D - 5/32`;
* `near = diagonal + offNear`, where the diagonal is the sum of the squared weights
  and `offNear` runs over distinct zeros with ordinate difference at most one.

So the only unknown in the frozen statement is the signed sum `offNear` over distinct
close zeros of one character, equivalently the far-pair lower bound.
-/

namespace NearZeroPairsReduction

noncomputable section

theorem energy_eq (a : ℂ) : (a * (starRingEnd ℂ) a).re = ‖a‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem summable_pair {ι : Type*} (f : ι → ℂ) (hf : Summable fun i => ‖f i‖) :
    Summable fun z : ι × ι => ‖f z.1 * (starRingEnd ℂ) (f z.2)‖ := by
  have hg : Summable fun i => ‖(starRingEnd ℂ) (f i)‖ := by
    simp only [Complex.norm_conj]
    exact hf
  exact Summable.mul_norm (f := f) (g := fun i => (starRingEnd ℂ) (f i)) hf hg

theorem summable_ite_pair {ι : Type*} (f : ι → ℂ) (hf : Summable fun i => ‖f i‖)
    (p : ι × ι → Prop) [DecidablePred p] :
    Summable fun z : ι × ι => if p z then f z.1 * (starRingEnd ℂ) (f z.2) else 0 := by
  refine Summable.of_norm_bounded (summable_pair f hf) (fun z => ?_)
  by_cases h : p z
  · simp [h]
  · simp only [h, ↓reduceIte, norm_zero]
    exact norm_nonneg _

/-- A Boolean test splits the double sum of an absolutely summable family into two parts. -/
theorem tsum_bool_split {ι : Type*} (f : ι → ℂ) (hf : Summable fun i => ‖f i‖)
    (b : ι × ι → Bool) :
    (∑' z : ι × ι, if (b z == true) then f z.1 * (starRingEnd ℂ) (f z.2) else 0) +
      (∑' z : ι × ι, if (b z == false) then f z.1 * (starRingEnd ℂ) (f z.2) else 0) =
      (∑' i, f i) * (starRingEnd ℂ) (∑' i, f i) := by
  have hg : Summable fun i => ‖(starRingEnd ℂ) (f i)‖ := by
    simp only [Complex.norm_conj]
    exact hf
  have h1 := summable_ite_pair f hf (fun z => (b z == true) = true)
  have h2 := summable_ite_pair f hf (fun z => (b z == false) = true)
  rw [← h1.tsum_add h2, Complex.conj_tsum,
    tsum_mul_tsum_of_summable_norm (f := f) (g := fun i => (starRingEnd ℂ) (f i)) hf hg]
  refine tsum_congr fun z => ?_
  cases b z <;> simp

/-- The near part is the diagonal energy plus the pairs of distinct close indices. -/
theorem tsum_near_split {ι : Type*} (f : ι → ℂ) (hf : Summable fun i => ‖f i‖)
    (P : ι × ι → Prop) [DecidablePred P] [DecidableEq ι] (hP : ∀ i, P (i, i)) :
    (∑' z : ι × ι, if (decide (P z) == true) then f z.1 * (starRingEnd ℂ) (f z.2) else 0).re =
      (∑' i, ‖f i‖ ^ 2) +
        (∑' z : ι × ι, if z.1 ≠ z.2 ∧ P z then f z.1 * (starRingEnd ℂ) (f z.2) else 0).re := by
  have hd := summable_ite_pair f hf (fun z => z.1 = z.2)
  have ho := summable_ite_pair f hf (fun z => z.1 ≠ z.2 ∧ P z)
  have hpt : ∀ z : ι × ι,
      (if (decide (P z) == true) then f z.1 * (starRingEnd ℂ) (f z.2) else 0) =
        (if z.1 = z.2 then f z.1 * (starRingEnd ℂ) (f z.2) else 0) +
          (if z.1 ≠ z.2 ∧ P z then f z.1 * (starRingEnd ℂ) (f z.2) else 0) := by
    rintro ⟨a, c⟩
    by_cases h1 : a = c
    · subst h1
      simp [hP a]
    · by_cases h2 : P (a, c) <;> simp [h1, h2]
  rw [tsum_congr hpt, hd.tsum_add ho, Complex.add_re]
  congr 1
  have hinj : Function.Injective (fun i : ι => (i, i)) := fun a c h => (Prod.mk.inj h).1
  have hsupp : Function.support
      (fun z : ι × ι => if z.1 = z.2 then f z.1 * (starRingEnd ℂ) (f z.2) else 0) ⊆
      Set.range (fun i : ι => (i, i)) := by
    rintro ⟨a, c⟩ hz
    by_cases h1 : a = c
    · exact ⟨a, by rw [h1]⟩
    · exact absurd (by simp [h1]) hz
  have hdiag := hinj.tsum_eq hsupp
  simp only [↓reduceIte] at hdiag
  rw [← hdiag, Complex.re_tsum]
  · exact tsum_congr fun i => energy_eq (f i)
  · have := (summable_pair f hf).of_norm.comp_injective hinj
    exact this

def window (u : ℝ) : ℝ :=
  Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))

abbrev Zeros {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Type :=
  {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}

def zeroTerm (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) : ℂ :=
  (analyticOrderNatAt χ.LFunction z : ℂ) * (N : ℂ)^(Complex.I * (z.im : ℂ)) *
    (∫ u in Set.Icc (3/8 : ℝ) (5/8),
      (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))

/-- The truncated zero weight of the frozen statement. -/
def lowTerm (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : Zeros χ) : ℂ :=
  if z.val.im ≠ 0 ∧ |z.val.im| ≤ (Real.log N)^4 then zeroTerm N χ z.val else 0

def lowSum (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑' z : Zeros χ, lowTerm N χ z

def pairSum (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (near : Bool) : ℂ :=
  ∑' z : Zeros χ × Zeros χ,
    if (decide (|z.1.val.im-z.2.val.im| ≤ 1) == near) then
      lowTerm N χ z.1 * (starRingEnd ℂ) (lowTerm N χ z.2) else 0

def offNearSum (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑' z : Zeros χ × Zeros χ,
    if z.1 ≠ z.2 ∧ |z.1.val.im-z.2.val.im| ≤ 1 then
      lowTerm N χ z.1 * (starRingEnd ℂ) (lowTerm N χ z.2) else 0

theorem lowTerm_summable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (h : Summable fun z : Zeros χ => ‖zeroTerm N χ z.val‖) :
    Summable fun z : Zeros χ => ‖lowTerm N χ z‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) h
  unfold lowTerm
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem pairSum_add {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (h : Summable fun z : Zeros χ => ‖zeroTerm N χ z.val‖) :
    (pairSum N χ true).re + (pairSum N χ false).re = ‖lowSum N χ‖ ^ 2 := by
  rw [← Complex.add_re, ← energy_eq]
  congr 1
  exact tsum_bool_split (lowTerm N χ) (lowTerm_summable h)
    (fun z => decide (|z.1.val.im-z.2.val.im| ≤ 1))

theorem pairSum_true {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (h : Summable fun z : Zeros χ => ‖zeroTerm N χ z.val‖) :
    (pairSum N χ true).re = (∑' z : Zeros χ, ‖lowTerm N χ z‖ ^ 2) + (offNearSum N χ).re :=
  tsum_near_split (lowTerm N χ) (lowTerm_summable h)
    (fun z => |z.1.val.im-z.2.val.im| ≤ 1) (fun i => by simp)

theorem scaled_sum_add {α : Type*} [Fintype α] (c : ℝ) (p : α → Prop) [DecidablePred p]
    (a b d : α → ℝ) (h : ∀ x, p x → a x + b x = d x) :
    c * (∑ x, if p x then a x else 0) + c * (∑ x, if p x then b x else 0) =
      c * (∑ x, if p x then d x else 0) := by
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x
  · simp only [hx, ↓reduceIte]
    exact h x hx
  · simp only [hx, ↓reduceIte, add_zero]

/-- The reduction, in the vocabulary of the frozen statement. No size, parity or
Riemann-hypothesis premise is needed: only the absolute convergence premise. -/
theorem main : (
by
  classical
  exact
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
    ∀ N : ℕ,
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
        let D : ℝ := (1/(N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
          if n.Coprime N then (ArithmeticFunction.vonMangoldt n)^2 * (window ((n : ℝ)/N))^2 else 0
        let Clow : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then ‖lowSum χ‖^2 else 0
        let diagonal : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            ∑' z : zeroSet N χ,
              ‖(if z.val.im ≠ 0 ∧ |z.val.im| ≤ T then zeroTerm N χ z.val else 0 : ℂ)‖^2
          else 0
        let offNear : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            let f := fun z : zeroSet N χ =>
              if z.val.im ≠ 0 ∧ |z.val.im| ≤ T then zeroTerm N χ z.val else 0
            (∑' z : zeroSet N χ × zeroSet N χ,
              if z.1 ≠ z.2 ∧ |z.1.val.im-z.2.val.im| ≤ 1 then
                f z.1 * (starRingEnd ℂ) (f z.2) else 0).re
          else 0
        converges →
          (pairs true + pairs false = Clow) ∧
          (pairs true ≤ D - 3/16 ↔ Clow - (D - 3/16) ≤ pairs false) ∧
          (pairs true ≤ D - 3/16 → pairs false ≤ 1/32 → Clow ≤ D - 5/32) ∧
          (pairs true = diagonal + offNear)
) := by
  classical
  intro window zeroTerm zeroSet N inst converges T lowSum pairs D Clow diagonal offNear hconv
  have hE : pairs true + pairs false = Clow :=
    scaled_sum_add (2/(N.totient : ℝ)) (fun χ : DirichletCharacter ℂ N => χ (-1 : ZMod N) = -1)
      (fun χ => (NearZeroPairsReduction.pairSum N χ true).re)
      (fun χ => (NearZeroPairsReduction.pairSum N χ false).re)
      (fun χ => ‖NearZeroPairsReduction.lowSum N χ‖ ^ 2)
      (fun χ ho => pairSum_add (hconv χ ho))
  have hD : diagonal + offNear = pairs true :=
    scaled_sum_add (2/(N.totient : ℝ)) (fun χ : DirichletCharacter ℂ N => χ (-1 : ZMod N) = -1)
      (fun χ => ∑' z : NearZeroPairsReduction.Zeros χ, ‖NearZeroPairsReduction.lowTerm N χ z‖ ^ 2)
      (fun χ => (NearZeroPairsReduction.offNearSum N χ).re)
      (fun χ => (NearZeroPairsReduction.pairSum N χ true).re)
      (fun χ ho => (pairSum_true (hconv χ ho)).symm)
  refine ⟨hE, ⟨fun h => by linarith, fun h => by linarith⟩, fun h1 h2 => by linarith, hD.symm⟩

end

end NearZeroPairsReduction
