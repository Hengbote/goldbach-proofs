import Conjectures.Goldbach.AntZsqrt3HinzTotallyPositiveChen.Weight
import Mathlib.Data.Nat.Factorial.Basic

/- The additional pair correction cannot be removed just by discarding
   small prime divisors, repeated divisors and bounded norms. -/
namespace SqrtThreeChen

local instance : IsDomain O := domain
local instance : IsPrincipalIdealRing O := principal

private theorem negative_factor (x : O) :
    x.norm < 0 → ∃ p : O, Prime p ∧ p.norm < 0 ∧ p ∣ x := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ x hx =>
    have h := Zsqrtd.norm_eq_one_iff.mpr hx
    have hn := positive_of_mod_three x (by rw [h])
    omega
  | h₃ a p _ hp ih =>
    intro hn
    by_cases h : p.norm < 0
    · exact ⟨p, hp, h, dvd_mul_right _ _⟩
    rw [Zsqrtd.norm_mul] at hn
    have ha : a.norm < 0 := by
      by_contra! ha
      exact not_lt_of_ge (mul_nonneg (le_of_not_gt h) ha) hn
    obtain ⟨q, hq, hneg, hd⟩ := ih ha
    exact ⟨q, hq, hneg, dvd_mul_of_dvd_right hd _⟩

/-- A negative norm of the form 1 minus three times a factorial squared
    forces a negative-norm prime outside any fixed finite norm range. -/
theorem negative_prime_above (B : ℕ) :
    ∃ p : O, Prime p ∧ p.norm < 0 ∧ B < p.norm.natAbs := by
  let m : ℤ := B.factorial
  let x : O := ⟨1, m⟩
  have hm : 1 ≤ m := by
    unfold m
    exact_mod_cast (show 1 ≤ B.factorial from Nat.factorial_pos B)
  have hx : x.norm = 1 - 3 * m * m := by rw [Zsqrtd.norm_def]; simp [x]
  have hn : x.norm < 0 := by rw [hx]; nlinarith
  obtain ⟨p, hp, hneg, hd⟩ := negative_factor x hn
  refine ⟨p, hp, hneg, ?_⟩
  by_contra! hle
  have hm' : p.norm ∣ m := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr
    (Nat.dvd_factorial (Int.natAbs_pos.mpr hneg.ne) hle))
  have hdiv : p.norm ∣ x.norm := map_dvd Zsqrtd.normMonoidHom hd
  have hone := dvd_add hdiv (dvd_mul_of_dvd_right hm' (3 * m))
  rw [hx, sub_add_cancel] at hone
  exact hp.not_isUnit ((Zsqrtd.isUnit_iff_norm_isUnit p).mpr (isUnit_of_dvd_one hone))

private theorem orient {x : O} (hn : 0 < x.norm) : ∃ q : O, TP q ∧ prin q = prin x := by
  rcases lt_or_ge 0 x.re with h | h
  · exact ⟨x, ⟨h, hn⟩, rfl⟩
  have hr : x.re < 0 := by
    rw [Zsqrtd.norm_def] at hn
    nlinarith [sq_nonneg x.im]
  exact ⟨-x, ⟨by simpa using hr, by rwa [Zsqrtd.norm_neg]⟩, by simp [prin]⟩

/-- This obstructs a pointwise conversion of the ideal sieve output.
    It says nothing against the existence of other decompositions of z. -/
theorem arbitrarily_rough_wrong_pairs (Y : ℕ) :
    ∃ q : O, TP q ∧ Y ^ 2 < q.norm.natAbs ∧ Rough (Y + 1) (prin q) ∧
      Squarefree (prin q) ∧ WrongPair 0 (prin q) ∧ ¬ Good q := by
  obtain ⟨a, ha, hna, hya⟩ := negative_prime_above Y
  obtain ⟨b, hb, hnb, hab⟩ := negative_prime_above a.norm.natAbs
  obtain ⟨q, ht, he⟩ := orient (x := a * b) (by
    rw [Zsqrtd.norm_mul]; exact mul_pos_of_neg_of_neg hna hnb)
  rw [prin_mul] at he
  have hi := prin_prime.mpr ha
  have hj := prin_prime.mpr hb
  rw [← norm_prin] at hya
  rw [← norm_prin, ← norm_prin] at hab
  have hm : Ideal.absNorm (prin a) % 3 ≠ 1 := by
    rw [norm_prin]
    exact fun hc => (not_lt_of_ge hna.le) (positive_of_mod_three a hc)
  have hw : WrongPair 0 (prin q) := ⟨_, _, hi, hj, he, hab.le, hm, Nat.zero_le _⟩
  refine ⟨q, ht, ?_, ?_, ?_, hw, wrong_excludes_good ht hw⟩
  · rw [← norm_prin, he, map_mul, pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt hya (hya.trans hab)
  · intro I hI hd
    rw [he] at hd
    rcases hI.dvd_or_dvd hd with h | h
    · rw [associated_iff_eq.mp ((hI.dvd_prime_iff_associated hi).mp h)]
      exact hya
    · rw [associated_iff_eq.mp ((hI.dvd_prime_iff_associated hj).mp h)]
      exact hya.trans hab
  · rw [he, squarefree_mul_iff]
    refine ⟨hi.irreducible.isRelPrime_iff_not_dvd.mpr ?_, hi.squarefree, hj.squarefree⟩
    intro hd
    exact hab.ne (congrArg Ideal.absNorm (associated_iff_eq.mp ((hi.dvd_prime_iff_associated hj).mp hd)))

end SqrtThreeChen
