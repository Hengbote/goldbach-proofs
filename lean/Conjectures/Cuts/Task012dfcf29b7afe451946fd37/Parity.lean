import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

namespace Conjectures.Cuts.Task012dfcf29b7afe451946fd37Parity

open ArithmeticFunction Finset

private lemma mod_two_of_odd {n : ℕ} (h : Odd n) : n % 2 = 1 := by
  rcases h with ⟨r, rfl⟩
  omega

private lemma mod_two_of_even {n : ℕ} (h : Even n) : n % 2 = 0 := by
  rcases h with ⟨r, rfl⟩
  omega

private lemma not_even_of_mod_one {n : ℕ} (h : n % 2 = 1) : ¬ Even n := by
  intro he
  rw [mod_two_of_even he] at h
  omega

private lemma odd_of_not_even {n : ℕ} (h : ¬ Even n) : Odd n := by
  rcases Nat.even_or_odd n with he | ho
  · exact absurd he h
  · exact ho

private lemma not_even_of_coprime_even {a q : ℕ} (hq : Even q) (h : a.Coprime q) : ¬ Even a := by
  intro ha
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hq
  have h2 : (2 : ℕ) ∣ 1 := by
    rw [← h.gcd_eq_one]
    exact Nat.dvd_gcd (by omega) (by omega)
  norm_num at h2

private lemma no_close_pow {m a k k' : ℕ} (hcop : a.Coprime m) (hm : 17 ≤ m)
    (hk : 2 ^ k % m = a % m) (hk' : 2 ^ k' % m = a % m) (hlt : k < k')
    (hdiv : k / 5 = k' / 5) : False := by
  let d : ℕ := k' - k
  have hd_lo : 1 ≤ d := by omega
  have hd_hi : d ≤ 4 := by omega
  have hkd : k + d = k' := by omega
  have hpm : 2 ^ k' % m = 2 ^ k % m := hk'.trans hk.symm
  have hmul : 2 ^ k * (2 ^ d - 1) = 2 ^ k' - 2 ^ k := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hkd]
  have h0 : (2 ^ k' - 2 ^ k) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq hpm
  rw [← hmul] at h0
  have hdvd : m ∣ 2 ^ k * (2 ^ d - 1) := Nat.dvd_iff_mod_eq_zero.mpr h0
  have hcop2 : (2 ^ k).Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec m (2 ^ k), hk,
      ← Nat.gcd_rec m a, Nat.gcd_comm]
    exact hcop.gcd_eq_one
  have hm_dvd : m ∣ 2 ^ d - 1 := hcop2.symm.dvd_of_dvd_mul_left hdvd
  have h2d_lo : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd_lo
  have h2d_hi : 2 ^ d ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hd_hi
  have hpos : 0 < 2 ^ d - 1 := by omega
  have hle : m ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos hm_dvd
  omega

private lemma count_pow_le_eleven (m a : ℕ) (hcop : a.Coprime m) (hm : 17 ≤ m) :
    ((Finset.range 51).filter (fun k => 2 ^ k % m = a % m)).card ≤ 11 := by
  classical
  let S := (Finset.range 51).filter (fun k => 2 ^ k % m = a % m)
  have hinj : Set.InjOn (fun k => k / 5) S := by
    intro k hk k' hk' hq
    have hk1 := Finset.mem_coe.mp hk
    have hk1' := Finset.mem_coe.mp hk'
    have hmod_k := (Finset.mem_filter.mp hk1).2
    have hmod_k' := (Finset.mem_filter.mp hk1').2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact no_close_pow hcop hm hmod_k hmod_k' hlt hq
    · exact no_close_pow hcop hm hmod_k' hmod_k hgt hq.symm
  have himg : ∀ y ∈ Finset.image (fun k => k / 5) S, y ∈ Finset.range 11 := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hklt : k < 51 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    simp only [Finset.mem_range]
    omega
  calc S.card
      = (Finset.image (fun k => k / 5) S).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range 11).card := Finset.card_le_card himg
    _ = 11 := by simp

private lemma power_sum_le_eight (m a x : ℕ) (hcop : a.Coprime m) (hm : 17 ≤ m)
    (hx : x < 1660000000000000) :
    (∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0) ≤
      (8 : ℝ) := by
  classical
  have h51 : (1660000000000000 : ℕ) < (2 : ℕ) ^ (51 : ℕ) := by decide
  have key : ∀ n ∈ Finset.range (x + 1),
      (if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0) ≤
        ∑ k ∈ Finset.range 51, if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0 := by
    intro n hn
    by_cases hc : n % m = a % m ∧ Even n
    · rw [ite_eq_left hc]
      by_cases h0 : vonMangoldt n = 0
      · rw [h0]
        positivity
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, not_not] at h0
        obtain ⟨p, k, hp, hk0, rfl⟩ := h0
        have hp2 : p = 2 := by
          rcases Nat.Prime.eq_two_or_odd (Nat.prime_iff.mpr hp) with h2 | h2
          · exact h2
          · exact absurd hc.2 (not_even_of_mod_one (by rw [Nat.pow_mod, h2]; norm_num))
        subst hp2
        have hk51 : k < 51 := by
          by_contra hk
          have hkx : (2 : ℕ) ^ k ≤ x := by
            have h5 := Finset.mem_range.mp hn
            omega
          have hle : (2 : ℕ) ^ (51 : ℕ) ≤ (2 : ℕ) ^ k :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hlog : (vonMangoldt ((2 : ℕ) ^ k) : ℝ) = Real.log 2 := by
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk0.ne',
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
          norm_num
        have hcond : (2 : ℕ) ^ k % m = a % m := hc.1
        rw [hlog, Finset.sum_eq_single k]
        · simp [hcond]
        · intro b _ hb
          rcases lt_or_gt_of_ne hb with h1 | h1
          · have hlt := Nat.pow_lt_pow_right (by omega : 1 < (2 : ℕ)) h1
            simp [Ne.symm (ne_of_lt hlt)]
          · have hlt := Nat.pow_lt_pow_right (by omega : 1 < (2 : ℕ)) h1
            simp [ne_of_lt hlt]
        · intro h
          exact absurd (Finset.mem_range.mpr hk51) h
    · rw [ite_eq_right hc]
      apply Finset.sum_nonneg
      intro k _
      positivity
  have hsum : (∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0) ≤
      11 * Real.log 2 := by
    calc (∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0)
        ≤ ∑ n ∈ Finset.range (x + 1),
            ∑ k ∈ Finset.range 51, if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0 :=
          Finset.sum_le_sum key
      _ = ∑ k ∈ Finset.range 51,
            ∑ n ∈ Finset.range (x + 1), if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range 51, if 2 ^ k % m = a % m then Real.log 2 else 0 := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hc : 2 ^ k % m = a % m
          · by_cases hin : 2 ^ k ∈ Finset.range (x + 1)
            · rw [Finset.sum_eq_single (2 ^ k)]
              · simp
              · intro b _ hb
                rw [ite_eq_right (fun h => hb h.1)]
              · intro h
                exact absurd hin h
            · have hz : (∑ n ∈ Finset.range (x + 1),
                  if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0) = 0 :=
                Finset.sum_eq_zero fun n hn =>
                  ite_eq_right (fun h => hin (by rw [h.1] at hn; exact hn))
              rw [hz, ite_eq_left hc]
              positivity
          · have hz : (∑ n ∈ Finset.range (x + 1),
                if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0) = 0 :=
              Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hc h.2)
            rw [hz, ite_eq_right hc]
      _ = ((Finset.range 51).filter (fun k => 2 ^ k % m = a % m)).card • Real.log 2 := by
          rw [← Finset.sum_filter, Finset.sum_const]
      _ ≤ (11 : ℕ) • Real.log 2 := by
          have hc11 := count_pow_le_eleven m a hcop hm
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc11) (Real.log_nonneg (by norm_num))
      _ = 11 * Real.log 2 := by simp
  linarith only [hsum, Real.log_two_lt_d9]

private lemma mod_two_eq_zero_of_add {u d : ℕ} (h : (u + d) % 2 = u % 2) : d % 2 = 0 := by
  have h1 : (u + d) % 2 = (u % 2 + d % 2) % 2 := Nat.add_mod u d 2
  have h2 : d % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : u % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

private lemma exists_two_mul_of_even_mod {d : ℕ} (h : d % 2 = 0) : ∃ t, d = 2 * t :=
  ⟨d / 2, by omega⟩

private lemma mod_two_mul_of_odd {m n a : ℕ} (hmodd : Odd m) (hn : Odd n) (ha : Odd a)
    (hnm : n % m = a % m) : n % (2 * m) = a % (2 * m) := by
  have hm1 : m % 2 = 1 := mod_two_of_odd hmodd
  have F1 : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have F2 : m * (a / m) + a % m = a := Nat.div_add_mod a m
  have hn2 : (m * (n / m) + n % m) % 2 = 1 := by rw [F1]; exact mod_two_of_odd hn
  have ha2 : (m * (a / m) + a % m) % 2 = 1 := by rw [F2]; exact mod_two_of_odd ha
  rw [Nat.add_mod, Nat.mul_mod] at hn2 ha2
  rw [← hnm, hm1, one_mul] at ha2
  rw [hm1, one_mul] at hn2
  have hq2 : (n / m) % 2 = (a / m) % 2 := by
    have h1 : (n / m) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : (a / m) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h3 : (n % m) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  rcases le_total (n / m) (a / m) with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hd2 : d % 2 = 0 :=
      mod_two_eq_zero_of_add (u := n / m) (d := d) (by rw [← hd]; exact hq2.symm)
    obtain ⟨t, ht2⟩ := exists_two_mul_of_even_mod hd2
    have ha3 : a = n + t * (2 * m) := by
      rw [← F2, hd, ht2, ← hnm]
      calc m * (n / m + 2 * t) + n % m = m * (n / m) + n % m + t * (2 * m) := by ring
        _ = n + t * (2 * m) := by rw [F1]
    rw [ha3, Nat.add_mul_mod_self_right]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hd2 : d % 2 = 0 :=
      mod_two_eq_zero_of_add (u := a / m) (d := d) (by rw [← hd]; exact hq2)
    obtain ⟨t, ht2⟩ := exists_two_mul_of_even_mod hd2
    have hn3 : n = a + t * (2 * m) := by
      rw [← F1, hd, ht2, hnm]
      calc m * (a / m + 2 * t) + a % m = m * (a / m) + a % m + t * (2 * m) := by ring
        _ = a + t * (2 * m) := by rw [F2]
    rw [hn3, Nat.add_mul_mod_self_right]

private lemma split_odd_part (m a x : ℕ) (hna : ¬ Even a) (hmodd : Odd m) :
    (∑ n ∈ Finset.range (x + 1), if n % m = a % m then (vonMangoldt n : ℝ) else 0) =
      (∑ n ∈ Finset.range (x + 1), if n % (2 * m) = a % (2 * m) then (vonMangoldt n : ℝ) else 0) +
        (∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0) := by
  have ha1 : a % 2 = 1 := mod_two_of_odd (odd_of_not_even hna)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hc2 : n % (2 * m) = a % (2 * m)
  · have h1 : n % m = a % m := by
      have hn' : n % (2 * m) % m = n % m := Nat.mod_mod_of_dvd n (dvd_mul_left m 2)
      have ha' : a % (2 * m) % m = a % m := Nat.mod_mod_of_dvd a (dvd_mul_left m 2)
      rw [← hn', hc2, ← ha']
    have h2 : n % 2 = a % 2 := by
      have hn' : n % (2 * m) % 2 = n % 2 := Nat.mod_mod_of_dvd n (by omega : 2 ∣ 2 * m)
      have ha' : a % (2 * m) % 2 = a % 2 := Nat.mod_mod_of_dvd a (by omega : 2 ∣ 2 * m)
      rw [← hn', hc2, ← ha']
    have hodd : ¬ Even n := not_even_of_mod_one (by rw [h2, ha1])
    simp [hc2, h1, hodd]
  · by_cases hme : n % m = a % m
    · by_cases hen : Even n
      · simp [hc2, hme, hen]
      · exfalso
        exact hc2 (mod_two_mul_of_odd hmodd (odd_of_not_even hen) (odd_of_not_even hna) hme)
    · simp [hc2, hme]

theorem even_twice_odd_bound {m a x : ℕ} {B : ℝ}
    (hm17 : 17 ≤ m) (hmodd : Odd m) (hc0 : a.Coprime (2 * m))
    (hx : x < 1660000000000000)
    (hoddmod : |∑ n ∈ Finset.range (x + 1) with n % m = (a % m) % m,
        (vonMangoldt n : ℝ) - (x : ℝ) / (m.totient : ℝ)| ≤ B - 8) :
    |∑ n ∈ Finset.range (x + 1) with n % (2 * m) = a % (2 * m),
        (vonMangoldt n : ℝ) - (x : ℝ) / ((2 * m).totient : ℝ)| ≤ B := by
  have hna : ¬ Even a := not_even_of_coprime_even ⟨m, by ring⟩ hc0
  have hcm : a.Coprime m := hc0.of_dvd_right (dvd_mul_left m 2)
  have hphi : (2 * m).totient = m.totient := Nat.totient_two_mul_of_odd hmodd
  have hps := power_sum_le_eight m a x hcm hm17 hx
  have hps0 : 0 ≤ ∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split <;> simp
  have hsplit := split_odd_part m a x hna hmodd
  have hS : (∑ n ∈ Finset.range (x + 1), if n % (2 * m) = a % (2 * m) then (vonMangoldt n : ℝ) else 0) =
      (∑ n ∈ Finset.range (x + 1), if n % m = a % m then (vonMangoldt n : ℝ) else 0) -
        (∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0) := by
    rw [hsplit]
    ring
  have hmod_clean : |∑ n ∈ Finset.range (x + 1) with n % m = a % m,
      (vonMangoldt n : ℝ) - (x : ℝ) / (m.totient : ℝ)| ≤ B - 8 := by
    simpa only [Nat.mod_mod] using hoddmod
  rw [Finset.sum_filter] at hmod_clean ⊢
  rw [hS, hphi]
  have habs := abs_le.mp hmod_clean
  rw [abs_le]
  constructor <;> linarith only [habs.1, habs.2, hps, hps0]

end Conjectures.Cuts.Task012dfcf29b7afe451946fd37Parity

end
