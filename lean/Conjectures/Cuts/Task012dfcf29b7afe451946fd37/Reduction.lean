import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Conjectures.Cuts.Task012dfcf29b7afe451946fd37.Tail
import Conjectures.Cuts.Task012dfcf29b7afe451946fd37.Parity

namespace Conjectures.Cuts.Task012dfcf29b7afe451946fd37

private lemma sum_icc_eq_sum_range (q a n : ℕ) :
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.ModEq q k a),
      ArithmeticFunction.vonMangoldt k) =
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k := by
  apply Finset.sum_subset
  · intro k hk
    obtain ⟨hkn, hm⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hkn).2), hm⟩
  · intro k hk hmiss
    obtain ⟨hkn, hm⟩ := Finset.mem_filter.mp hk
    have hl := Finset.mem_range.mp hkn
    by_cases hz : k = 0
    · simp [hz]
    · exact (hmiss (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm⟩)).elim

-- Specialize the conclusion of GmUnsmoothPsiAp to natural arguments.
theorem reduce_to_finite_interval
    (gm : ∀ (x : ℝ) (q a : ℕ), 100 ≤ x → 3 ≤ q → Nat.Coprime a q →
      |(∑ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k => Nat.ModEq q k a),
        ArithmeticFunction.vonMangoldt k) - x / (q.totient : ℝ)| ≤
        Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
          Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)))
    (window : ∀ (q a n : ℕ), 31 ≤ q → q ≤ 105 → a < q → a.Coprime q →
      10 ^ 12 ≤ n → n < 2 ^ 51 →
      |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / q.totient| ≤ n / (11200 * Real.log n)) :
    ∀ (q a n : ℕ), 31 ≤ q → q ≤ 105 → a < q → a.Coprime q → 10 ^ 12 ≤ n →
      |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / q.totient| ≤ n / (11200 * Real.log n) := by
  intro q a n hq hQ ha hc hn
  by_cases hw : n < 2 ^ 51
  · exact window q a n hq hQ ha hc hn hw
  have ht : (2 : ℝ) ^ 51 ≤ (n : ℝ) := by exact_mod_cast (le_of_not_gt hw)
  have h := gm (n : ℝ) q a (by exact_mod_cast (show 100 ≤ n by omega)) (by omega) hc
  rw [Nat.floor_natCast, sum_icc_eq_sum_range] at h
  exact h.trans (Conjectures.Cuts.Task012dfcf29b7afe451946fd37Aux.scalarTail (by omega) hQ ht)

private lemma coprime_mod_left {a m : ℕ} (h : a.Coprime m) : (a % m).Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec m a, Nat.gcd_comm]
  exact h.gcd_eq_one

-- Full four-child reduction eliminating x3 ≥ 1.66e15 and all q ≡ 2 (mod 4) in [31, 105].
theorem reduce_all
    (gm : ∀ (x : ℝ) (q a : ℕ), (100 : ℝ) ≤ x → (3 : ℕ) ≤ q → a.Coprime q →
      |(∑ k ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => Nat.ModEq q k a),
        ArithmeticFunction.vonMangoldt k) - x / ↑q.totient| ≤
        Real.sqrt x * ((Real.log x) ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q))
    (odd_prime : ∀ (x1 x2 x3 : ℕ), (17 : ℕ) ≤ x1 → x1 ≤ (103 : ℕ) → Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x3 < (1660000000000000 : ℕ) →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((11200 : ℝ) * Real.log ↑x3) - (8 : ℝ))
    (odd_comp : ∀ (x1 x2 x3 : ℕ), (21 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x3 < (1660000000000000 : ℕ) →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((11200 : ℝ) * Real.log ↑x3) - (8 : ℝ))
    (div_four : ∀ (x1 x2 x3 : ℕ), (32 : ℕ) ≤ x1 → x1 ≤ (104 : ℕ) → (4 : ℕ) ∣ x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x3 < (1660000000000000 : ℕ) →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((11200 : ℝ) * Real.log ↑x3)) :
    ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((11200 : ℝ) * Real.log ↑x3) := by
  intro q a n hq31 hq105 ha hc hn
  by_cases hw : n < 1660000000000000
  · rcases Nat.even_or_odd q with hev | hodd
    · by_cases h4 : (4 : ℕ) ∣ q
      · obtain ⟨k, rfl⟩ := h4
        exact div_four (4 * k) a n (by omega) (by omega) ⟨k, rfl⟩ ha hc hn hw
      · obtain ⟨m, rfl⟩ := hev
        rcases Nat.even_or_odd m with hem | hom
        · obtain ⟨t, rfl⟩ := hem
          exact absurd (show (4 : ℕ) ∣ (t + t) + (t + t) by omega) h4
        · rw [show m + m = 2 * m from by omega] at hq31 hq105 hc ⊢
          have hm17 : 17 ≤ m := by rcases hom with ⟨t, rfl⟩; omega
          have hm51 : m ≤ 51 := by rcases hom with ⟨t, rfl⟩; omega
          have hm_pos : 0 < m := by omega
          have hcm : a.Coprime m := hc.of_dvd_right (dvd_mul_left m 2)
          have hcm_mod : (a % m).Coprime m := coprime_mod_left hcm
          by_cases hpm : Nat.Prime m
          · have hodd_b := odd_prime m (a % m) n hm17 (by omega) hpm
              (Nat.mod_lt a hm_pos) hcm_mod hn hw
            exact Conjectures.Cuts.Task012dfcf29b7afe451946fd37Parity.even_twice_odd_bound
              hm17 hom hc hw hodd_b
          · have hm21 : 21 ≤ m := by
              by_contra hlt
              have hcases : m = 17 ∨ m = 19 := by rcases hom with ⟨t, rfl⟩; omega
              rcases hcases with rfl | rfl
              · exact hpm (by decide : Nat.Prime 17)
              · exact hpm (by decide : Nat.Prime 19)
            have hodd_b := odd_comp m (a % m) n hm21 (by omega) hom hpm
              (Nat.mod_lt a hm_pos) hcm_mod hn hw
            exact Conjectures.Cuts.Task012dfcf29b7afe451946fd37Parity.even_twice_odd_bound
              hm17 hom hc hw hodd_b
    · by_cases hp : Nat.Prime q
      · have hq103 : q ≤ 103 := by
          by_contra hgt
          have hcases : q = 105 := by rcases hodd with ⟨t, rfl⟩; omega
          subst hcases
          exact (by decide : ¬Nat.Prime 105) hp
        have hb := odd_prime q a n (by omega) hq103 hp ha hc hn hw
        linarith only [hb]
      · have hb := odd_comp q a n (by omega) hq105 hodd hp ha hc hn hw
        linarith only [hb]
  · have ht : (1660000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_not_gt hw)
    have h := gm (n : ℝ) q a (by exact_mod_cast (show 100 ≤ n by omega)) (by omega) hc
    rw [Nat.floor_natCast, sum_icc_eq_sum_range] at h
    exact h.trans (Conjectures.Cuts.Task012dfcf29b7afe451946fd37Aux.scalarTail166 (by omega) hq105 ht)

end Conjectures.Cuts.Task012dfcf29b7afe451946fd37
