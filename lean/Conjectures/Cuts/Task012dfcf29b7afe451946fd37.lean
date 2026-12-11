import Conjectures.Cuts.Task012dfcf29b7afe451946fd37.Reduction

theorem Conjectures.Cuts.Task012dfcf29b7afe451946fd37 :
    (∀ (x : ℝ) (q a : ℕ), (100 : ℝ) ≤ x → (3 : ℕ) ≤ q → a.Coprime q →
      |(∑ k ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => Nat.ModEq q k a),
        ArithmeticFunction.vonMangoldt k) - x / ↑q.totient| ≤
        Real.sqrt x * ((Real.log x) ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q)) →
    (∀ (x1 x2 x3 : ℕ), (17 : ℕ) ≤ x1 → x1 ≤ (103 : ℕ) → Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x3 < (1660000000000000 : ℕ) →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((11200 : ℝ) * Real.log ↑x3) - (8 : ℝ)) →
    (∀ (x1 x2 x3 : ℕ), (21 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x3 < (1660000000000000 : ℕ) →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((11200 : ℝ) * Real.log ↑x3) - (8 : ℝ)) →
    (∀ (x1 x2 x3 : ℕ), (32 : ℕ) ≤ x1 → x1 ≤ (104 : ℕ) → (4 : ℕ) ∣ x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x3 < (1660000000000000 : ℕ) →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((11200 : ℝ) * Real.log ↑x3)) →
    (∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((11200 : ℝ) * Real.log ↑x3)) :=
  Conjectures.Cuts.Task012dfcf29b7afe451946fd37.reduce_all
