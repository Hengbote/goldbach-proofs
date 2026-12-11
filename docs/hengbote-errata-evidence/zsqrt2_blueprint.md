# Zsqrt2ChenType blueprint: Hinz–Chen over ℚ(√2)

Campaign: `L-goldbach-zsqrt2-chen-type` (2,202 pt). Entry: `Conjectures/Goldbach/Zsqrt2ChenType.lean`.
Author: External Campaign #1 (Track A), worktree `D:\math\goldbach-claude-1\lean` @ `762c8e697`.
Toolchain: Lean `v4.36.0`, pinned Mathlib.

---

## 0. Two blockers the director needs to see first

### 0.1 The statement in the brief does not parse

The brief's statement begins `(by` + newline + `by` + newline + `classical`. Lean rejects it:

```
<stdin>:3:19: error: unexpected token 'by'; expected ')', ',' or ':'
```

With a **single** `by`, it elaborates to

```
∃ N, ∀ (z : ℤ√2), 0 < z.re ∧ 0 < z.norm → ↑N ≤ z.norm → (∃ w, z = ⟨0,1⟩ * w) →
  ∃ p q, Prime p ∧ (IsUnit q ∨ ∃ a b, Prime a ∧ Prime b ∧ q = a * b) ∧ z = p + q
```

(I checked this with `lake env lean --stdin`.) The catalogue text should be confirmed before anyone writes the entry file. The doubled `by` is probably a transcription slip.

### 0.2 Porting Hinz–Chen does NOT prove this statement (mathematical gap)

* **What Hinz/Chen gives.** The Q(√5) result `AntQgold5HinzObstructionFreeChen` gives `z = p + q` with `p` prime and
  **`Prime q ∨ q = a * b`** (with total positivity). A port to ℚ(√2) gives the same conclusion.
* **What the frozen statement asks for.** It requires **`IsUnit q ∨ q = a * b`**. The case "`q` is prime" is **not allowed**.
  Positivity is *not* required, which is weaker than Hinz, but that does not help with this case.
* **Why the gap is real.** Chen's weighted sieve gives a lower bound only for `#{p : z − p ∈ P₁ ∪ P₂}`. To force
  exactly two prime factors you need either
  1. an *exact-E₂ Chen theorem*, `#{p : z − p = π₁π₂} > 0`. This needs the lower bound to beat the
     prime-pair upper bound, which it does not (Chen ≈ 0.67·𝔖X/log²X vs. Goldbach upper ≈ 4·𝔖X/log²X).
     It is blocked by the parity barrier and is open even over ℤ. Or
  2. primes of the form `z − ε` for a unit `ε` (the `IsUnit q` branch). These are exponentially sparse
     and the question is open, like Mersenne primes.
* **Tricks I tried and ruled out.**
  * Use rational primes (inert `p ≡ ±3 mod 8` are prime; split `p ≡ ±1 mod 8`, `2 = √2·√2` and `2ε` are E₂).
  * Use `q = √2·b`. This forces `p ~ √2`, which brings back primes in `w − units`.
  * Use `p = ε·s`, `q = η·r` with rational primes. The unit pairs give a rigid linear system, i.e. primality of
    linear-recurrence values.
  * Use a fixed prime factor `q = ℓ·b`. This is a binary problem and hits parity again.
  None of these escape the gap.
* **Consequence.** The 99-module port will deliver
  `Zsqrt2HinzChen : ∃ N, ∀ z TP, √2 ∣ z, N ≤ N(z) → ∃ p q, Prime p ∧ (Prime q ∨ E₂ q) ∧ z = p + q`
  (with `p, q` totally positive). It does **not** close `Zsqrt2ChenType` as frozen. COMPLETE_PROOF on the frozen
  text needs a new idea beyond the literature, or a corrected statement (`IsUnit q` → `Prime q`). I recommend the
  director **raise a statement-erratum query** before spending the 18:24 cannon wave on the final bridge. The Track A/B
  infrastructure is useful either way, e.g. for a corrected target or for `L-goldbach-zsqrt2-totally-positive-ternary`.

---

## 1. Source survey

| Source | Size | Use |
|---|---|---|
| `AntQgold5HinzObstructionFreeChen.lean` + `Part000..Part094` (+`014A..D`) | 99 modules, 54,918 lines, 0 sorry, Apache-2.0 notices | **Port base.** Unconditional Hinz weighted sieve over `QuadraticAlgebra ℤ 1 1` |
| `Zsqrt2BinaryParityObstruction`, `Zsqrt2PrimeNormCriterion`, `Zsqrt2InertPrime`, `Zsqrt2TotallyPositive*`, … | 12 small files | Ideas re-proved locally in Track A (no import, so they add 0 to the closure count) |
| `ResearchSupport/GRHSource/Main.lean` | wrapper over `ResearchSupport.GRHSource.New` (claims RH/GRH for **Dirichlet** L over ℚ) | **Do not use.** (a) It is ResearchSupport, not a vetted Conjectures closure. (b) It is over ℚ, while ℚ(√2) needs Hecke/ray-class L-functions. (c) Hinz needs only an unconditional Bombieri–Vinogradov-type mean value, which the Part0xx tree already proves. |

**Decision:** port the unconditional Part tree. The port type is `QZ2 := QuadraticAlgebra ℤ 2 0`, because the source uses the
`QuadraticAlgebra` API everywhere (`norm_def`, `re_mul`, `algEquivIntegralClosure`, `Algebra.norm_quadraticAlgebra_apply`).
Transfer to `Zsqrtd 2` happens only at the very end, via `Zsqrt2Chen.toQA : Zsqrtd 2 ≃+* QZ2` (Track A, done).
The external `Conjectures.*` closure is then **0** outside `Zsqrt2ChenType/`.

---

## 2. Substitution dictionary (Q(√5) → Q(√2))

| Golden (`GZ = QuadraticAlgebra ℤ 1 1`) | ℚ(√2) (`QZ2 = QuadraticAlgebra ℤ 2 0`) |
|---|---|
| `ω² = 1 + ω`, discriminant 5 | `ω² = 2`, discriminant **8** (fundamental: `8 = 4·2`, `2 ≡ 2 mod 4`) |
| trace `tr z = 2re + im`; TP ⇔ `0<2re+im ∧ 0<N` | trace `2re`; TP ⇔ `0<re ∧ 0<N` (frozen-statement form) |
| norm `re² + re·im − im²` | norm `re² − 2im²` |
| embeddings `r, s` with `r+s=1, rs=−1` (golden ratio) | `r = √2, s = −√2`, **`r+s=0, rs=−2`**. Every lemma taking `(ht : r+s=1) (hn : r*s=−1)` must be re-stated |
| `phiUnit = ω` (norm −1) | `fuU = 1+√2` (norm −1) |
| `balanceUnit` / TP unit `φ²` | `epsU = 3+2√2 = fu²`, regulator `log(1+√2)` |
| `differentGenerator` (√5) | `2√2` (different `𝔡 = (2√2)`, `N𝔡 = 8`) |
| ramified prime √5; 2 inert (residue field `F₄`), hence "ObstructionFree" | ramified prime **`pi2 = √2`** above 2 (residue field `F₂`). This is the **parity obstruction**: odd `p, q` force `√2 ∣ p+q`, hence the hypothesis `∃ w, z = ⟨0,1⟩*w` |
| quadratic character `(·/5)` | Kronecker `χ₈ = (8/·)`: `p ≡ ±1 (8)` split, `p ≡ ±3 (8)` inert |
| Odlyzko/zero-free input for `d=5` (`DedekindZetaZeroFree`, Part008–011) | redo the numerics for `d=8` |
| sieve local factor at 2: `ω(2)` for `F₄` | at `pi2`: `z − p ≡ 1 (mod √2)` always, so `ω(pi2)=0` (as for `p=2` in classical Goldbach). The singular series gets the factor `2` at `pi2` |

---

## 3. Module map and ownership

Dependency order follows the Part import graph (`PartNNN: [imports]` survey in this session).

### Track A: claude-1 (this worktree). Algebra, ideals, counting, large sieve, L-function input

| New module (`Conjectures/Goldbach/Zsqrt2ChenType/…`) | Status | Ports / replaces |
|---|---|---|
| `RingBase.lean` | **compiled** | Part000 `HinzBridge` (Euclid, PID, TP-unit) + new: TP cone, units, Pell classification, canonical domain, `toQA` |
| `PrimesIdeals.lean` | **compiled** | prime classification mod 8, split/inert, `pi2`, parity obstruction, ideal ↔ reduced generator |
| `BoxCounting.lean` | **compiled** | O(X) box count, residue classes mod `q` (crude; feeds Part011–012 grid area) |
| `AdditiveLargeSieve.lean` | **compiled** | Part001 `GoldenAdditiveSieve` (verbatim, Apache notice kept) + `ℤ[√2]` bridge |
| `QuadraticOrder.lean` | **compiled** | Part000 `golden_order_equiv_ringOfIntegers`, `GoldenModulus.golden_quotient_card`, `exists_totally_positive_prime_generator` |
| `TraceSieveBridge.lean` | **compiled** | Part000 trace-pair/separation (`tracePair = (2re, 4im)`, `8N = 2a²−b²`, different `2√2`) + Part001 `GoldenSieveBridge` (trace large sieve, trace characters mod `d`, primitivity, orthogonality) |
| `MultiplicativeSieve.lean` | next | Part001 `GoldenMultiplicativeSieve` (+ `balance_entire_box` with `epsU`) |
| `GaussVaughanMobius.lean` | next | rest of Part000 (`GoldenGauss`, `HinzVaughan`, `HinzMobius`) |
| `TypeI*.lean` | next | Part002–005 (`GoldenTypeI`, divisor energy, Mitsui sectors) |
| `Sector*.lean` | next | Part005–007, 011–012 (Mitsui sector/grid area, partial summation) |
| `DedekindZeta*.lean` | next | Part008–011 (Euler product, Odlyzko d=8, abelian quotient) |
| `FiniteConductor*.lean` | next | Part013, 015–021 (finite-conductor characters, nonvanishing, Mertens, ideal PNT) |
| `TypeII*.lean` | next | Part014A–D (bilinear/Type II blocks) |
| `AngularPNT.lean` | next | Part032–033 |

### Track B: claude-2 (`D:\math\goldbach-claude-2\lean`). Weighted sieve, switching, final assembly

* Part022–031: `GoldenDirectSieve`, Rosser/ideal Mertens, direct Chen weight, switching (`HinzSwitch`, `HinzDirectEligibleBox`).
* Part034–042: Chen switching chain, Type II budgets/conductors, AP orthogonality, Fejér kernel.
* Part069–075, 082–083: conditional assembly, `HinzWeightedFinalBridge`, unweighting, Rosser upper.
* Part084–094: Coleman/Rosser numerical certificates (`HinzColeman*`, `HinzRosser*`). Re-check constants against the new singular series (factor at `pi2`).
* Final: `Zsqrt2HinzChen` (Prime ∨ E₂ form), then `toQA.symm` transfer. **The frozen entry is blocked by §0.2.**

### PC #2: 4× Fable cannons (joining 18:24). Analytic heavy block (Perron / heat kernel / Siegel–Landau)

| Cannon | Parts | Theme |
|---|---|---|
| F1 | 043–050 | Fejér/Riesz–Perron kernels, Perron rectangle, real-quadratic strip, Siegel–Taylor, ideal coding |
| F2 | 051–056 | Mitsui heat bump/weights/tiling/quadrature/Mellin pole |
| F3 | 057–062 | principal heat Mellin, Landau local, finite line, Perron slope/unsmoothing/cutoff/prime-only |
| F4 | 063–068, 076–081 | Perron box coordinates, centered Fejér, unit-prime/principal Perron |

Interface contract for all tracks:
* namespace `Zsqrt2Chen.<SourceNamespaceSuffix>`;
* port type `QZ2`;
* every `(ht : r+s=1) (hn : r*s=-1)` becomes `(ht : r+s=0) (hn : r*s=-2)`;
* golden constants are re-derived, never copied.

---

## 4. Track A: what compiled in round 1 (key public API)

`namespace Zsqrt2Chen`, `abbrev Z2 := Zsqrtd 2`, `abbrev QZ2 := QuadraticAlgebra ℤ 2 0`.

* **RingBase**: `isDomain`, `norm_eq`, `norm_eq_zero_iff`, `isUnit_iff_natAbs_norm`, `exists_div_rem`,
  `isPrincipalIdealRing`, `irreducible_iff_prime'`, `TP`, `tp_iff`, `tp_iff_embeddings`, `tp_mul`, `tp_add`,
  `tp_star`, `fu`/`fuU` (norm −1), `epsPlus`/`epsU` (= fu², TP), `tp_epsU_zpow`, `epsSol_fundamental` (Pell),
  `tp_unit_eq_zpow` (TP units = `epsU^ℤ`), `Reduced` (`TP ∧ 0 ≤ im ∧ 3im < 2re`), `exists_reduced_associate`,
  `reduced_unique`, `toQA`, `norm_toQA`, `prime_toQA_iff`, `isUnit_toQA_iff`, `tp_iff_toQA`.
* **PrimesIdeals**: `pi2`, `pi2_mul_self`, `pi2_dvd_iff`, `exists_pi2_mul_iff` (frozen hypothesis ⇔ `2 ∣ re`),
  `pi2_prime`, `associated_pi2_iff`, `pi2_dvd_add_of_primes` (parity obstruction), `norm_form_mod_eight`,
  `prime_iff` (norm classification), `prime_natCast_of_mod_eight` (inert), `exists_prime_of_norm_of_mod_eight`
  (split), `natAbs_norm_mod_eight`, `exists_unique_reduced_generator`, `prime_ideal_reduced_generator`.
* **BoxCounting**: `reduced_re_sq_lt`, `reducedBox`, `mem_reducedBox`, `reducedBox_generators`,
  `span_injOn_reducedBox`, `card_reducedBox_le` (≤ 28X), `reducedBoxMod`, `card_reducedBoxMod_le`.
* **AdditiveLargeSieve**: `additive_large_sieve_2d` (adapted), `z2Coords`, `z2TrigPoly`, `additive_large_sieve_z2`,
  `coords_sq_le_of_embeddings`.
* **QuadraticOrder**: `qz2_discr`, `qz2_fundamental_discr`, `qz2_isDomain`, `qz2_isPrincipalIdealRing`,
  `qz2_equiv_ringOfIntegers`, `qz2_quotient_card`, `z2_quotient_card`, `qz2_exists_tp_prime_generator`.
* **TraceSieveBridge** (`Zsqrt2Chen.TraceBridge`): `toRat`, `tracePair`, `norm_trace_pair`, `trace_frequency_separation`,
  `differentGenerator`, `trace_frequency_pair_separation`, `primitive_distinct_denominators`,
  `integral_trace_pair_iff_different_multiple`, `trace_additive_large_sieve`, `traceChar`, `quotientChar`,
  `quotientChar_isPrimitive`, `trace_character_orthogonality`.

Guards: 0 sorry, admit, axiom, native_decide, bv_decide, set_option; no literal `pre`+`fix`.
Axioms: `[propext, Classical.choice, Quot.sound]`. See the receipt `external_receipts/zsqrt2_track_a.json`.

---

## 5. Handoff (Track A round 2)

1. ~~`TraceSieveBridge.lean`~~ done in round 1.
2. `MultiplicativeSieve.lean`: Part001 L1080–1498. `balance_entire_box` uses `epsU`, with ratio `(3+2√2)²` per step.
3. Rest of Part000 (`GoldenGauss`, `HinzVaughan`, `HinzMobius`): Gauss sums mod `d` in `QZ2`, Vaughan identity.
4. Asymptotic sector count `#{Reduced, N ≤ X} = (log(1+√2)/√2)·X + O(√X)`. This replaces the crude `BoxCounting` bound
   and is needed by Part011–012.
5. Part008–011 Dedekind zeta for d=8 (Euler product, Odlyzko numerics).
