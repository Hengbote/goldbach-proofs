import Conjectures.Goldbach.LiLiuOddCharacterProjection
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmDirichletZeroCount

/-!
Sharp unit window. The interpolation below is exact on the integer lattice.
It allows a change to the inducing primitive character without a correction at
primes dividing the level. The remaining estimate concerns an odd second moment.
-/

namespace Conjectures.Goldbach.AlpogeLiLiuNineHarmonicZeroMod3Unit_aux

open Finset ArithmeticFunction GoldbachR581 MeasureTheory
open scoped Classical ContDiff
noncomputable section

def LocalGRH (N : ℕ) : Prop :=
  ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

def selected (N : ℕ) : Finset ℕ :=
  (Ico 1 N).filter (fun m => m.Coprime N ∧
    (3*N ≤ 8*m ∧ 8*m ≤ 5*N) ∧ m % 3 = (2*N) % 3)

def mass (N : ℕ) : ℝ :=
  (∑ m ∈ selected N, vonMangoldt m * vonMangoldt (N-m)) / N

def diagonal (N : ℕ) : ℝ :=
  (∑ m ∈ selected N, vonMangoldt m ^ 2) / N

def weight (N n : ℕ) : ℝ := if n ∈ selected N then 1 else 0

def scale (N : ℕ) : ℂ := 1 / Real.sqrt (N : ℝ)

def oddAverage {N : ℕ} [NeZero N] (f : DirichletCharacter ℂ N → ℝ) : ℝ :=
  (2 / (N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
    if χ (-1 : ZMod N) = -1 then f χ else 0

def primeSum {N : ℕ} (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod N) * (weight N n : ℂ)

theorem selected_iff {N n : ℕ} :
    n ∈ selected N ↔ (1 ≤ n ∧ n < N) ∧ n.Coprime N ∧
      (3*N ≤ 8*n ∧ 8*n ≤ 5*N) ∧ n % 3 = (2*N) % 3 := by
  simp only [selected, mem_filter, mem_Ico]

theorem reflected {N n : ℕ} (hn : n ∈ selected N) : N - n ∈ selected N := by
  obtain ⟨⟨hn1, hnN⟩, hc, ⟨hl, hu⟩, hr⟩ := selected_iff.mp hn
  have hc' := (Nat.coprime_self_sub_left hnN.le).mpr hc
  exact selected_iff.mpr ⟨by omega, hc', by omega⟩

theorem selected_subset (N : ℕ) : selected N ⊆ Icc 1 N := by
  intro n hn
  have h := (selected_iff.mp hn).1
  exact mem_Icc.mpr ⟨h.1, h.2.le⟩

theorem mass_eq_diagonal_sub {N : ℕ} [NeZero N] (hN : 4 ≤ N) (he : Even N) :
    mass N = diagonal N - oddAverage (fun χ : DirichletCharacter ℂ N =>
      ‖scale N * primeSum χ‖ ^ 2) := by
  have hw (n : ℕ) (hn : weight N n ≠ 0) : 3*n ≥ N ∧ 3*n ≤ 2*N := by
    have h : n ∈ selected N := by by_contra h; simp [weight, h] at hn
    have hh := (selected_iff.mp h).2.2.1
    omega
  have hsum (f : ℕ → ℝ) :
      (∑ n ∈ selected N, f n) = ∑ n ∈ Icc 1 N, if n ∈ selected N then f n else 0 := by
    rw [← sum_filter, show (Icc 1 N).filter (· ∈ selected N) = selected N from
      Finset.ext fun n => mem_filter.trans ⟨And.right, fun h => ⟨selected_subset N h, h⟩⟩]
  have hp := Conjectures.Goldbach.LiLiuOddCharacterProjection N (weight N) he hN hw
  unfold mass diagonal
  have hdiv (x : ℝ) : x / N = 1 / (N : ℝ) * x := by ring
  conv_lhs => rw [hsum, hdiv]
  conv_rhs => lhs; rw [hsum, hdiv]
  refine Eq.trans ?_ (hp.trans ?_)
  · apply congrArg ((1 / (N : ℝ)) * ·)
    apply sum_congr rfl
    intro n _
    by_cases h : n ∈ selected N
    · have hc := (selected_iff.mp h).2.1
      have hr := reflected h
      have hc' := (selected_iff.mp hr).2.1
      simp [weight, h, hr, Nat.coprime_mul_iff_left, hc, hc']
    · simp [weight, h]
  · apply congrArg (· - oddAverage (fun χ : DirichletCharacter ℂ N => ‖scale N * primeSum χ‖ ^ 2))
    apply congrArg ((1 / (N : ℝ)) * ·)
    apply sum_congr rfl
    intro n _
    by_cases h : n ∈ selected N
    · simp [weight, h, (selected_iff.mp h).2.1]
    · simp [weight, h]

/-- Disjoint integer samples, with smooth logarithmic coordinates. -/
def bump (m : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (Real.exp t + 1 - m) *
    Real.smoothTransition ((m : ℝ) + 1 - Real.exp t)

def kernel (N : ℕ) (t : ℝ) : ℝ := ∑ m ∈ selected N, bump m t

theorem kernel_smooth (N : ℕ) : ContDiff ℝ ∞ (kernel N) := by
  apply ContDiff.sum
  intro m _
  exact (Real.smoothTransition.contDiff.comp
    ((Real.contDiff_exp.add contDiff_const).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub Real.contDiff_exp))

theorem bump_sample (m n : ℕ) (hn : 0 < n) :
    bump m (Real.log n) = if m = n then 1 else 0 := by
  rw [bump, Real.exp_log (by exact_mod_cast hn : 0 < (n : ℝ))]
  rcases lt_trichotomy m n with h | h | h
  · have hl : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hl), mul_zero, ite_eq_right h.ne]
  · subst m
    rw [ite_eq_left rfl, Real.smoothTransition.one_of_one_le (by linarith :
      1 ≤ (n : ℝ) + 1 - n), one_mul]
  · have hl : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hl), zero_mul, ite_eq_right h.ne']

theorem kernel_sample (N n : ℕ) (hn : 0 < n) :
    kernel N (Real.log n) = weight N n := by
  simp [kernel, bump_sample _ _ hn, weight]

theorem kernel_support {N : ℕ} (hN : 8 ≤ N) :
    tsupport (kernel N) ⊆ Set.Icc (Real.log 2) (Real.log N) := by
  refine isClosed_Icc.closure_subset_iff.mpr ?_
  intro t ht
  obtain ⟨m, hm, hb⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ m ∈ selected N, bump m t) ≠ 0 from ht)
  obtain ⟨⟨_, hmN⟩, _, ⟨hl, _⟩, _⟩ := selected_iff.mp hm
  have hl' : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have hu' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hmN
  constructor
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    by_contra! h
    exact hb (by rw [bump, Real.smoothTransition.zero_of_nonpos
      (by linarith : Real.exp t + 1 - m ≤ 0), zero_mul])
  · rw [Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < N by omega))]
    by_contra! h
    exact hb (by rw [bump, Real.smoothTransition.zero_of_nonpos
      (by linarith : (m : ℝ) + 1 - Real.exp t ≤ 0), mul_zero])

theorem induced_sum {N : ℕ} (χ : DirichletCharacter ℂ N) :
    mangoldtSum χ.primitiveCharacter (kernel N) = primeSum χ := by
  unfold mangoldtSum primeSum
  rw [tsum_eq_sum (s := Icc 1 N)]
  · apply sum_congr rfl
    intro n hn
    rw [kernel_sample N n (mem_Icc.mp hn).1]
    by_cases h : n ∈ selected N
    · have hc := χ.primitiveCharacter_apply_of_isCoprime
        (Nat.isCoprime_iff_coprime.mpr (selected_iff.mp h).2.1)
      simp only [Int.cast_natCast] at hc
      rw [hc, mul_comm (χ _) _]
    · simp [weight, h]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | h
    · simp
    have h' : n ∉ selected N := fun hm => hn (selected_subset N hm)
    simp [kernel_sample N n (Nat.pos_of_ne_zero h), weight, h']


/-- The finite slab contains the central zero whenever it is present. -/
def slab {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ :=
  (GoldbachZeroCount.exists_nontrivial_character_zero_finset ψ T).choose

theorem slab_info {N q : ℕ} [NeZero q] (hg : LocalGRH N) (hd : q ∣ N)
    {ψ : DirichletCharacter ℂ q} (hp : ψ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) :
    (∀ z : ℂ, z ∈ slab ψ T ↔ z.re = 1/2 ∧ |z.im| ≤ T ∧ ψ.LFunction z = 0) ∧
    |((∑ z ∈ slab ψ T, analyticOrderNatAt ψ.LFunction z : ℕ) : ℝ) -
      T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
      0.35 * Real.log ((q : ℝ) * T) + 6.5 := by
  obtain ⟨Z, hZ, hcount⟩ := Conjectures.Goldbach.GmDirichletZeroCount q ψ hp T hT
  have eq : slab ψ T = Z := Finset.ext fun z =>
    ((GoldbachZeroCount.exists_nontrivial_character_zero_finset ψ T).choose_spec z).trans
      (hZ z).symm
  rw [eq]
  refine ⟨fun z => (hZ z).trans ?_, hcount⟩
  constructor
  · rintro ⟨hl, hu, ht, hz⟩
    exact ⟨hg q inferInstance hd ψ hp z hl hu hz, ht, hz⟩
  · rintro ⟨hr, ht, hz⟩
    exact ⟨by rw [hr]; norm_num, by rw [hr]; norm_num, ht, hz⟩

def critical {q : ℕ} [NeZero q] (N : ℕ) (ψ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  dirichletCriticalZeroTerm ψ (laplaceTransform (kernel N)) z

def trivialTerm {q : ℕ} (N : ℕ) (ψ : DirichletCharacter ℂ q) (k : ℕ) : ℂ :=
  laplaceTransform (kernel N) (dirichletTrivialZero ψ k)

def full {q : ℕ} [NeZero q] (N : ℕ) (ψ : DirichletCharacter ℂ q) : ℂ :=
  (∑' k, trivialTerm N ψ k) + ∑' z, critical N ψ z

theorem prime_eq_neg_full {N : ℕ} [NeZero N] (hN : 8 ≤ N)
    (χ : DirichletCharacter ℂ N) (ho : χ (-1 : ZMod N) = -1) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    primeSum χ = -full N χ.primitiveCharacter := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq : χ.conductor ≠ 1 := by
    intro he
    rw [(χ.eq_one_iff_conductor_eq_one).mpr he, MulChar.one_apply isUnit_one.neg] at ho
    norm_num at ho
  have h := mangoldtSum_eq_full_zero_sums χ.primitiveCharacter_isPrimitive
    (kernel_smooth N) (kernel_support hN) (Real.log_pos (by norm_num))
  rw [induced_sum, ite_eq_right hq, zero_sub] at h
  change primeSum χ = -((∑' k, trivialTerm N χ.primitiveCharacter k) +
      ∑' z, critical N χ.primitiveCharacter z)
  rw [neg_add, ← sub_eq_add_neg]
  exact h

def zeroMoment (N : ℕ) [NeZero N] : ℝ :=
  oddAverage fun χ : DirichletCharacter ℂ N =>
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ‖scale N * full N χ.primitiveCharacter‖ ^ 2

/-- No smoothing loss, no excluded residue terms, and no hypothesis on other levels. -/
theorem exact_identity {N : ℕ} [NeZero N] (hN : 8 ≤ N) (he : Even N) :
    mass N = diagonal N - zeroMoment N := by
  rw [mass_eq_diagonal_sub (by omega : 4 ≤ N) he]
  unfold zeroMoment oddAverage
  congr 2
  apply sum_congr rfl
  intro χ _
  dsimp only
  by_cases ho : χ (-1 : ZMod N) = -1
  · rw [ite_eq_left ho, ite_eq_left ho, prime_eq_neg_full hN χ ho, mul_neg, norm_neg]
  · rw [ite_eq_right ho, ite_eq_right ho]

/-- Express the contour residue by its natural multiplicity on the open strip. -/
theorem critical_strip {N q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re ∈ Set.Ioo (0 : ℝ) 1) :
    critical N ψ z = (analyticOrderNatAt ψ.LFunction z : ℂ) * laplaceTransform (kernel N) z := by
  have hn : z ≠ 1 := by intro h; simpa [h] using hz.2
  have ha : AnalyticAt ℂ ψ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl hn)
  have hm := meromorphicOrderAt_dirichletL_ne_top ψ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hfin : analyticOrderAt ψ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  have eq : dirichletOrder ψ z = (analyticOrderNatAt ψ.LFunction z : ℤ) := by
    apply WithTop.coe_injective
    rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hfin]
    simp
  rw [critical, dirichletCriticalZeroTerm, ite_eq_left hz, eq, Int.cast_natCast]

theorem critical_support {N q : ℕ} [NeZero q] (hg : LocalGRH N) (hd : q ∣ N)
    {ψ : DirichletCharacter ℂ q} (hp : ψ.IsPrimitive) {z : ℂ} (hz : critical N ψ z ≠ 0) :
    z.re = 1/2 ∧ ψ.LFunction z = 0 := by
  have hs : z.re ∈ Set.Ioo (0 : ℝ) 1 := by
    by_contra h
    exact hz (by simp [critical, dirichletCriticalZeroTerm, h])
  have hzero : ψ.LFunction z = 0 := by
    by_contra hn
    have h1 : z ≠ 1 := by intro h; simpa [h] using hs.2
    have ha : AnalyticAt ℂ ψ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl h1)
    exact hz (by simp [critical_strip ψ hs, analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr hn])
  exact ⟨hg q inferInstance hd ψ hp z hs.1 hs.2 hzero, hzero⟩

def cubicCost (N : ℕ) : ℝ :=
  ((∫ t : ℝ, ‖kernel N t‖) + (∫ t : ℝ, ‖iteratedDeriv 3 (kernel N) t‖)) *
    Real.exp (max (1/2 * Real.log 2) (1/2 * Real.log N))

def criticalError (N q : ℕ) (T : ℝ) : ℝ :=
  cubicCost N * (8 * (Real.log ((q : ℝ) * T) + 6) / T^2)

def low {q : ℕ} [NeZero q] (N : ℕ) (ψ : DirichletCharacter ℂ q) (T : ℝ) : ℂ :=
  ∑ z ∈ slab ψ T, (analyticOrderNatAt ψ.LFunction z : ℂ) * laplaceTransform (kernel N) z

theorem critical_error {N q : ℕ} [NeZero q] (hN : 8 ≤ N) (hg : LocalGRH N)
    (hd : q ∣ N) {ψ : DirichletCharacter ℂ q} (hp : ψ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) :
    ‖(∑' z, critical N ψ z) - low N ψ T‖ ≤ criticalError N q T := by
  have hmem := (slab_info hg hd hp hT).1
  let U (z : ℂ) := if z ∈ slab ψ T then 0 else critical N ψ z
  let V (z : ℂ) := if z ∈ slab ψ T then critical N ψ z else 0
  have hcost : 0 ≤ cubicCost N :=
    mul_nonneg (add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)) (Real.exp_pos _).le
  have hpoint (z : ℂ) (hz : ‖U z‖ ≠ 0) :
      z.re = 1 / 2 ∧ T ≤ |z.im| ∧
        ‖U z‖ ≤ cubicCost N * ((analyticOrderNatAt ψ.LFunction z : ℝ) / |z.im| ^ 3) := by
    have ho : z ∉ slab ψ T := fun h => hz (by simp [U, h])
    have hc : critical N ψ z ≠ 0 := fun h => hz (by simp [U, h])
    obtain ⟨hr, hz0⟩ := critical_support hg hd hp hc
    have ht : T < |z.im| := lt_of_not_ge fun h => ho ((hmem z).mpr ⟨hr, h, hz0⟩)
    refine ⟨hr, ht.le, ?_⟩
    have hi : 0 < |z.im| := by linarith
    have hL : ‖laplaceTransform (kernel N) z‖ ≤ cubicCost N / |z.im| ^ 3 := by
      apply (le_div_iff₀ (pow_pos hi 3)).mpr
      have h := laplaceTransform_contour_bound (kernel_smooth N) (kernel_support hN) 3 z
      rw [hr] at h
      unfold cubicCost
      linarith only [h, norm_nonneg (laplaceTransform (kernel N) z)]
    have hs : z.re ∈ Set.Ioo (0 : ℝ) 1 := by rw [hr]; constructor <;> norm_num
    rw [show U z = critical N ψ z from ite_eq_right ho, critical_strip ψ hs,
      norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨hu, hb⟩ := GoldbachZeroCount.primitive_tsum_tail_norm_bound ψ hp hT hcost
    (fun z => ‖U z‖) (fun _ => norm_nonneg _) hpoint
  have hv0 (z : ℂ) (hz : z ∉ slab ψ T) : V z = 0 := ite_eq_right hz
  have hv : Summable V := summable_of_ne_finset_zero (s := slab ψ T) hv0
  have hvsum : (∑' z, V z) = low N ψ T := by
    rw [tsum_eq_sum hv0, low]
    apply sum_congr rfl
    intro z hz
    have hr := ((hmem z).mp hz).1
    rw [show V z = critical N ψ z from ite_eq_left hz, critical_strip ψ
      (by rw [hr]; constructor <;> norm_num : z.re ∈ Set.Ioo (0 : ℝ) 1)]
  have hsplit (z : ℂ) : critical N ψ z = U z + V z := by
    by_cases h : z ∈ slab ψ T <;> simp [U, V, h]
  simp_rw [hsplit]
  rw [hu.of_norm.tsum_add hv, hvsum, add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm hu).trans hb


/-- Uniform geometric majorant for all three possible progressions of trivial zeros. -/
def ratio : ℝ := Real.exp (-2 * Real.log 2)

theorem ratio_bounds : 0 < ratio ∧ ratio < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num)))⟩

def trivialError (N K : ℕ) : ℝ :=
  ((∫ t : ℝ, ‖kernel N t‖) * ratio ^ K) * (1 - ratio)⁻¹

theorem trivial_error {N q : ℕ} (hN : 8 ≤ N) (ψ : DirichletCharacter ℂ q) (K : ℕ) :
    ‖(∑' k, trivialTerm N ψ k) - ∑ k ∈ range K, trivialTerm N ψ k‖ ≤ trivialError N K := by
  have hcs : HasCompactSupport (kernel N) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (kernel_support hN)
  have hint : Integrable (kernel N) := (kernel_smooth N).continuous.integrable_of_hasCompactSupport hcs
  have hs : Function.support (kernel N) ⊆ Set.Ici (Real.log 2) :=
    subset_closure.trans ((kernel_support hN).trans Set.Icc_subset_Ici_self)
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ht : Summable (trivialTerm N ψ) :=
    (summable_norm_laplace_dirichletTrivialZero ψ hint hs hlog).of_norm
  rw [← ht.sum_add_tsum_nat_add K, add_sub_cancel_left]
  let B := ∫ t : ℝ, ‖kernel N t‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hg := hasSum_geometric_of_lt_one ratio_bounds.1.le ratio_bounds.2
  apply tsum_of_norm_bounded (hg.mul_left (B * ratio ^ K))
  intro k
  have hre : (dirichletTrivialZero ψ (k+K)).re ≤ -2 * ((k+K : ℕ) : ℝ) := by
    rw [dirichletTrivialZero]
    split_ifs <;> simp [Complex.mul_re]
  have hu : (dirichletTrivialZero ψ (k+K)).re ≤ 0 :=
    hre.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  refine (norm_laplaceTransform_le_of_re_nonpos hint hs hu).trans ?_
  rw [mul_assoc, ← pow_add, Nat.add_comm K k, ratio, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right hre hlog.le).trans_eq (by ring)

def finiteSum {q : ℕ} [NeZero q] (N : ℕ) (ψ : DirichletCharacter ℂ q) (K : ℕ) (T : ℝ) : ℂ :=
  (∑ k ∈ range K, trivialTerm N ψ k) + low N ψ T

def errorBound (N q K : ℕ) (T : ℝ) : ℝ :=
  trivialError N K + criticalError N q T

theorem finite_error {N q : ℕ} [NeZero q] (hN : 8 ≤ N) (hg : LocalGRH N)
    (hd : q ∣ N) {ψ : DirichletCharacter ℂ q} (hp : ψ.IsPrimitive) (K : ℕ)
    {T : ℝ} (hT : 2 ≤ T) :
    ‖full N ψ - finiteSum N ψ K T‖ ≤ errorBound N q K T := by
  rw [full, finiteSum, add_sub_add_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (trivial_error hN ψ K) (critical_error hN hg hd hp hT))

def upperMoment (N : ℕ) [NeZero N] (K : ℕ) (T : ℝ) : ℝ :=
  oddAverage fun χ : DirichletCharacter ℂ N =>
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    (‖scale N‖ * (‖finiteSum N χ.primitiveCharacter K T‖ + errorBound N χ.conductor K T)) ^ 2

theorem zeroMoment_le_upper {N : ℕ} [NeZero N] (hN : 8 ≤ N) (hg : LocalGRH N)
    (K : ℕ) {T : ℝ} (hT : 2 ≤ T) : zeroMoment N ≤ upperMoment N K T := by
  unfold zeroMoment upperMoment oddAverage
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro χ _
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  dsimp only
  split
  · rw [norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := finite_error hN hg χ.conductor_dvd_level χ.primitiveCharacter_isPrimitive K hT
    exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans h)
  · exact le_rfl

theorem lower_bound {N : ℕ} [NeZero N] (hN : 8 ≤ N) (he : Even N) (hg : LocalGRH N)
    (K : ℕ) {T : ℝ} (hT : 2 ≤ T) : diagonal N - upperMoment N K T ≤ mass N := by
  rw [exact_identity hN he]
  exact sub_le_sub_left (zeroMoment_le_upper hN hg K hT) _


open Filter
open scoped Topology

theorem error_tendsto (N q : ℕ) [NeZero q] :
    Tendsto (fun n : ℕ => errorBound N q n n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => trivialError N n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_bounds.1.le ratio_bounds.2
    simpa only [trivialError, mul_zero, zero_mul] using
      (h.const_mul (∫ t : ℝ, ‖kernel N t‖)).mul_const (1 - ratio)⁻¹
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hq := tendsto_const_div_atTop_nhds_zero_nat (Real.log q + 6)
  have h := (((hl.add hq).mul (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ))).const_mul
    (cubicCost N))
  rw [zero_add, zero_mul, mul_zero] at h
  have hc : Tendsto (fun n : ℕ => criticalError N q n) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [criticalError, Real.log_mul hq' hn']
    ring
  simpa only [errorBound, zero_add] using ht.add hc

theorem finite_tendsto {N q : ℕ} [NeZero q] (hN : 8 ≤ N) (hg : LocalGRH N)
    (hd : q ∣ N) {ψ : DirichletCharacter ℂ q} (hp : ψ.IsPrimitive) :
    Tendsto (fun n : ℕ => finiteSum N ψ n n) atTop (𝓝 (full N ψ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (error_tendsto N q)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [norm_sub_rev]
  exact finite_error hN hg hd hp n (by exact_mod_cast hn)

theorem upper_tendsto {N : ℕ} [NeZero N] (hN : 8 ≤ N) (hg : LocalGRH N) :
    Tendsto (fun n : ℕ => upperMoment N n n) atTop (𝓝 (zeroMoment N)) := by
  unfold upperMoment zeroMoment oddAverage
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro χ _
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  by_cases ho : χ (-1 : ZMod N) = -1
  · simp only [ite_eq_left ho, norm_mul]
    have h := finite_tendsto hN hg χ.conductor_dvd_level χ.primitiveCharacter_isPrimitive
    simpa only [add_zero] using
      (((h.norm.add (error_tendsto N χ.conductor)).const_mul ‖scale N‖).pow 2)
  · simp only [ite_eq_right ho]
    exact tendsto_const_nhds

def FiniteEstimate (N : ℕ) [NeZero N] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (T : ℝ), 2 ≤ T ∧
    upperMoment N K T ≤ diagonal N - 1/4 + ε

/-- The cutoffs may depend on both the level and the desired accuracy. -/
theorem mass_iff_estimate {N : ℕ} [NeZero N] (hN : 8 ≤ N) (he : Even N) (hg : LocalGRH N) :
    1/4 ≤ mass N ↔ FiniteEstimate N := by
  constructor
  · intro hm ε hε
    rw [exact_identity hN he] at hm
    have hlim := upper_tendsto hN hg
    obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop 2).and
      (hlim.eventually (gt_mem_nhds (by linarith : zeroMoment N < diagonal N - 1/4 + ε)))).exists
    exact ⟨n, n, by exact_mod_cast hn, le_of_lt hn'⟩
  · intro h
    by_contra! hlt
    obtain ⟨K, T, ht, hu⟩ := h ((1/4 - mass N) / 2) (by linarith)
    linarith [lower_bound hN he hg K ht]

/-! The two arithmetic restrictions can also be removed at a small explicit cost. -/

def central (N : ℕ) := (Ico 1 N).filter fun n => 3*N ≤ 8*n ∧ 8*n ≤ 5*N

def pair (N m : ℕ) : ℝ := vonMangoldt m * vonMangoldt (N-m)

def excludedThree (N m : ℕ) : ℝ := if 3 ∣ m then pair N m else 0

theorem central_iff {N n : ℕ} :
    n ∈ central N ↔ (1 ≤ n ∧ n < N) ∧ 3*N ≤ 8*n ∧ 8*n ≤ 5*N := by
  simp only [central, mem_filter, mem_Ico]

theorem central_reflect {N n : ℕ} (h : n ∈ central N) : N - n ∈ central N := by
  rw [central_iff] at *
  omega

theorem power_of_divisor {p m : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hm : vonMangoldt m ≠ 0) : ∃ k : ℕ, 0 < k ∧ p ^ k = m := by
  obtain ⟨q, k, hq, hk, h⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hm)
  have hq' := (Nat.prime_dvd_prime_iff_eq hp hq).mp
    (hp.dvd_of_dvd_pow (h.symm ▸ hd : p ∣ q^k))
  exact ⟨k, hk, hq'.symm ▸ h⟩

/-- Two powers of the same prime in this interval must be equal. -/
theorem unique_power {N p a b : ℕ} (hp : p.Prime) (ha : a ∈ central N)
    (hb : b ∈ central N) (hpa : p ∣ a) (hpb : p ∣ b)
    (hva : vonMangoldt a ≠ 0) (hvb : vonMangoldt b ≠ 0) : a = b := by
  obtain ⟨i, _, rfl⟩ := power_of_divisor hp hpa hva
  obtain ⟨j, _, rfl⟩ := power_of_divisor hp hpb hvb
  rw [central_iff] at ha hb
  have gap (k l : ℕ) (h : k < l) : 2 * p^k ≤ p^l := by
    calc
      _ ≤ p * p^k := Nat.mul_le_mul_right _ hp.two_le
      _ = p^(k+1) := (pow_succ' p k).symm
      _ ≤ p^l := Nat.pow_le_pow_right hp.pos h
  rcases lt_trichotomy i j with h | h | h
  · have := gap i j h
    omega
  · rw [h]
  · have := gap j i h
    omega

theorem pair_reflect {N m : ℕ} (hm : m ∈ central N) : pair N (N-m) = pair N m := by
  rw [pair, Nat.sub_sub_self (central_iff.mp hm).1.2.le, mul_comm, pair]

theorem off_center_coprime {N m : ℕ} (hm : m ∈ central N)
    (hv : pair N m ≠ 0) (hne : m ≠ N/2) : m.Coprime N := by
  by_contra hc
  obtain ⟨p, hp, hpm, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have eq := unique_power hp hm (central_reflect hm) hpm (Nat.dvd_sub hpN hpm)
    (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv)
  omega

theorem split_pair {N m : ℕ} (hN : 8 ≤ N) (he : Even N) (h3 : ¬ 3 ∣ N)
    (hm : m ∈ central N) :
    pair N m = (if m ∈ selected N then pair N m else 0) +
      (if m = N/2 then pair N m else 0) + excludedThree N m + excludedThree N (N-m) := by
  have hh := central_iff.mp hm
  have he' := Nat.even_iff.mp he
  rw [excludedThree, excludedThree, pair_reflect hm]
  by_cases hv : pair N m = 0
  · simp [hv]
  by_cases hc : m = N/2
  · have hnm : m ∉ selected N := by
      intro hs
      have hdiv : m ∣ N := ⟨2, by omega⟩
      have h1 := Nat.eq_one_of_dvd_coprimes (selected_iff.mp hs).2.1 (dvd_refl m) hdiv
      omega
    rw [ite_eq_right hnm, ite_eq_left hc, ite_eq_right (by omega : ¬ 3 ∣ m),
      ite_eq_right (by omega : ¬ 3 ∣ N-m)]
    ring
  have hco := off_center_coprime hm hv hc
  have hsel : m ∈ selected N ↔ m % 3 = (2*N) % 3 :=
    ⟨fun hs => (selected_iff.mp hs).2.2.2, fun hr => selected_iff.mpr ⟨hh.1, hco, hh.2, hr⟩⟩
  have hres (hm3 : ¬ 3 ∣ m) (hn3 : ¬ 3 ∣ N-m) : m % 3 = (2*N) % 3 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h3 hm3 hn3
    have ha := Nat.mod_lt m (by decide : 0 < 3)
    have hb' := Nat.mod_lt (N-m) (by decide : 0 < 3)
    have hc' : (m % 3 + (N-m) % 3) % 3 = N % 3 := by
      rw [← Nat.add_mod, Nat.add_sub_of_le hh.1.2.le]
    rw [Nat.mul_mod 2 N 3]
    interval_cases m % 3 <;> interval_cases (N-m) % 3 <;> norm_num at * <;> omega
  rw [ite_eq_right hc]
  simp only [hsel]
  by_cases hd : 3 ∣ m
  · rw [ite_eq_right (by omega : m % 3 ≠ (2*N) % 3), ite_eq_left hd,
      ite_eq_right (by omega : ¬ 3 ∣ N-m)]
    ring
  by_cases hd' : 3 ∣ N-m
  · rw [ite_eq_right (by omega : m % 3 ≠ (2*N) % 3), ite_eq_right hd, ite_eq_left hd']
    ring
  rw [ite_eq_left (hres hd hd'), ite_eq_right hd, ite_eq_right hd']
  ring

/-- The center and the two orientations of a power of three account for the entire loss. -/
theorem exact_deletions {N : ℕ} (hN : 8 ≤ N) (he : Even N) (h3 : ¬ 3 ∣ N) :
    (∑ m ∈ central N, pair N m) / N =
      mass N + (vonMangoldt (N/2)^2 + 2 * ∑ m ∈ central N, excludedThree N m) / N := by
  have hinv (m : ℕ) (h : m ∈ central N) : N - (N-m) = m :=
    Nat.sub_sub_self (central_iff.mp h).1.2.le
  have hs : (∑ m ∈ central N, excludedThree N (N-m)) = ∑ m ∈ central N, excludedThree N m :=
    sum_nbij' (fun m => N-m) (fun m => N-m)
      (fun _ h => central_reflect h) (fun _ h => central_reflect h) hinv hinv (fun _ _ => rfl)
  have hsel : (central N).filter (· ∈ selected N) = selected N := by
    ext m
    exact mem_filter.trans ⟨And.right, fun h =>
      ⟨central_iff.mpr ⟨(selected_iff.mp h).1, (selected_iff.mp h).2.2.1⟩, h⟩⟩
  have hmid : N/2 ∈ central N := central_iff.mpr (by omega)
  have he' := Nat.even_iff.mp he
  have hpair : pair N (N/2) = vonMangoldt (N/2)^2 := by
    rw [pair, show N-N/2 = N/2 by omega, sq]
  have hsum := sum_congr (s₁ := central N) rfl (fun m hm => split_pair hN he h3 hm)
  simp only [sum_add_distrib, hs, sum_ite_eq', ite_eq_left hmid, hpair] at hsum
  rw [← sum_filter, hsel] at hsum
  rw [hsum]
  change _ = (∑ m ∈ selected N, pair N m) / N + _
  ring

theorem three_loss {N : ℕ} (hN : 8 ≤ N) :
    ∑ m ∈ central N, excludedThree N m ≤ Real.log 3 * Real.log N := by
  let S := (central N).filter fun m => 3 ∣ m ∧ vonMangoldt m ≠ 0
  have hc : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, hda, hva⟩ := mem_filter.mp ha
    obtain ⟨hb, hdb, hvb⟩ := mem_filter.mp hb
    exact unique_power Nat.prime_three ha hb hda hdb hva hvb
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  calc
    _ = ∑ m ∈ S, excludedThree N m := by
      symm
      apply sum_subset (filter_subset _ _)
      intro m hm h
      by_cases hd : 3 ∣ m
      · have hz : vonMangoldt m = 0 := by
          by_contra hne
          exact h (mem_filter.mpr ⟨hm, hd, hne⟩)
        simp [excludedThree, pair, hz]
      · simp [excludedThree, hd]
    _ ≤ ∑ _m ∈ S, Real.log 3 * Real.log N := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hm, hd, hv⟩ := mem_filter.mp hm
      obtain ⟨k, hk, he⟩ := power_of_divisor Nat.prime_three hd hv
      have hv3 : vonMangoldt m = Real.log 3 := by
        rw [← he, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime Nat.prime_three]
        norm_num
      have hmN := (central_iff.mp hm).1.2
      rw [excludedThree, ite_eq_left hd, pair, hv3]
      exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0 < N-m by omega))
          (by exact_mod_cast (Nat.sub_le N m)))) hl3
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (mul_nonneg hl3 hlog) (by exact_mod_cast hc)

theorem central_bound {N : ℕ} (hN : 8 ≤ N) (he : Even N) (h3 : ¬ 3 ∣ N) :
    (∑ m ∈ central N, pair N m) / N -
      ((Real.log N)^2 + 2 * Real.log 3 * Real.log N) / N ≤ mass N := by
  have hmid : vonMangoldt (N/2) ≤ Real.log N :=
    vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (show 0 < N/2 by omega)) (by exact_mod_cast (show N/2 ≤ N by omega)))
  have hsq := pow_le_pow_left₀ vonMangoldt_nonneg hmid 2
  rw [exact_deletions hN he h3, sub_le_iff_le_add]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  linarith [three_loss hN]

/-- A uniform numerical cost at the threshold in the question. -/
theorem deletion_budget {N : ℕ} (hN : 625001627654 ≤ N) :
    ((Real.log N)^2 + 2 * Real.log 3 * Real.log N) / N ≤ 1/625000000 := by
  have hn : (625001627654 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  let x := Real.sqrt N
  have hx : 780000 ≤ x := by
    apply (Real.le_sqrt (by norm_num) hn0.le).mpr
    linarith
  have hx0 : 0 < x := by linarith
  have hx2 : x^2 = N := Real.sq_sqrt hn0.le
  have ht := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0 : ℝ) < 1048576))
  rw [Real.log_div hx0.ne' (by norm_num)] at ht
  have hc : Real.log 1048576 ≤ 14 := by
    rw [show (1048576 : ℝ) = 2^20 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have he : Real.log N = 2 * Real.log x := by rw [← hx2, Real.log_pow]; norm_num
  have hl : Real.log N + Real.log 3 ≤ x/25000 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hl0 : 0 ≤ Real.log N + Real.log 3 := by
    exact add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  apply (div_le_iff₀ hn0).mpr
  linarith only [pow_le_pow_left₀ hl0 hl 2, hx2, sq_nonneg (Real.log 3)]

theorem of_central {N : ℕ} (hN : 625001627654 ≤ N) (he : Even N) (h3 : ¬ 3 ∣ N)
    (h : 1/4 + 1/625000000 ≤ (∑ m ∈ central N, pair N m) / N) :
    1/4 ≤ mass N := by
  linarith [central_bound (by omega : 8 ≤ N) he h3, deletion_budget hN]

def MomentEstimate : Prop :=
  ∀ (N : ℕ) [NeZero N], 625001627654 ≤ N → Even N → ¬ 3 ∣ N → LocalGRH N →
    FiniteEstimate N

/-- Equivalence only. A bound on the finite odd moments is still required. -/
theorem frozen_iff : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let mass : ℕ → ℝ := fun N =>
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m => m.Coprime N ∧
        (3*N ≤ 8*m ∧ 8*m ≤ 5*N) ∧ m % 3 = (2*N) % 3),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N-m)) / N
    ∀ N : ℕ, 625001627654 ≤ N → Even N → ¬ 3 ∣ N →
      localGRH N → (1/4 : ℝ) ≤ mass N) ↔ MomentEstimate := by
  constructor
  · intro h N inst hN he h3 hg
    exact (mass_iff_estimate (by omega : 8 ≤ N) he hg).mp (h N hN he h3 hg)
  · intro h
    dsimp only
    intro N hN he h3 hg
    let : NeZero N := ⟨by omega⟩
    exact (mass_iff_estimate (by omega : 8 ≤ N) he hg).mpr (h N hN he h3 hg)

/-! Formal two-sided obstruction: proving the target yields central Binary Goldbach
for all eligible N under localGRH N, while refuting it implies the Riemann Hypothesis. -/

def TargetStatement : Prop := (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let mass : ℕ → ℝ := fun N =>
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m => m.Coprime N ∧
        (3*N ≤ 8*m ∧ 8*m ≤ 5*N) ∧ m % 3 = (2*N) % 3),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N-m)) / N
    ∀ N : ℕ, 625001627654 ≤ N → Even N → ¬ 3 ∣ N →
      localGRH N → (1/4 : ℝ) ≤ mass N)

def primePowers (N : ℕ) : Finset ℕ :=
  ((Icc 2 (Nat.log 2 N)) ×ˢ (range (Nat.sqrt N + 1))).image (fun x => x.2 ^ x.1)

theorem card_primePowers (N : ℕ) :
    (primePowers N).card ≤ Nat.log 2 N * (Nat.sqrt N + 1) := by
  unfold primePowers
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Finset.card_range]
  gcongr
  omega

theorem mem_primePowers {N m : ℕ} (hmN : m < N) (hΛ : vonMangoldt m ≠ 0)
    (hnp : ¬ m.Prime) : m ∈ primePowers N := by
  rw [Ne, vonMangoldt_eq_zero_iff, not_not, isPrimePow_nat_iff] at hΛ
  obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst this
    exact hnp (by simpa using hp)
  unfold primePowers
  rw [Finset.mem_image]
  refine ⟨(k, p), ?_, rfl⟩
  have hp2 := hp.two_le
  have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
  have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  refine ⟨⟨hk2, Nat.le_log_of_pow_le (by norm_num) (by omega)⟩, ?_⟩
  have : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
  omega

theorem nonprime_selected_le {N : ℕ} (hN : 4 ≤ N) :
    ∑ m ∈ (selected N).filter (fun m => ¬ (m.Prime ∧ (N - m).Prime)),
        vonMangoldt m * vonMangoldt (N - m) ≤
      2 * ((Nat.log 2 N * (Nat.sqrt N + 1) : ℕ) : ℝ) * (Real.log N) ^ 2 := by
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hΛle : ∀ m, m ≤ N → vonMangoldt m ≤ Real.log N := fun m hm =>
    vonMangoldt_le_log.trans (by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp [hlogN]
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hm))
  set g : ℕ → ℝ := fun m => (Real.log N) ^ 2 *
    ((if m ∈ primePowers N then 1 else 0) + (if N - m ∈ primePowers N then 1 else 0)) with hg
  have hterm : ∀ m ∈ (selected N).filter (fun m => ¬ (m.Prime ∧ (N - m).Prime)),
      vonMangoldt m * vonMangoldt (N - m) ≤ g m := by
    intro m hm
    obtain ⟨hms, hnp⟩ := Finset.mem_filter.mp hm
    obtain ⟨⟨hm1, hmN⟩, _, _, _⟩ := selected_iff.mp hms
    have a0 : 0 ≤ vonMangoldt m := vonMangoldt_nonneg
    have b0 : 0 ≤ vonMangoldt (N - m) := vonMangoldt_nonneg
    have a1 := hΛle m hmN.le
    have b1 := hΛle (N - m) (Nat.sub_le N m)
    by_cases ha : vonMangoldt m = 0
    · rw [ha, zero_mul]; simp only [hg]; positivity
    by_cases hb : vonMangoldt (N - m) = 0
    · rw [hb, mul_zero]; simp only [hg]; positivity
    have hone : 1 ≤ (if m ∈ primePowers N then (1 : ℝ) else 0) +
        (if N - m ∈ primePowers N then 1 else 0) := by
      rcases not_and_or.mp hnp with h | h
      · rw [ite_eq_left (mem_primePowers hmN ha h)]
        split_ifs <;> norm_num
      · rw [ite_eq_left (mem_primePowers (by omega) hb h)]
        split_ifs <;> norm_num
    have hab : vonMangoldt m * vonMangoldt (N - m) ≤ (Real.log N) ^ 2 := by
      rw [sq]; exact mul_le_mul a1 b1 b0 hlogN
    calc vonMangoldt m * vonMangoldt (N - m) ≤ (Real.log N) ^ 2 * 1 := by linarith
      _ ≤ g m := by simp only [hg]; exact mul_le_mul_of_nonneg_left hone (sq_nonneg _)
  have hg0 : ∀ m, 0 ≤ g m := fun m => by simp only [hg]; positivity
  have hsub : (selected N).filter (fun m => ¬ (m.Prime ∧ (N - m).Prime)) ⊆ Ico 1 N := by
    intro m hm
    obtain ⟨⟨hm1, hmN⟩, _, _, _⟩ := selected_iff.mp (Finset.mem_filter.mp hm).1
    exact mem_Ico.mpr ⟨hm1, hmN⟩
  have hc1 : ((Ico 1 N).filter (fun m => m ∈ primePowers N)).card ≤ (primePowers N).card :=
    Finset.card_le_card (fun m hm => (Finset.mem_filter.mp hm).2)
  have hc2 : ((Ico 1 N).filter (fun m => N - m ∈ primePowers N)).card ≤ (primePowers N).card := by
    apply Finset.card_le_card_of_injOn (fun m => N - m)
    · intro m hm; exact (Finset.mem_filter.mp hm).2
    · intro x hx y hy hxy
      have := (mem_Ico.mp (Finset.mem_filter.mp hx).1).2
      have := (mem_Ico.mp (Finset.mem_filter.mp hy).1).2
      simp only at hxy; omega
  have hcp := card_primePowers N
  calc ∑ m ∈ (selected N).filter (fun m => ¬ (m.Prime ∧ (N - m).Prime)),
          vonMangoldt m * vonMangoldt (N - m)
      ≤ ∑ m ∈ (selected N).filter (fun m => ¬ (m.Prime ∧ (N - m).Prime)), g m :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Ico 1 N, g m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hg0 m)
    _ = (Real.log N) ^ 2 * ((((Ico 1 N).filter (fun m => m ∈ primePowers N)).card : ℝ) +
          (((Ico 1 N).filter (fun m => N - m ∈ primePowers N)).card : ℝ)) := by
          simp only [hg, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole]
    _ ≤ (Real.log N) ^ 2 * (((Nat.log 2 N * (Nat.sqrt N + 1) : ℕ) : ℝ) +
          ((Nat.log 2 N * (Nat.sqrt N + 1) : ℕ) : ℝ)) := by
          gcongr
          · exact_mod_cast hc1.trans hcp
          · exact_mod_cast hc2.trans hcp
    _ = 2 * ((Nat.log 2 N * (Nat.sqrt N + 1) : ℕ) : ℝ) * (Real.log N) ^ 2 := by ring

theorem prime_power_budget {N : ℕ} (hN : 625001627654 ≤ N) :
    2 * ((Nat.log 2 N * (Nat.sqrt N + 1) : ℕ) : ℝ) * (Real.log N) ^ 2 ≤ (1 / 10 : ℝ) * N := by
  have hn : (625001627654 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  set x := Real.sqrt N
  set w := Real.sqrt x
  set z := Real.sqrt w
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = N := Real.sq_sqrt hn0.le
  have hw2 : w ^ 2 = x := Real.sq_sqrt hx0
  have hz2 : z ^ 2 = w := Real.sq_sqrt hw0
  have hz4 : z ^ 4 = x := by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz2, hw2]
  have hz8 : z ^ 8 = N := by rw [show z ^ 8 = (z ^ 4) ^ 2 by ring, hz4, hx2]
  have hz29 : (29 : ℝ) ≤ z := by
    by_contra! h
    have hpow : z ^ 8 < (29 : ℝ) ^ 8 := pow_lt_pow_left₀ h hz0 (by norm_num)
    norm_num at hpow
    linarith
  have hz_pos : 0 < z := by linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos hz_pos (by norm_num : (0 : ℝ) < 32))
  rw [Real.log_div hz_pos.ne' (by norm_num)] at ht
  have hlog32 : Real.log 32 ≤ 3.47 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlogz : Real.log z ≤ (117 / 1000 : ℝ) * z := by linarith
  have hlogN_eq : Real.log (N : ℝ) = 8 * Real.log z := by
    rw [← hz8, Real.log_pow]; norm_num
  have hlogN : Real.log (N : ℝ) ≤ (94 / 100 : ℝ) * z := by linarith
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hnatlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hnatlog : (Nat.log 2 N : ℝ) ≤ (145 / 100 : ℝ) * ((94 / 100 : ℝ) * z) := by
    have h2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnl0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ z ^ 4 := by
    have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ N := by rw [sq]; exact_mod_cast Nat.sqrt_le N
    have hsq' : (Nat.sqrt N : ℝ) ^ 2 ≤ (z ^ 4) ^ 2 := by nlinarith
    have hs0 : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
    have hz40 : 0 ≤ z ^ 4 := by positivity
    nlinarith
  have h1_le : (1 : ℝ) ≤ (1 / 1000 : ℝ) * z ^ 4 := by
    have : (29 : ℝ) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) hz29 4
    norm_num at this
    linarith
  have hsqrt1 : (Nat.sqrt N : ℝ) + 1 ≤ (1001 / 1000 : ℝ) * z ^ 4 := by linarith
  have hcast : 2 * ((Nat.log 2 N * (Nat.sqrt N + 1) : ℕ) : ℝ) * (Real.log N) ^ 2 =
      2 * (Nat.log 2 N : ℝ) * ((Nat.sqrt N : ℝ) + 1) * (Real.log N) ^ 2 := by
    push_cast; ring
  rw [hcast]
  have hstep1 : 2 * (Nat.log 2 N : ℝ) * ((Nat.sqrt N : ℝ) + 1) * (Real.log N) ^ 2 ≤
      2 * ((145 / 100 : ℝ) * ((94 / 100 : ℝ) * z)) * ((1001 / 1000 : ℝ) * z ^ 4) *
        ((94 / 100 : ℝ) * z) ^ 2 := by
    gcongr
  have hstep2 : 2 * ((145 / 100 : ℝ) * ((94 / 100 : ℝ) * z)) * ((1001 / 1000 : ℝ) * z ^ 4) *
      ((94 / 100 : ℝ) * z) ^ 2 ≤ (29 / 10 : ℝ) * z ^ 7 := by
    have hz70 : 0 ≤ z ^ 7 := by positivity
    nlinarith
  have hstep3 : (29 / 10 : ℝ) * z ^ 7 ≤ (1 / 10 : ℝ) * z ^ 8 := by
    have hz70 : 0 ≤ z ^ 7 := by positivity
    nlinarith
  linarith [hz8]

theorem mass_implies_prime_pair_mass {N : ℕ} (hN : 625001627654 ≤ N) (hm : 1 / 4 ≤ mass N) :
    (3 / 20 : ℝ) * N ≤ ∑ m ∈ (selected N).filter (fun m => m.Prime ∧ (N - m).Prime),
      vonMangoldt m * vonMangoldt (N - m) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have htot : (1 / 4 : ℝ) * N ≤ ∑ m ∈ selected N, vonMangoldt m * vonMangoldt (N - m) := by
    rw [mass] at hm
    exact (le_div_iff₀ hN0).mp hm
  have hsplit : ∑ m ∈ selected N, vonMangoldt m * vonMangoldt (N - m) =
      (∑ m ∈ (selected N).filter (fun m => m.Prime ∧ (N - m).Prime),
        vonMangoldt m * vonMangoldt (N - m)) +
      (∑ m ∈ (selected N).filter (fun m => ¬ (m.Prime ∧ (N - m).Prime)),
        vonMangoldt m * vonMangoldt (N - m)) := by
    simpa only [Finset.filter_not] using
      (Finset.sum_filter_add_sum_filter_not (selected N)
        (fun m => m.Prime ∧ (N - m).Prime)
        (fun m => vonMangoldt m * vonMangoldt (N - m))).symm
  have hnp := (nonprime_selected_le (by omega : 4 ≤ N)).trans (prime_power_budget hN)
  linarith

theorem mass_implies_central_goldbach_pair {N : ℕ} (hN : 625001627654 ≤ N)
    (hm : 1 / 4 ≤ mass N) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N ∧
      3 * N ≤ 8 * p ∧ 8 * p ≤ 5 * N ∧ p % 3 = (2 * N) % 3 := by
  have hpos : (0 : ℝ) < ∑ m ∈ (selected N).filter (fun m => m.Prime ∧ (N - m).Prime),
      vonMangoldt m * vonMangoldt (N - m) := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    linarith [mass_implies_prime_pair_mass hN hm]
  obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨hps, hp1, hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨⟨_, hpN⟩, _, ⟨hl, hu⟩, hmod⟩ := selected_iff.mp hps
  exact ⟨p, N - p, hp1, hp2, by omega, hl, hu, hmod⟩

theorem target_implies_central_prime_pair_mass (hT : TargetStatement) :
    ∀ N : ℕ, 625001627654 ≤ N → Even N → ¬ 3 ∣ N → LocalGRH N →
      (3 / 20 : ℝ) * N ≤ ∑ m ∈ (selected N).filter (fun m => m.Prime ∧ (N - m).Prime),
        vonMangoldt m * vonMangoldt (N - m) := by
  intro N hN he h3 hg
  exact mass_implies_prime_pair_mass hN (hT N hN he h3 hg)

theorem target_implies_binary_goldbach_mod3 (hT : TargetStatement) :
    ∀ N : ℕ, 625001627654 ≤ N → Even N → ¬ 3 ∣ N → LocalGRH N →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N ∧
        3 * N ≤ 8 * p ∧ 8 * p ≤ 5 * N ∧ p % 3 = (2 * N) % 3 := by
  intro N hN he h3 hg
  exact mass_implies_central_goldbach_pair hN (hT N hN he h3 hg)

theorem target_implies_grh_binary_goldbach_not_dvd_three (hT : TargetStatement) :
    (∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (z : ℂ),
        0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
      ∀ N : ℕ, 625001627654 ≤ N → Even N → ¬ 3 ∣ N →
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N := by
  intro hGRH N hN he h3
  have hg : LocalGRH N := fun d _ _ χ _ z hz0 hz1 hL => hGRH d χ z hz0 hz1 hL
  obtain ⟨p, q, hp, hq, hpq, _, _, _⟩ := target_implies_binary_goldbach_mod3 hT N hN he h3 hg
  exact ⟨p, q, hp, hq, hpq⟩

theorem localGRH_implies_riemann_hypothesis {N : ℕ} (_hN : 1 ≤ N) (hg : LocalGRH N) :
    ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → z.re = 1 / 2 := by
  intro z hz0 hz1 hzeta
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive := DirichletCharacter.conductor_one
  have hL : (1 : DirichletCharacter ℂ 1).LFunction z = 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzeta
  exact hg 1 inferInstance (one_dvd N) 1 hprim z hz0 hz1 hL

theorem not_target_implies_riemann_hypothesis :
    ¬ TargetStatement →
      ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → z.re = 1 / 2 := by
  intro hnt
  unfold TargetStatement at hnt
  dsimp only at hnt
  push Not at hnt
  obtain ⟨N, hN, _, _, hg, _⟩ := hnt
  exact localGRH_implies_riemann_hypothesis (by omega : 1 ≤ N) hg

end
end Conjectures.Goldbach.AlpogeLiLiuNineHarmonicZeroMod3Unit_aux
