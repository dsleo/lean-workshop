import Hciz.Statements
import Hciz.Steklov

/-!
# The boundary measures

At the end points the averaged particles sit close to the quantiles, and both satisfy the cubic constraint
between gaps and pressure.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

/-- A boundary measure with a measurable density `r`, concentrated on `[-R, R]`. -/
structure Bdy (μ : Measure ℝ) (R : ℝ) (r : ℝ → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  pos : 0 < R
  meas : Measurable r
  nonneg : ∀ x, 0 ≤ r x
  cube : Integrable fun x ↦ r x ^ 3
  eq_law : μ = law (fun _ ↦ r) 0
  left : ∀ x < -R, μ.real (Iic x) = 0
  right : ∀ x, R ≤ x → μ.real (Iic x) = 1

theorem IsBoundary.exists_bdy {μ : Measure ℝ} (h : IsBoundary μ) : ∃ R₀ r, ∀ R ≥ R₀, Bdy μ R r := by
  obtain ⟨K, hK, hKμ⟩ := h.compact_support
  obtain ⟨r, hr0, hr3, hr⟩ := h.density
  have := h.isProbabilityMeasure
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  have hr' := hr3.aestronglyMeasurable
  set s : ℝ → ℝ := fun x ↦ max 0 (hr'.mk r x) with hs
  have hae : r =ᵐ[volume] s := hr'.ae_eq_mk.mono fun x hx ↦ by
    rw [hs]; simp only; rw [← hx, max_eq_right (hr0 x)]
  have hsm : Measurable s := measurable_const.max hr'.stronglyMeasurable_mk.measurable
  refine ⟨max R₀ 1, s, fun R hR ↦ ⟨this, by linarith [le_max_right R₀ 1], hsm, fun x ↦ le_max_left _ _,
    ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have h3 := (memLp_congr_ae hae).1 hr3
    have := h3.integrable_norm_rpow (by norm_num) (by norm_num)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    have h0 : 0 ≤ s x := le_max_left _ _
    simp only [Real.norm_of_nonneg h0, ENNReal.toReal_ofNat]
    exact_mod_cast Real.rpow_natCast (s x) 3
  · rw [hr]
    exact withDensity_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
  · refine (measureReal_eq_zero_iff).2 (measure_mono_null (fun y hy ↦ ?_) hKμ)
    intro hyK
    have := hR₀ hyK
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at this
    have : y ≤ x := hy
    linarith [le_max_left R₀ 1]
  · rw [measureReal_def, prob_compl_eq_zero_iff measurableSet_Iic |>.1, ENNReal.toReal_one]
    refine measure_mono_null (fun y hy ↦ ?_) hKμ
    intro hyK
    have := hR₀ hyK
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at this
    have : x < y := not_le.1 hy
    linarith [le_max_left R₀ 1]

theorem measurable_uncurry_const {r : ℝ → ℝ} (hr : Measurable r) :
    Measurable (Function.uncurry fun _ : ℝ ↦ r) := hr.comp measurable_snd

/-- The cubic constraint for a gap measured through the distribution function. -/
theorem cub_cdf {ρ : ℝ → ℝ → ℝ} (hρ : Measurable (Function.uncurry ρ)) {t : ℝ}
    [IsProbabilityMeasure (law ρ t)] (h0 : ∀ x, 0 ≤ ρ t x) (h3 : Integrable fun x ↦ ρ t x ^ 3)
    {K : ℝ → ℝ} (hK : Continuous K) (hK0 : ∀ ω, 0 ≤ K ω) (hK1 : ∀ ω, K ω ≤ 1)
    (hi : Integrable fun x ↦ K ((law ρ t).real (Iic x))) :
    Cub (∫ ω in (0 : ℝ)..1, K ω) (∫ x, K ((law ρ t).real (Iic x)))
      (∫ x, K ((law ρ t).real (Iic x)) * ρ t x ^ 3) := by
  have hac : law ρ t ≪ volume := withDensity_absolutelyContinuous _ _
  have hm : Measurable fun x ↦ K ((law ρ t).real (Iic x)) := hK.measurable.comp (measurable_cdfReal _)
  have hb : ∀ x, ‖K ((law ρ t).real (Iic x))‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg (hK0 _)]; exact hK1 _
  have hρi : Integrable (ρ t) := by
    refine ⟨(hρ.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    have := measure_univ (μ := law ρ t)
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this]; exact ENNReal.one_lt_top
  rw [← integral_comp_cdf hac hK, integral_law hρ h0]
  exact cub_integral (ae_of_all _ fun x ↦ hK0 _) (ae_of_all _ h0) hi
    (hρi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb)) (h3.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb))

/-- The position of particle `i` averaged over the mass variable. -/
noncomputable def center (μ : Measure ℝ) (R : ℝ) (n i : ℕ) : ℝ := R - ∫ x in (-R)..R, Psi n i (μ.real (Iic x))

namespace Bdy

variable {μ : Measure ℝ} {R : ℝ} {r : ℝ → ℝ} {N : ℕ}

theorem absCont (h : Bdy μ R r) : μ ≪ volume := h.eq_law ▸ withDensity_absolutelyContinuous _ _

theorem intervalIntegrable_Psi (h : Bdy μ R r) (n i : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ Psi n i (μ.real (Iic x))) volume a b := by
  have := h.prob
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    ((continuous_Psi n i).measurable.comp (measurable_cdfReal μ)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simp only
  rw [Real.norm_of_nonneg (Psi_nonneg _ _ _), norm_one]; exact Psi_le_one _ _ _

/-- A function of the distribution function that vanishes at `0` and `1` is integrable. -/
theorem integrable_comp (h : Bdy μ R r) {K : ℝ → ℝ} (hK : Continuous K) (hK1 : ∀ ω, |K ω| ≤ 1)
    (h0 : K 0 = 0) (h1 : K 1 = 0) : Integrable (fun x ↦ K (μ.real (Iic x))) ∧
    ∫ x, K (μ.real (Iic x)) = ∫ x in (-R)..R, K (μ.real (Iic x)) := by
  have := h.prob
  have hz : ∀ x, x ∉ Ico (-R) R → K (μ.real (Iic x)) = 0 := fun x hx ↦ by
    by_cases c : x < -R
    · rw [h.left x c, h0]
    · rw [h.right x (not_lt.1 fun h' ↦ hx ⟨not_lt.1 c, h'⟩), h1]
  have hm : Measurable fun x ↦ K (μ.real (Iic x)) := hK.measurable.comp (measurable_cdfReal μ)
  constructor
  · rw [← integrableOn_iff_integrable_of_support_subset (s := Ico (-R) R)
      (fun x hx ↦ by by_contra c; exact hx (hz x c))]
    exact Measure.integrableOn_of_bounded (M := 1) (by simp) hm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ hK1 _)
  · rw [intervalIntegral.integral_of_le (by linarith [h.pos]), integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo, setIntegral_eq_integral_of_forall_compl_eq_zero hz]

theorem Psi_zero {n i : ℕ} (hi : 1 ≤ i) : Psi n i 0 = 0 :=
  Psi_eq_zero (by have : (1 : ℝ) ≤ i := by exact_mod_cast hi
                  linarith)

theorem Psi_one {n i : ℕ} (hi : i + 1 ≤ n) : Psi n i 1 = 1 :=
  Psi_eq_one (by have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
                 linarith)

theorem gap_facts {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + 2 ≤ n) :
    Continuous (fun ω ↦ Psi n i ω - Psi n (i + 1) ω) ∧ (∀ ω, 0 ≤ Psi n i ω - Psi n (i + 1) ω) ∧
    (∀ ω, Psi n i ω - Psi n (i + 1) ω ≤ 1) ∧ Psi n i 0 - Psi n (i + 1) 0 = 0 ∧
    Psi n i 1 - Psi n (i + 1) 1 = 0 :=
  ⟨(continuous_Psi n i).sub (continuous_Psi n (i + 1)), fun ω ↦ sub_nonneg.2 (Psi_succ_le n i ω),
    fun ω ↦ by linarith [Psi_le_one n i ω, Psi_nonneg n (i + 1) ω],
    by rw [Psi_zero h1, Psi_zero (by omega)]; ring, by rw [Psi_one (by omega), Psi_one (by omega)]; ring⟩

/-- The gaps between the averaged particles. -/
theorem pos_gap (h : Bdy μ R r) {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + 2 ≤ n) :
    Integrable (fun x ↦ Psi n i (μ.real (Iic x)) - Psi n (i + 1) (μ.real (Iic x))) ∧
    center μ R n (i + 1) - center μ R n i = ∫ x, (Psi n i (μ.real (Iic x)) - Psi n (i + 1) (μ.real (Iic x))) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gap_facts h1 h2
  obtain ⟨k1, k2⟩ := h.integrable_comp g1 (fun ω ↦ by rw [abs_of_nonneg (g2 ω)]; exact g3 ω) g4 g5
  refine ⟨k1, ?_⟩
  rw [k2, intervalIntegral.integral_sub (h.intervalIntegrable_Psi _ _ _ _) (h.intervalIntegrable_Psi _ _ _ _),
    center, center]
  ring

/-- The averaged particles satisfy the cubic constraint. -/
theorem pos_cub (h : Bdy μ R r) {i : ℕ} (hi : i ∈ Finset.Ico 1 N) :
    center μ R (N + 1) i ≤ center μ R (N + 1) (i + 1) ∧
    Cub (1 / (N + 1)) (center μ R (N + 1) (i + 1) - center μ R (N + 1) i)
      (∫ x, (Psi (N + 1) i (μ.real (Iic x)) - Psi (N + 1) (i + 1) (μ.real (Iic x))) * r x ^ 3) := by
  have := h.prob
  rw [Finset.mem_Ico] at hi
  obtain ⟨g1, g2, g3, g4, g5⟩ := gap_facts (n := N + 1) hi.1 (by omega)
  obtain ⟨k1, k2⟩ := h.pos_gap (n := N + 1) hi.1 (by omega)
  have hp : IsProbabilityMeasure (law (fun _ ↦ r) 0) := h.eq_law ▸ h.prob
  have hc := cub_cdf (measurable_uncurry_const h.meas) (t := 0) h.nonneg h.cube g1 g2 g3
    (by rw [← h.eq_law]; exact k1)
  rw [← h.eq_law, integral_Psi_sub hi.1 (by omega), ← k2] at hc
  refine ⟨sub_nonneg.1 (k2 ▸ integral_nonneg fun x ↦ g2 _), by simpa using hc⟩

/-- The pressures of the averaged particles add up to at most `∫ r³`. -/
theorem sum_end_pres_le (h : Bdy μ R r) :
    ∑ i ∈ Finset.Ico 1 N, ∫ x, (Psi (N + 1) i (μ.real (Iic x)) - Psi (N + 1) (i + 1) (μ.real (Iic x))) * r x ^ 3 ≤
      ∫ x, r x ^ 3 := by
  have := h.prob
  have hi : ∀ i ∈ Finset.Ico 1 N, Integrable fun x ↦
      (Psi (N + 1) i (μ.real (Iic x)) - Psi (N + 1) (i + 1) (μ.real (Iic x))) * r x ^ 3 := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    obtain ⟨g1, g2, g3, -, -⟩ := gap_facts (n := N + 1) hi.1 (by omega)
    exact h.cube.bdd_mul (c := 1) (g1.measurable.comp (measurable_cdfReal μ)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Function.comp, Real.norm_of_nonneg (g2 _)] using g3 _)
  rw [← integral_finsetSum _ hi]
  refine integral_mono (integrable_finsetSum _ hi) h.cube fun x ↦ ?_
  simp only
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (pow_nonneg (h.nonneg x) 3) (sum_Psi_sub_le _ _ _)

section quantiles

variable {q : ℕ → ℝ}

theorem cdf_grid (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    μ.real (Iic (q i)) = i / (N + 1) := by
  rw [measureReal_def, hq i hi, ENNReal.toReal_ofReal (by positivity)]

theorem cdf_mono (h : Bdy μ R r) {x y : ℝ} (hxy : x ≤ y) : μ.real (Iic x) ≤ μ.real (Iic y) := by
  have := h.prob
  exact measureReal_mono (Iic_subset_Iic.2 hxy)

theorem lt_of_cdf_lt (h : Bdy μ R r) {x y : ℝ} (hxy : μ.real (Iic x) < μ.real (Iic y)) : x < y := by
  by_contra c; exact absurd (h.cdf_mono (not_lt.1 c)) (not_le.2 hxy)

/-- The quantiles completed by the end points `-R` and `R`. -/
noncomputable def ext (N : ℕ) (R : ℝ) (q : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then -R else if i ≤ N then q i else R

/-- Left of the grid point `i` the distribution function is at most `i / (N + 1)`. -/
theorem cdf_le_of_lt_ext (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) {i : ℕ} (hi : i ≤ N + 1) {x : ℝ}
    (hx : x < ext N R q i) : (N + 1) * μ.real (Iic x) ≤ i := by
  have := h.prob
  have hN : (0 : ℝ) < N + 1 := by positivity
  unfold ext at hx
  split_ifs at hx with c1 c2
  · rw [h.left x hx]; simp
  · have := h.cdf_mono hx.le
    rw [h.cdf_grid hq (Finset.mem_Icc.2 ⟨by omega, c2⟩), le_div_iff₀ hN] at this
    linarith
  · have e : i = N + 1 := by omega
    have : μ.real (Iic x) ≤ 1 := measureReal_le_one
    rw [e]; push_cast; nlinarith

/-- Right of the grid point `i` the distribution function is at least `i / (N + 1)`. -/
theorem le_cdf_of_ext_le (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) {i : ℕ} (hi : i ≤ N + 1) {x : ℝ}
    (hx : ext N R q i ≤ x) : (i : ℝ) ≤ (N + 1) * μ.real (Iic x) := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  unfold ext at hx
  split_ifs at hx with c1 c2
  · rw [c1]; have : 0 ≤ μ.real (Iic x) := measureReal_nonneg
    push_cast; positivity
  · have := h.cdf_mono hx
    rw [h.cdf_grid hq (Finset.mem_Icc.2 ⟨by omega, c2⟩), div_le_iff₀ hN] at this
    linarith
  · have e : i = N + 1 := by omega
    rw [h.right x hx, e]; push_cast; linarith

theorem ext_mem (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) (i : ℕ) : ext N R q i ∈ Icc (-R) R := by
  have hR := h.pos
  have hN : (0 : ℝ) < N + 1 := by positivity
  unfold ext
  split_ifs with c1 c2
  · simp; linarith
  · have e := h.cdf_grid hq (Finset.mem_Icc.2 ⟨by omega, c2⟩)
    have i0 : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero c1
    have i1 : (i : ℝ) ≤ N := by exact_mod_cast c2
    constructor
    · by_contra c
      rw [h.left _ (not_le.1 c)] at e
      have : (0 : ℝ) < i / (N + 1) := by positivity
      linarith
    · by_contra c
      rw [h.right _ (not_le.1 c).le, eq_div_iff hN.ne'] at e
      linarith
  · simp; linarith

theorem ext_mono (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) : Monotone (ext N R q) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  by_cases c0 : i = 0
  · rw [show ext N R q i = -R by simp [ext, c0]]; exact (h.ext_mem hq _).1
  by_cases c1 : i + 1 ≤ N
  · have hN : (0 : ℝ) < N + 1 := by positivity
    have a1 : i ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have a2 : i + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨by omega, c1⟩
    have e : ∀ j ∈ Finset.Icc 1 N, ext N R q j = q j := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; simp [ext, show j ≠ 0 by omega, hj.2]
    rw [e _ a1, e _ a2]
    refine (h.lt_of_cdf_lt ?_).le
    rw [h.cdf_grid hq a1, h.cdf_grid hq a2]
    gcongr; push_cast; linarith
  · rw [show ext N R q (i + 1) = R by simp [ext, c1]]; exact (h.ext_mem hq _).2

theorem ext_eq (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : ext N R q i = q i := by
  rw [Finset.mem_Icc] at hi; simp [ext, show i ≠ 0 by omega, hi.2]

/-- The averaged particle `i` lies between the quantiles `i - 1` and `i + 1`. -/
theorem pos_mem (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    center μ R (N + 1) i ∈ Icc (ext N R q (i - 1)) (ext N R q (i + 1)) := by
  have hR := h.pos
  have hi' := Finset.mem_Icc.1 hi
  have hii := h.intervalIntegrable_Psi (N + 1) i
  obtain ⟨l0, l1⟩ := h.ext_mem hq (i - 1)
  obtain ⟨u0, u1⟩ := h.ext_mem hq (i + 1)
  have cast1 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub hi'.1]; simp
  have hz : ∫ x in (-R)..(ext N R q (i - 1)), Psi (N + 1) i (μ.real (Iic x)) = 0 := by
    rw [intervalIntegral.integral_of_le l0, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ Psi_eq_zero ?_
    have := h.cdf_le_of_lt_ext hq (by omega) hx.2
    rw [cast1] at this; push_cast; exact this
  have ho : ∫ x in (ext N R q (i + 1))..R, Psi (N + 1) i (μ.real (Iic x)) = R - ext N R q (i + 1) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 1), intervalIntegral.integral_const, smul_eq_mul, mul_one]
    intro x hx
    rw [uIcc_of_le u1] at hx
    have := h.le_cdf_of_ext_le hq (by omega) hx.1
    exact Psi_eq_one (by push_cast at this ⊢; exact this)
  unfold center
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ (ext N R q (i - 1))) (hii _ _), hz]
    have := intervalIntegral.integral_mono_on l1 (hii _ _) (intervalIntegrable_const (c := (1 : ℝ)))
      fun x _ ↦ Psi_le_one (N + 1) i _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ (ext N R q (i + 1))) (hii _ _), ho]
    have := intervalIntegral.integral_nonneg (μ := volume) u0 fun x _ ↦ Psi_nonneg (N + 1) i (μ.real (Iic x))
    linarith

/-- The averaged particles are close to the quantiles, uniformly in the number of particles. -/
theorem sum_sq_pos_sub_le (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) :
    ∑ i ∈ Finset.Icc 1 N, (center μ R (N + 1) i - q i) ^ 2 ≤ 8 * R ^ 2 := by
  have hR := h.pos
  have hm := h.ext_mono hq
  have h1 : ∀ i ∈ Finset.Icc 1 N, (center μ R (N + 1) i - q i) ^ 2 ≤
      2 * R * (ext N R q (i + 1) - ext N R q (i - 1)) := by
    intro i hi
    obtain ⟨p1, p2⟩ := h.pos_mem hq hi
    have e1 : ext N R q (i - 1) ≤ q i := ext_eq (R := R) (q := q) i hi ▸ hm (Nat.sub_le i 1)
    have e2 : q i ≤ ext N R q (i + 1) := ext_eq (R := R) (q := q) i hi ▸ hm (Nat.le_succ i)
    have b1 := (h.ext_mem hq (i - 1)).1
    have b2 := (h.ext_mem hq (i + 1)).2
    have : |center μ R (N + 1) i - q i| ≤ ext N R q (i + 1) - ext N R q (i - 1) := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← sq_abs]
    nlinarith [abs_nonneg (center μ R (N + 1) i - q i)]
  have h2 : ∀ M : ℕ, ∑ i ∈ Finset.Icc 1 M, (ext N R q (i + 1) - ext N R q (i - 1)) =
      ext N R q (M + 1) + ext N R q M - ext N R q 1 - ext N R q 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, h2]
  have := (h.ext_mem hq (N + 1)).2
  have := (h.ext_mem hq N).2
  have := (h.ext_mem hq 1).1
  have := (h.ext_mem hq 0).1
  nlinarith

/-- The quantiles satisfy the cubic constraint. -/
theorem grid_cub (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) {i : ℕ} (hi : i ∈ Finset.Ico 1 N) :
    q i ≤ q (i + 1) ∧ Cub (1 / (N + 1)) (q (i + 1) - q i) (∫ x in (q i)..(q (i + 1)), r x ^ 3) := by
  have := h.prob
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [Finset.mem_Ico] at hi
  have a1 : i ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have a2 : i + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hle : q i ≤ q (i + 1) := by
    rw [← ext_eq (R := R) (q := q) i a1, ← ext_eq (R := R) (q := q) _ a2]; exact h.ext_mono hq (Nat.le_succ i)
  have hr : Integrable r := by
    refine ⟨h.meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h.nonneg)]
    have := measure_univ (μ := μ)
    rw [h.eq_law, law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this]; exact ENNReal.one_lt_top
  have hm : ∫ x in Ioc (q i) (q (i + 1)), r x = 1 / (N + 1) := by
    have e1 : μ.real (Ioc (q i) (q (i + 1))) = 1 / (N + 1) := by
      rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hle) measurableSet_Iic, h.cdf_grid hq a1,
        h.cdf_grid hq a2]
      push_cast; ring
    rw [← e1, measureReal_def, h.eq_law, law, withDensity_apply _ measurableSet_Ioc,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h.nonneg) h.meas.aestronglyMeasurable]
  refine ⟨hle, ?_⟩
  have := cub_integral (m := volume.restrict (Ioc (q i) (q (i + 1)))) (K := fun _ ↦ 1) (r := r)
    (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ h.nonneg) (integrable_const _)
    (by simpa only [one_mul] using hr.restrict) (by simpa only [one_mul] using h.cube.restrict)
  simp only [one_mul] at this
  rw [hm, integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hle, smul_eq_mul,
    mul_one, ← intervalIntegral.integral_of_le hle] at this
  exact this

/-- The pressures of the quantiles add up to at most `∫ r³`. -/
theorem sum_grid_pres_le (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) :
    ∑ i ∈ Finset.Ico 1 N, ∫ x in (q i)..(q (i + 1)), r x ^ 3 ≤ ∫ x, r x ^ 3 := by
  have h0 : ∀ x, 0 ≤ r x ^ 3 := fun x ↦ pow_nonneg (h.nonneg x) 3
  rcases Nat.lt_or_ge N 1 with hN | hN
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; exact integral_nonneg h0
  · rw [intervalIntegral.sum_integral_adjacent_intervals_Ico hN fun k _ ↦ h.cube.intervalIntegrable,
      intervalIntegral.integral_of_le ?_]
    · exact setIntegral_le_integral h.cube (ae_of_all _ h0)
    · rw [← ext_eq (R := R) (q := q) 1 (Finset.mem_Icc.2 ⟨le_rfl, hN⟩), ← ext_eq (R := R) (q := q) N (Finset.mem_Icc.2 ⟨hN, le_rfl⟩)]
      exact h.ext_mono hq hN

end quantiles

end Bdy

end Hciz
