import Hciz.Defs
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# The distribution function along an admissible trajectory

The weak continuity equation, integrated in space: `F(t, x) = F(0, x) - ∫₀ᵗ (ρ v)(s, x) ds`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Convolution

namespace Hciz

theorem measurableSet_I : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo

/-- The law at time `t`. -/
noncomputable def law (ρ : ℝ → ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ρ t x)

theorem integral_law {ρ : ℝ → ℝ → ℝ} (hρ : Measurable (Function.uncurry ρ)) {t : ℝ}
    (h0 : ∀ x, 0 ≤ ρ t x) (f : ℝ → ℝ) : ∫ x, f x ∂law ρ t = ∫ x, f x * ρ t x := by
  have hm : Measurable (ρ t) := hρ.comp measurable_prodMk_left
  rw [law, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (by simp)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (h0 x), mul_comm])

theorem lintegral_law {ρ : ℝ → ℝ → ℝ} (hρ : Measurable (Function.uncurry ρ)) (t : ℝ)
    (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂law ρ t = ∫⁻ x, ENNReal.ofReal (ρ t x) * f x := by
  have hm : Measurable (ρ t) := hρ.comp measurable_prodMk_left
  rw [law, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm.ennreal_ofReal (by simp)]
  rfl

theorem law_isProbabilityMeasure {ρ : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (ρ t x) = 1) : IsProbabilityMeasure (law ρ t) :=
  ⟨by simpa [law] using h⟩

theorem measurable_law {ρ : ℝ → ℝ → ℝ} (hρ : Measurable (Function.uncurry ρ)) : Measurable (law ρ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [law, withDensity_apply _ hs]
  exact Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ ↦ ENNReal.ofReal (ρ q.1 q.2)) hρ.ennreal_ofReal

theorem fderiv_apply_one {φ : ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) (t x w : ℝ) :
    fderiv ℝ φ (t, x) (1, w) =
      deriv (fun s ↦ φ (s, x)) t + w * deriv (fun y ↦ φ (t, y)) x := by
  have h1 : HasDerivAt (fun s ↦ φ (s, x)) (fderiv ℝ φ (t, x) (1, 0)) t :=
    (hφ (t, x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h2 : HasDerivAt (fun y ↦ φ (t, y)) (fderiv ℝ φ (t, x) (0, 1)) x :=
    (hφ (t, x)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  rw [h1.deriv, h2.deriv, ← smul_eq_mul, ← map_smul, ← map_add]
  simp

theorem enorm_mul_ofReal {a b : ℝ} : ENNReal.ofReal b * ‖a‖ₑ = ENNReal.ofReal (|a| * b) := by
  rw [Real.eNorm_eq_ofReal_abs, mul_comm, ← ENNReal.ofReal_mul (abs_nonneg a)]

/-- Definition 1.1 implies the continuity equation of TauCeti. -/
theorem IsAdmissible.isContinuityEquation {μ ν : Measure ℝ} {ρ v : ℝ → ℝ → ℝ}
    (h : IsAdmissible μ ν ρ v) : TauCeti.IsContinuityEquation (law ρ) v 0 1 where
  measurable := measurable_law h.measurable_density
  measurable_velocity := h.measurable_velocity
  lintegral_measure_univ_lt_top := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ 1) measurableSet_I fun t ht ↦ by
      simpa [law] using h.mass t ht]
    simp
  lintegral_lintegral_enorm_lt_top := by
    simp_rw [lintegral_law h.measurable_density, enorm_mul_ofReal]
    exact h.integrable
  integral_integral_fderiv_eq_zero φ hφ hc hs := by
    refine Eq.trans ?_ (h.continuity_equation φ hφ hc hs)
    apply integral_congr_ae
    refine (ae_restrict_iff' measurableSet_I).2 (ae_of_all _ fun t ht ↦ ?_)
    simp only [integral_law h.measurable_density (h.nonneg t ht),
      fderiv_apply_one (hφ.differentiable (by simp))]

/-- A weak derivative in time, with the initial value, gives the function at almost every time. -/
theorem ae_eq_add_integral {g k : ℝ → ℝ} {c : ℝ} (hg : IntegrableOn g (Ioo 0 1))
    (hk : IntegrableOn k (Ioo 0 1))
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → tsupport η ⊆ Ioo 0 1 →
      ∫ t in Ioo (0 : ℝ) 1, deriv η t * g t = -∫ t in Ioo (0 : ℝ) 1, η t * k t)
    (hc : Tendsto g (𝓝[>] 0) (𝓝 c)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), g t = c + ∫ s in (0 : ℝ)..t, k s := by
  have hk' : IntervalIntegrable k volume 0 1 := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  set K : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, k s with hK
  have hKac : AbsolutelyContinuousOnInterval K 0 1 :=
    hk'.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hKc : ContinuousOn K (Icc 0 1) := by simpa using hKac.continuousOn
  have hKi : IntegrableOn K (Ioo 0 1) :=
    (hKc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hKd : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → deriv K t = k t := by
    filter_upwards [hk'.ae_hasDerivAt_integral] with t ht ht'
    exact (ht (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht') 0 (by simp)).deriv
  obtain ⟨d, hd⟩ := (hg.sub hKi).locallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero
    fun ψ hψ hs ↦ by
      have h0 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → deriv ψ t = 0 := fun t ht ↦ by
        by_contra hne
        exact ht (hs (support_deriv_subset hne))
      have hb : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ψ t = 0 := fun t ht ↦ image_eq_zero_of_notMem_tsupport
        fun hne ↦ ht (hs hne)
      have hz : ∀ t, t ∉ Ioo (0 : ℝ) 1 → deriv ψ t • (g - K) t = 0 := fun t ht ↦ by simp [h0 t ht]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
      have hdc : Continuous (deriv ψ) := hψ1.continuous_deriv le_rfl
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hdc.continuousOn
      have hi : ∀ f : ℝ → ℝ, IntegrableOn f (Ioo 0 1) →
          IntegrableOn (fun t ↦ deriv ψ t * f t) (Ioo 0 1) := fun f hf ↦
        Integrable.bdd_mul (c := C) hf hdc.aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_I).2 (ae_of_all _ fun t ht ↦ hC t (Ioo_subset_Icc_self ht)))
      have hibp := hKac.integral_deriv_mul_eq_sub
        (hψ1.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := 1))
      rw [hb 0 (by simp), hb 1 (by simp), mul_zero, mul_zero, sub_zero,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hibp
      have hibp' : ∫ t in Ioo (0 : ℝ) 1, (ψ t * k t + deriv ψ t * K t) = 0 := by
        refine Eq.trans ?_ hibp
        apply integral_congr_ae
        refine (ae_restrict_iff' measurableSet_I).2 ?_
        filter_upwards [hKd] with t ht ht'
        rw [ht (Ioo_subset_Ioc_self ht')]; ring
      have hψk : IntegrableOn (fun t ↦ ψ t * k t) (Ioo 0 1) := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
          hψ.continuous.continuousOn
        exact Integrable.bdd_mul (c := C) hk hψ.continuous.aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_I).2 (ae_of_all _ fun t ht ↦ hC t (Ioo_subset_Icc_self ht)))
      rw [integral_add hψk (hi K hKi)] at hibp'
      simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
      rw [integral_sub (hi g hg) (hi K hKi), h ψ hψ hs]
      linarith
  have hlim : Tendsto (fun t ↦ g t - K t) (𝓝[>] 0) (𝓝 (c - 0)) := by
    refine hc.sub ?_
    have := (hKc 0 (by simp)).tendsto
    simp only [hK, intervalIntegral.integral_same] at this
    exact this.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))
  have hdc : d = c := by
    have hfr : ∃ᶠ t in 𝓝[>] (0 : ℝ), g t - K t = d := by
      intro hev
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (inter_mem hev (Ioo_mem_nhdsGT one_pos))
      have hz : volume (Ioo 0 u) = 0 := by
        have := (ae_restrict_iff' measurableSet_I).1 hd
        refine measure_mono_null (fun t ht ↦ ?_) this
        simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
        exact ⟨(hsub ht).2, (hsub ht).1⟩
      simp at hz
      exact absurd hz (not_le.2 hu)
    have := tendsto_nhds_unique_of_frequently_eq hlim tendsto_const_nhds hfr
    simpa using this.symm
  filter_upwards [hd] with t ht
  simp only [Pi.sub_apply] at ht
  rw [← hdc, ← ht]; ring

/-- The same at time `1`. -/
theorem eq_add_integral_one {g k : ℝ → ℝ} {c d : ℝ} (hk : IntegrableOn k (Ioo 0 1))
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), g t = c + ∫ s in (0 : ℝ)..t, k s)
    (hd : Tendsto g (𝓝[<] 1) (𝓝 d)) : d = c + ∫ s in (0 : ℝ)..1, k s := by
  have hk' : IntervalIntegrable k volume 0 1 := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hKc : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, k s) (Icc 0 1) := by
    simpa using (hk'.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  have hlim : Tendsto (fun t ↦ c + ∫ s in (0 : ℝ)..t, k s) (𝓝[<] 1)
      (𝓝 (c + ∫ s in (0 : ℝ)..1, k s)) :=
    ((hKc 1 (by simp)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT one_pos))).const_add c
  refine tendsto_nhds_unique_of_frequently_eq hd hlim fun hev ↦ ?_
  obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem hev (Ioo_mem_nhdsLT one_pos))
  have hz : volume (Ioo u 1) = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) ((ae_restrict_iff' measurableSet_I).1 h)
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
    exact ⟨(hsub ht).2, (hsub ht).1⟩
  simp at hz
  exact absurd hu (not_lt.2 hz)

/-! ### Smooth steps -/

/-- A smooth step, the primitive of a bump function. -/
noncomputable def smoothStep (φ : ContDiffBump (0 : ℝ)) (z : ℝ) : ℝ := ∫ y in Iic z, φ.normed volume y

theorem bump_eq_zero (φ : ContDiffBump (0 : ℝ)) {y : ℝ} (h : φ.rOut ≤ |y|) : φ.normed volume y = 0 := by
  by_contra hne
  have : y ∈ Function.support (φ.normed volume) := hne
  rw [φ.support_normed_eq] at this
  simp at this
  linarith

theorem hasDerivAt_smoothStep (φ : ContDiffBump (0 : ℝ)) (z : ℝ) :
    HasDerivAt (smoothStep φ) (φ.normed volume z) z := by
  have hi := φ.integrable_normed (μ := volume)
  have h : smoothStep φ = fun z ↦ (∫ y in Iic (0 : ℝ), φ.normed volume y) +
      ∫ y in (0 : ℝ)..z, φ.normed volume y := by
    funext z
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, smoothStep]; ring
  rw [h]
  exact (φ.continuous_normed.integral_hasStrictDerivAt 0 z).hasDerivAt.const_add _

theorem contDiff_smoothStep (φ : ContDiffBump (0 : ℝ)) : ContDiff ℝ 1 (smoothStep φ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_smoothStep φ z).differentiableAt, ?_⟩
  rw [show deriv (smoothStep φ) = φ.normed volume from funext fun z ↦ (hasDerivAt_smoothStep φ z).deriv]
  exact φ.continuous_normed

theorem smoothStep_nonneg (φ : ContDiffBump (0 : ℝ)) (z : ℝ) : 0 ≤ smoothStep φ z :=
  integral_nonneg fun y ↦ φ.nonneg_normed y

theorem smoothStep_le_one (φ : ContDiffBump (0 : ℝ)) (z : ℝ) : smoothStep φ z ≤ 1 := by
  rw [← φ.integral_normed (μ := volume)]
  exact setIntegral_le_integral φ.integrable_normed (ae_of_all _ φ.nonneg_normed)

theorem smoothStep_eq_zero (φ : ContDiffBump (0 : ℝ)) {z : ℝ} (h : z ≤ -φ.rOut) : smoothStep φ z = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ bump_eq_zero φ (by
    have : y ≤ z := hy
    rw [abs_of_nonpos] <;> linarith [φ.rOut_pos])

theorem smoothStep_eq_one (φ : ContDiffBump (0 : ℝ)) {z : ℝ} (h : φ.rOut ≤ z) : smoothStep φ z = 1 := by
  rw [← φ.integral_normed (μ := volume)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ bump_eq_zero φ (by
    have : z < y := not_le.1 hy
    rw [abs_of_nonneg] <;> linarith [φ.rOut_pos])

theorem norm_smoothStep_le (φ : ContDiffBump (0 : ℝ)) (z : ℝ) : ‖smoothStep φ z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (smoothStep_nonneg φ z)]; exact smoothStep_le_one φ z

theorem exists_bump_le (φ : ContDiffBump (0 : ℝ)) : ∃ C, ∀ x, ‖φ.normed volume x‖ ≤ C :=
  φ.hasCompactSupport_normed.exists_bound_of_continuous φ.continuous_normed

/-! ### The weak equation tested with smooth steps -/

/-- The mass that has crossed `x` up to time `t`. -/
noncomputable def flux (ρ v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ s, if 0 < s ∧ s ≤ t then v s x * ρ s x else 0

theorem flux_eq {ρ v : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    flux ρ v t x = ∫ s in (0 : ℝ)..t, v s x * ρ s x := by
  rw [intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc, flux]
  congr 1 with s
  by_cases h : 0 < s ∧ s ≤ t <;> simp [indicator, h]

theorem stronglyMeasurable_flux {ρ v : ℝ → ℝ → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hv : Measurable (Function.uncurry v)) : StronglyMeasurable (Function.uncurry (flux ρ v)) := by
  refine StronglyMeasurable.integral_prod_right'
    (f := fun p : (ℝ × ℝ) × ℝ ↦ if 0 < p.2 ∧ p.2 ≤ p.1.1 then v p.2 p.1.2 * ρ p.2 p.1.2 else 0) ?_
  refine (Measurable.ite ?_ ?_ measurable_const).stronglyMeasurable
  · exact (measurableSet_lt (f := fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ)) measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  · have h : Measurable fun p : (ℝ × ℝ) × ℝ ↦ (p.2, p.1.2) := by fun_prop
    exact (hv.comp h).mul (hρ.comp h)

namespace IsAdmissible

variable {μ ν : Measure ℝ} {ρ v : ℝ → ℝ → ℝ}

theorem measurable_momentum (h : IsAdmissible μ ν ρ v) :
    Measurable fun p : ℝ × ℝ ↦ v p.1 p.2 * ρ p.1 p.2 := h.measurable_velocity.mul h.measurable_density

/-- The momentum is integrable in time and space. -/
theorem integrable_momentum (h : IsAdmissible μ ν ρ v) :
    Integrable (fun p : ℝ × ℝ ↦ v p.1 p.2 * ρ p.1 p.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  refine ⟨h.measurable_momentum.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ h.measurable_momentum.enorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h.integrable
  refine (ae_restrict_iff' measurableSet_I).2 (ae_of_all _ fun t ht ↦ lintegral_mono fun x ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (h.nonneg t ht x)]

theorem smoothStep_identity (h : IsAdmissible μ ν ρ v) (φ : ContDiffBump (0 : ℝ)) (q : ℝ) :
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∫ x, smoothStep φ (x - q) * ρ t x =
      ∫ x, smoothStep φ (x - q) ∂μ + ∫ s in (0 : ℝ)..t, ∫ x, φ.normed volume (x - q) * (v s x * ρ s x)) ∧
    ∫ x, smoothStep φ (x - q) ∂ν = ∫ x, smoothStep φ (x - q) ∂μ +
      ∫ s in (0 : ℝ)..1, ∫ x, φ.normed volume (x - q) * (v s x * ρ s x) := by
  have hce := h.isContinuityEquation
  set u : ℝ × ℝ → ℝ := fun p ↦ smoothStep φ (p.2 - q) with hu
  have hu1 : ContDiff ℝ 1 u := (contDiff_smoothStep φ).comp (contDiff_snd.sub contDiff_const)
  have huM : ∀ p, ‖u p‖ ≤ 1 := fun p ↦ norm_smoothStep_le φ _
  obtain ⟨C, hC⟩ := exists_bump_le φ
  have hfd : ∀ p, HasFDerivAt u (φ.normed volume (p.2 - q) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p ↦
    HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ ↦ p.2 - q) p (hasDerivAt_smoothStep φ (p.2 - q))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const q)
  have hD : ∀ p, ‖fderiv ℝ u p‖ ≤ C := fun p ↦ by
    rw [(hfd p).fderiv, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans (hC _)
  have hval : ∀ t x, fderiv ℝ u (t, x) (1, v t x) = φ.normed volume (x - q) * v t x := fun t x ↦ by
    rw [(hfd _).fderiv]; simp
  have hg := hce.integrableOn_integral_of_norm_le (f := u) hu1.continuous.stronglyMeasurable huM
  have hk := hce.integrableOn_integral_fderiv_of_norm_fderiv_le hD
  have hid := fun η (hη : ContDiff ℝ (⊤ : ℕ∞) η) hs ↦
    hce.integral_deriv_mul_integral_eq_neg (hη.of_le (by simp)) hs hu1 huM hD
  have hgt : ∀ t ∈ Ioo (0 : ℝ) 1, ∫ x, smoothStep φ (x - q) * ρ t x = ∫ x, u (t, x) ∂law ρ t :=
    fun t ht ↦ (integral_law h.measurable_density (h.nonneg t ht) _).symm
  have hkt : ∀ t ∈ Ioo (0 : ℝ) 1, ∫ x, fderiv ℝ u (t, x) (1, v t x) ∂law ρ t =
      ∫ x, φ.normed volume (x - q) * (v t x * ρ t x) := fun t ht ↦ by
    rw [integral_law h.measurable_density (h.nonneg t ht)]
    simp_rw [hval, mul_assoc]
  have hcs : Continuous fun x ↦ smoothStep φ (x - q) :=
    (contDiff_smoothStep φ).continuous.comp (by fun_prop)
  have h0 := (h.tendsto_zero _ hcs ⟨1, fun x ↦ norm_smoothStep_le φ _⟩).congr'
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using hgt t ht)
  have h1 := (h.tendsto_one _ hcs ⟨1, fun x ↦ norm_smoothStep_le φ _⟩).congr'
    (by filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using hgt t ht)
  have hmain := ae_eq_add_integral hg hk hid h0
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, ∫ x, fderiv ℝ u (s, x) (1, v s x) ∂law ρ s =
      ∫ s in (0 : ℝ)..t, ∫ x, φ.normed volume (x - q) * (v s x * ρ s x) := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hkt s ⟨hs.1, hs.2.trans_le ht.2⟩
  constructor
  · filter_upwards [hmain, ae_restrict_mem measurableSet_I] with t ht htI
    rw [hgt t htI, ht, hconv t (Ioo_subset_Icc_self htI)]
  · rw [eq_add_integral_one hk hmain h1, hconv 1 (by simp)]

theorem integrable_flux (h : IsAdmissible μ ν ρ v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (flux ρ v t) := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ v p.1 p.2 * ρ p.1 p.2)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := by
    have h2 := h.integrable_momentum
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at h2
    exact h2.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  refine h1.integral_prod_right.congr (ae_of_all _ fun x ↦ ?_)
  simp only [flux_eq ht.1, intervalIntegral.integral_of_le ht.1]

theorem integral_bump_mul_flux (h : IsAdmissible μ ν ρ v) (φ : ContDiffBump (0 : ℝ)) (q : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, ∫ x, φ.normed volume (x - q) * (v s x * ρ s x) =
      ∫ x, φ.normed volume (x - q) * flux ρ v t x := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ v p.1 p.2 * ρ p.1 p.2)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := by
    have h2 := h.integrable_momentum
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at h2
    exact h2.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  obtain ⟨C, hC⟩ := exists_bump_le φ
  have h3 : Integrable (fun p : ℝ × ℝ ↦ φ.normed volume (p.2 - q) * (v p.1 p.2 * ρ p.1 p.2))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
    h1.bdd_mul (c := C) (φ.continuous_normed.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC _)
  rw [intervalIntegral.integral_of_le ht.1, integral_integral_swap h3]
  congr 1 with x
  rw [integral_const_mul, flux_eq ht.1, intervalIntegral.integral_of_le ht.1]

end IsAdmissible

/-- Letting the smooth steps converge to a jump. -/
theorem ae_measureReal_Iic_eq {α β : Measure ℝ} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : α ≪ volume) (hβ : β ≪ volume) {M : ℝ → ℝ} (hM : Integrable M) {φ : ℕ → ContDiffBump (0 : ℝ)}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) (hφ' : ∀ n, (φ n).rOut ≤ 2 * (φ n).rIn)
    (h : ∀ n, ∀ᵐ q, ∫ x, smoothStep (φ n) (x - q) ∂β = ∫ x, smoothStep (φ n) (x - q) ∂α +
      ∫ x, (φ n).normed volume (x - q) * M x) :
    ∀ᵐ q, β.real (Iic q) = α.real (Iic q) - M q := by
  have hstep : ∀ (γ : Measure ℝ) [IsProbabilityMeasure γ], γ ≪ volume → ∀ q,
      Tendsto (fun n ↦ ∫ x, smoothStep (φ n) (x - q) ∂γ) atTop (𝓝 (1 - γ.real (Iic q))) := by
    intro γ _ hγ q
    rw [← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic, ← integral_indicator_one measurableSet_Ioi]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦
      ((contDiff_smoothStep (φ n)).continuous.comp (by fun_prop)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ norm_smoothStep_le _ _) ?_
    have hq : ∀ᵐ x ∂γ, x ≠ q := hγ.ae_le (Measure.ae_ne volume q)
    filter_upwards [hq] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hφ.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 hx)))] with n hn
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [abs_of_neg (by linarith)] at hn
      rw [smoothStep_eq_zero _ (by linarith), indicator_of_notMem (by simpa using hlt.le)]
    · rw [abs_of_pos (by linarith)] at hn
      rw [smoothStep_eq_one _ hn.le, indicator_of_mem (by simpa using hgt)]; rfl
  filter_upwards [ae_all_iff.2 h, ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) hφ (Eventually.of_forall hφ') hM.locallyIntegrable] with q hq hconv
  have hc : ∀ n, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] M) q =
      ∫ x, (φ n).normed volume (x - q) * M x := fun n ↦ by
    rw [convolution_lsmul_swap]
    congr 1 with x
    rw [← (φ n).normed_neg, neg_sub, smul_eq_mul]
  simp_rw [hc] at hconv
  have h1 := (hstep α hα q).add hconv
  have h2 := tendsto_nhds_unique ((hstep β hβ q).congr hq) h1
  linarith

/-- Bump functions that shrink to `0`. -/
theorem exists_bumps : ∃ φ : ℕ → ContDiffBump (0 : ℝ), Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) ∧
    ∀ n, (φ n).rOut ≤ 2 * (φ n).rIn := by
  refine ⟨fun n ↦ ⟨1 / (n + 1), 2 * (1 / (n + 1)), by positivity, ?_⟩, ?_, fun n ↦ le_rfl⟩
  · have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

/-- **The distribution function along the trajectory**, at almost every time and point, and at time `1`. -/
theorem IsAdmissible.ae_cdf {μ ν : Measure ℝ} {ρ v : ℝ → ℝ → ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : IsAdmissible μ ν ρ v) (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ x, (law ρ t).real (Iic x) = μ.real (Iic x) - flux ρ v t x) ∧
    ∀ᵐ x, ν.real (Iic x) = μ.real (Iic x) - flux ρ v 1 x := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_bumps
  constructor
  · have hsw : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ q : ℝ,
        ∫ x, smoothStep (φ n) (x - q) * ρ t x = ∫ x, smoothStep (φ n) (x - q) ∂μ +
          ∫ x, (φ n).normed volume (x - q) * flux ρ v t x := by
      intro n
      have hs : Measurable fun p : (ℝ × ℝ) × ℝ ↦ smoothStep (φ n) (p.2 - p.1.2) :=
        (contDiff_smoothStep (φ n)).continuous.measurable.comp (by fun_prop)
      have hb : Measurable fun p : (ℝ × ℝ) × ℝ ↦ (φ n).normed volume (p.2 - p.1.2) :=
        (φ n).continuous_normed.measurable.comp (by fun_prop)
      have hp : Measurable fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.2) := by fun_prop
      have m1 : Measurable fun p : ℝ × ℝ ↦ ∫ x, smoothStep (φ n) (x - p.2) * ρ p.1 x :=
        (StronglyMeasurable.integral_prod_right' (ν := volume)
          (f := fun p : (ℝ × ℝ) × ℝ ↦ smoothStep (φ n) (p.2 - p.1.2) * ρ p.1.1 p.2)
          (hs.mul (h.measurable_density.comp hp)).stronglyMeasurable).measurable
      have m2 : Measurable fun p : ℝ × ℝ ↦ ∫ x, smoothStep (φ n) (x - p.2) ∂μ :=
        (StronglyMeasurable.integral_prod_right' (ν := μ)
          (f := fun p : (ℝ × ℝ) × ℝ ↦ smoothStep (φ n) (p.2 - p.1.2)) hs.stronglyMeasurable).measurable
      have m3 : Measurable fun p : ℝ × ℝ ↦ ∫ x, (φ n).normed volume (x - p.2) * flux ρ v p.1 x :=
        (StronglyMeasurable.integral_prod_right' (ν := volume)
          (f := fun p : (ℝ × ℝ) × ℝ ↦ (φ n).normed volume (p.2 - p.1.2) * flux ρ v p.1.1 p.2)
          (hb.mul ((stronglyMeasurable_flux h.measurable_density h.measurable_velocity).measurable.comp
            hp)).stronglyMeasurable).measurable
      have hset : MeasurableSet {p : ℝ × ℝ | ∫ x, smoothStep (φ n) (x - p.2) * ρ p.1 x =
          ∫ x, smoothStep (φ n) (x - p.2) ∂μ + ∫ x, (φ n).normed volume (x - p.2) * flux ρ v p.1 x} :=
        measurableSet_eq_fun m1 (m2.add m3)
      refine (Measure.ae_ae_comm (p := fun t q ↦ ∫ x, smoothStep (φ n) (x - q) * ρ t x =
          ∫ x, smoothStep (φ n) (x - q) ∂μ + ∫ x, (φ n).normed volume (x - q) * flux ρ v t x) hset).2
        (ae_of_all _ fun q ↦ ?_)
      filter_upwards [(h.smoothStep_identity (φ n) q).1, ae_restrict_mem measurableSet_I] with t ht htI
      rw [ht, h.integral_bump_mul_flux (φ n) q (Ioo_subset_Icc_self htI)]
    filter_upwards [ae_all_iff.2 hsw, ae_restrict_mem measurableSet_I] with t ht htI
    have := law_isProbabilityMeasure (h.mass t htI)
    have hac : law ρ t ≪ volume := withDensity_absolutelyContinuous _ _
    refine ae_measureReal_Iic_eq hμ hac
      (h.integrable_flux (Ioo_subset_Icc_self htI)) hφ hφ' fun n ↦ ?_
    filter_upwards [ht n] with q hq
    rw [integral_law h.measurable_density (h.nonneg t htI), hq]
  · refine ae_measureReal_Iic_eq hμ hν (h.integrable_flux (by simp)) hφ hφ' fun n ↦ ae_of_all _ fun q ↦ ?_
    rw [(h.smoothStep_identity (φ n) q).2, h.integral_bump_mul_flux (φ n) q (by simp)]

end Hciz
