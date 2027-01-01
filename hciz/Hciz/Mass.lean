import Hciz.Hat
import Hciz.Transport
import TauCeti.Probability.Quantile

/-!
# From a trajectory to particles

Averages over the mass variable `ω = F(t, x)`: the Hölder bound for the gaps, the Jensen bound for the
velocities, and the equation of motion of the averaged particles.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace Hciz

/-- Jensen's inequality for a weight of mass one. -/
theorem sq_integral_mul_le {X : Type*} [MeasurableSpace X] {m : Measure X} {w f : X → ℝ}
    (hw : ∀ᵐ x ∂m, 0 ≤ w x) (h0 : Integrable w m) (hw1 : ∫ x, w x ∂m = 1)
    (h1 : Integrable (fun x ↦ w x * f x) m) (h2 : Integrable (fun x ↦ w x * f x ^ 2) m) :
    (∫ x, w x * f x ∂m) ^ 2 ≤ ∫ x, w x * f x ^ 2 ∂m := by
  have key : ∀ c : ℝ, 0 ≤ (∫ x, w x * f x ^ 2 ∂m) - 2 * c * (∫ x, w x * f x ∂m) + c ^ 2 := by
    intro c
    have e : ∫ x, ((w x * f x ^ 2 - 2 * c * (w x * f x)) + c ^ 2 * w x) ∂m =
        (∫ x, w x * f x ^ 2 ∂m) - 2 * c * (∫ x, w x * f x ∂m) + c ^ 2 := by
      have e1 := integral_add (h2.sub (h1.const_mul (2 * c))) (h0.const_mul (c ^ 2))
      have e2 := integral_sub h2 (h1.const_mul (2 * c))
      simp only [Pi.sub_apply] at e1
      rw [e1, e2, integral_const_mul, integral_const_mul, hw1, mul_one]
    rw [← e]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hw] with x hx
    have := mul_nonneg hx (sq_nonneg (f x - c))
    simp only [Pi.zero_apply]; nlinarith
  nlinarith [key (∫ x, w x * f x ∂m)]

/-- The distribution function of an absolutely continuous law is uniform on `[0, 1]`. -/
theorem integral_comp_cdf {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P ≪ volume) {g : ℝ → ℝ}
    (hg : Continuous g) : ∫ x, g (P.real (Iic x)) ∂P = ∫ ω in (0 : ℝ)..1, g ω := by
  have : NullSingletonClass P := ⟨fun x ↦ hP (measure_singleton x)⟩
  have h := Measure.cdf_map_eq_volume_restrict P
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ← h,
    integral_map (cdf P).mono.measurable.aemeasurable hg.aestronglyMeasurable]
  simp [cdf_eq_real]

theorem measurable_cdfReal (P : Measure ℝ) [IsProbabilityMeasure P] : Measurable fun x ↦ P.real (Iic x) := by
  have h : (fun x ↦ P.real (Iic x)) = cdf P := funext fun x ↦ (cdf_eq_real P x).symm
  rw [h]; exact (cdf P).mono.measurable

theorem measurable_cdf_law {ρ : ℝ → ℝ → ℝ} (hρ : Measurable (Function.uncurry ρ)) :
    Measurable fun p : ℝ × ℝ ↦ (law ρ p.1).real (Iic p.2) := by
  have h : ∀ p : ℝ × ℝ, (law ρ p.1).real (Iic p.2) =
      (∫⁻ y, if y ≤ p.2 then ENNReal.ofReal (ρ p.1 y) else 0).toReal := fun p ↦ by
    rw [Measure.real, law, withDensity_apply _ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
    rfl
  simp_rw [h]
  refine ENNReal.measurable_toReal.comp (Measurable.lintegral_prod_right'
    (f := fun q : (ℝ × ℝ) × ℝ ↦ if q.2 ≤ q.1.2 then ENNReal.ofReal (ρ q.1.1 q.2) else 0) ?_)
  refine Measurable.ite (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)) ?_ measurable_const
  exact (hρ.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2))).ennreal_ofReal

/-- The chain rule for a smooth function of an integral. -/
theorem comp_sub_integral {Φ φ' k : ℝ → ℝ} {C c t : ℝ} (hΦ : ∀ x, HasDerivAt Φ (φ' x) x)
    (hC : ∀ x, |φ' x| ≤ C) (ht : t ∈ Icc (0 : ℝ) 1) (hk : IntervalIntegrable k volume 0 1) :
    Φ (c - ∫ s in (0 : ℝ)..t, k s) - Φ c =
      -∫ s in (0 : ℝ)..t, φ' (c - ∫ u in (0 : ℝ)..s, k u) * k s := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hkt : IntervalIntegrable k volume 0 t := hk.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2)
  set G : ℝ → ℝ := fun s ↦ c - ∫ u in (0 : ℝ)..s, k u with hG
  have hGac : AbsolutelyContinuousOnInterval G 0 t :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (hkt.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hL : LipschitzWith C.toNNReal Φ := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (hΦ x).differentiableAt) fun x ↦ ?_
    rw [(hΦ x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC0]
    exact hC x
  have h := (hL.comp_absolutelyContinuousOnInterval hGac).integral_deriv_eq_sub
  have h0 : G 0 = c := by simp [hG]
  simp only [Function.comp_apply, h0] at h
  refine Eq.trans h.symm ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hkt.ae_hasDerivAt_integral] with s hs hst
  have hs' := (hs (uIoc_subset_uIcc hst) 0 (by simp)).const_sub c
  rw [((hΦ (G s)).comp s hs').deriv]
  ring

namespace IsAdmissible

variable {μ ν : Measure ℝ} {ρ v : ℝ → ℝ → ℝ}

/-- The change of a smooth function `Φ` of the distribution function, integrated in space. -/
theorem integral_comp_cdf_sub [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsAdmissible μ ν ρ v) (hμ : μ ≪ volume) (hν : ν ≪ volume) {Φ φ' : ℝ → ℝ} {C : ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (φ' x) x) (hφ' : Continuous φ') (hC : ∀ x, |φ' x| ≤ C) :
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      Integrable (fun x ↦ Φ ((law ρ t).real (Iic x)) - Φ (μ.real (Iic x))) ∧
      ∫ x, (Φ ((law ρ t).real (Iic x)) - Φ (μ.real (Iic x))) =
        -∫ s in (0 : ℝ)..t, ∫ x, φ' ((law ρ s).real (Iic x)) * (v s x * ρ s x)) ∧
    ∫ x, (Φ (ν.real (Iic x)) - Φ (μ.real (Iic x))) =
        -∫ s in (0 : ℝ)..1, ∫ x, φ' ((law ρ s).real (Iic x)) * (v s x * ρ s x) := by
  obtain ⟨hc, hc1⟩ := h.ae_cdf hμ hν
  have hmF := measurable_cdf_law h.measurable_density
  have hint : Integrable (fun p : ℝ × ℝ ↦ φ' ((law ρ p.1).real (Iic p.2)) * (v p.1 p.2 * ρ p.1 p.2))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
    h.integrable_momentum.bdd_mul (c := C) (hφ'.measurable.comp hmF).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC _)
  have hswap : ∀ᵐ x : ℝ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (law ρ t).real (Iic x) = μ.real (Iic x) - flux ρ v t x := by
    have hset : MeasurableSet {p : ℝ × ℝ | (law ρ p.1).real (Iic p.2) = μ.real (Iic p.2) - flux ρ v p.1 p.2} :=
      measurableSet_eq_fun hmF (((measurable_cdfReal μ).comp measurable_snd).sub
        (stronglyMeasurable_flux h.measurable_density h.measurable_velocity).measurable)
    exact (Measure.ae_ae_comm (p := fun t x ↦ (law ρ t).real (Iic x) = μ.real (Iic x) - flux ρ v t x) hset).1 hc
  have hpt : ∀ᵐ x : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, Φ (μ.real (Iic x) - flux ρ v t x) - Φ (μ.real (Iic x)) =
      -∫ s in Ioc 0 t, φ' ((law ρ s).real (Iic x)) * (v s x * ρ s x) := by
    filter_upwards [hswap, h.integrable_momentum.prod_left_ae] with x hx hk t ht
    have hk' : IntervalIntegrable (fun s ↦ v s x * ρ s x) volume 0 1 := by
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    rw [flux_eq ht.1, comp_sub_integral hΦ hC ht hk', intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    congr 1
    apply integral_congr_ae
    have h1 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hx
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with s hs hs'
    rw [hs, flux_eq hs'.1.le]
  have hint' : ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun p : ℝ × ℝ ↦ φ' ((law ρ p.1).real (Iic p.2)) * (v p.1 p.2 * ρ p.1 p.2))
        ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := fun t ht ↦ by
    have h2 := hint
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at h2
    exact h2.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, ∀ F : ℝ → ℝ, (∀ᵐ x, F x = μ.real (Iic x) - flux ρ v t x) →
      Integrable (fun x ↦ Φ (F x) - Φ (μ.real (Iic x))) ∧ ∫ x, (Φ (F x) - Φ (μ.real (Iic x))) =
        -∫ s in (0 : ℝ)..t, ∫ x, φ' ((law ρ s).real (Iic x)) * (v s x * ρ s x) := by
    intro t ht F hF
    have hae : (fun x ↦ Φ (F x) - Φ (μ.real (Iic x))) =ᵐ[volume]
        fun x ↦ -∫ s in Ioc 0 t, φ' ((law ρ s).real (Iic x)) * (v s x * ρ s x) := by
      filter_upwards [hpt, hF] with x hx hFx
      rw [hFx, hx t ht]
    refine ⟨(hint' t ht).integral_prod_right.neg.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_neg, intervalIntegral.integral_of_le ht.1]
    exact congrArg Neg.neg (integral_integral_swap (hint' t ht)).symm
  refine ⟨?_, (hall 1 (by simp) _ hc1).2⟩
  filter_upwards [hc, ae_restrict_mem measurableSet_I] with t ht htI
  exact hall t (Ioo_subset_Icc_self htI) _ ht

end IsAdmissible

end Hciz
