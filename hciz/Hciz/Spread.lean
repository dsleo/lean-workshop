import Hciz.Path
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Laws of spread-out monotone maps

If a monotone map `Y` on the mass variable `ω ∈ (0, 1)` has slope at least `g`, its law has a density `ρ`, and
`∫ ρ³` is at most `∫ π` whenever `1 ≤ g² π`. This is the continuous form of the pressure of the gaps.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

/-- Lebesgue measure on the mass variable. -/
noncomputable abbrev unit : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- `Y` increases on `[0, 1]` with slope at least `g`, and `1 ≤ g² π`. -/
structure Spread (Y g π : ℝ → ℝ) : Prop where
  meas : Measurable Y
  meas_slope : Measurable g
  slope_nonneg : ∀ ω, 0 ≤ g ω
  mono : MonotoneOn Y (Icc 0 1)
  le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ s' →
    ∫⁻ ω in Ioc s s', ENNReal.ofReal (g ω) ≤ ENNReal.ofReal (Y s' - Y s)
  cub : ∀ᵐ ω ∂unit, Cub 1 (g ω) (π ω)

namespace Spread

variable {Y g π Y' g' π' : ℝ → ℝ}

theorem mono_pres (h : Spread Y g π) (hπ : ∀ᵐ ω ∂unit, π ω ≤ π' ω) : Spread Y g π' :=
  ⟨h.meas, h.meas_slope, h.slope_nonneg, h.mono, h.le, by
    filter_upwards [h.cub, hπ] with ω h1 h2 using h1.mono h2⟩

theorem mix (h : Spread Y g π) (h' : Spread Y' g' π') {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Spread (fun ω ↦ Y ω + θ * (Y' ω - Y ω)) (fun ω ↦ g ω + θ * (g' ω - g ω)) (fun ω ↦ π ω + π' ω) where
  meas := h.meas.add ((h'.meas.sub h.meas).const_mul θ)
  meas_slope := h.meas_slope.add ((h'.meas_slope.sub h.meas_slope).const_mul θ)
  slope_nonneg ω := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (h.slope_nonneg ω), mul_nonneg h0 (h'.slope_nonneg ω)]
  mono a ha b hb hab := by
    have := h.mono ha hb hab
    have := h'.mono ha hb hab
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h.mono ha hb hab)),
      mul_nonneg h0 (sub_nonneg.2 (h'.mono ha hb hab))]
  le s hs s' hs' hss := by
    have h1' := sub_nonneg.2 h1
    have e : ∀ ω, ENNReal.ofReal (g ω + θ * (g' ω - g ω)) =
        ENNReal.ofReal (1 - θ) * ENNReal.ofReal (g ω) + ENNReal.ofReal θ * ENNReal.ofReal (g' ω) := fun ω ↦ by
      rw [← ENNReal.ofReal_mul h1', ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add
        (mul_nonneg h1' (h.slope_nonneg ω)) (mul_nonneg h0 (h'.slope_nonneg ω))]
      congr 1; ring
    have e' : ENNReal.ofReal (Y s' + θ * (Y' s' - Y s') - (Y s + θ * (Y' s - Y s))) =
        ENNReal.ofReal (1 - θ) * ENNReal.ofReal (Y s' - Y s) + ENNReal.ofReal θ * ENNReal.ofReal (Y' s' - Y' s) := by
      rw [← ENNReal.ofReal_mul h1', ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add
        (mul_nonneg h1' (sub_nonneg.2 (h.mono hs hs' hss))) (mul_nonneg h0 (sub_nonneg.2 (h'.mono hs hs' hss)))]
      congr 1; ring
    simp_rw [e]
    rw [e', lintegral_add_left (h.meas_slope.ennreal_ofReal.const_mul _),
      lintegral_const_mul _ h.meas_slope.ennreal_ofReal, lintegral_const_mul _ h'.meas_slope.ennreal_ofReal]
    exact add_le_add (mul_le_mul_right (h.le s hs s' hs' hss) _) (mul_le_mul_right (h'.le s hs s' hs' hss) _)
  cub := by filter_upwards [h.cub, h'.cub] with ω a b using a.combo b h0 h1

/-- The slope measure is pushed forward to at most Lebesgue measure. -/
theorem map_le (h : Spread Y g π) : (unit.withDensity fun ω ↦ ENNReal.ofReal (g ω)).map Y ≤ volume := by
  set m := unit.withDensity fun ω ↦ ENNReal.ofReal (g ω)
  have hm : m ≤ volume.withDensity fun ω ↦ ENNReal.ofReal (g ω) :=
    withDensity_mono_measure Measure.restrict_le_self
  have hfin : IsFiniteMeasure m := by
    exact isFiniteMeasure_withDensity (((lintegral_mono_set Ioo_subset_Ioc_self).trans
      (h.le 0 (by simp) 1 (by simp) zero_le_one)).trans_lt ENNReal.ofReal_lt_top).ne
  have hI : ∀ a b : ℝ, m.map Y (Ioc a b) ≤ ENNReal.ofReal (b - a) := by
    intro a b
    have hS : MeasurableSet (Y ⁻¹' Ioc a b ∩ Ioo 0 1) := (h.meas measurableSet_Ioc).inter measurableSet_Ioo
    have e : m (Y ⁻¹' Ioc a b) = m (Y ⁻¹' Ioc a b ∩ Ioo 0 1) := by
      refine (measure_inter_conull ?_).symm
      have : m ≪ unit := withDensity_absolutelyContinuous _ _
      exact this (ae_iff.1 (ae_restrict_mem measurableSet_I))
    rw [Measure.map_apply h.meas measurableSet_Ioc, e, hS.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
    refine iSup₂_le fun K hK ↦ iSup_le fun hKc ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨s, hs, hs'⟩ := hKc.exists_isLeast hne
    obtain ⟨u, hu, hu'⟩ := hKc.exists_isGreatest hne
    have a1 := hK hs
    have a2 := hK hu
    calc m K ≤ m (Icc s u) := measure_mono fun x hx ↦ ⟨hs' hx, hu' hx⟩
      _ ≤ (volume.withDensity fun ω ↦ ENNReal.ofReal (g ω)) (Icc s u) := hm _
      _ = ∫⁻ ω in Ioc s u, ENNReal.ofReal (g ω) := by
          rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      _ ≤ ENNReal.ofReal (Y u - Y s) :=
          h.le s (Ioo_subset_Icc_self a1.2) u (Ioo_subset_Icc_self a2.2) (hs' hu)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [a1.1.1, a2.1.2])
  have ho : (m.map Y).toOuterMeasure ≤ StieltjesFunction.id.outer := by
    refine OuterMeasure.le_ofFunction.2 fun s ↦ ?_
    rw [StieltjesFunction.length_eq]
    refine le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hab ↦ ?_
    have hbot : (botSet : Set ℝ) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ not_isBot x hx
    rw [hbot, sdiff_empty] at hab
    exact (measure_mono hab).trans (by simpa using hI a b)
  refine Measure.le_iff'.2 fun s ↦ ?_
  rw [Real.volume_eq_stieltjes_id]
  exact ho s

theorem ac (h : Spread Y g π) : unit.map Y ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [Measure.map_apply h.meas hs]
  have h1 : (unit.withDensity fun ω ↦ ENNReal.ofReal (g ω)) (Y ⁻¹' s) = 0 := by
    rw [← Measure.map_apply h.meas hs]
    exact le_antisymm ((h.map_le s).trans h0.le) bot_le
  rw [withDensity_apply _ (h.meas hs), lintegral_eq_zero_iff h.meas_slope.ennreal_ofReal] at h1
  have h2 := (ae_restrict_iff' (h.meas hs)).1 h1
  have : ∀ᵐ ω ∂unit, ω ∉ Y ⁻¹' s := by
    filter_upwards [h2, h.cub] with ω a b c
    have a0 : g ω = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 (a c)) (h.slope_nonneg ω)
    have := b.pow_le zero_le_one (h.slope_nonneg ω)
    rw [a0] at this; norm_num at this
  rw [ae_iff] at this
  simp only [not_not] at this
  exact this

/-- The pressure of the law of `Y`. -/
theorem lintegral_cube_le (h : Spread Y g π) {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    (e : unit.map Y = volume.withDensity ρ) : ∫⁻ x, ρ x ^ 3 ≤ ∫⁻ ω, ENNReal.ofReal (π ω) ∂unit := by
  have hP : unit.map Y univ = 1 := by rw [Measure.map_apply h.meas MeasurableSet.univ]; simp
  have hfin : ∀ᵐ x, ρ x < ∞ := by
    refine ae_lt_top hρ ?_
    rw [e, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hP
    rw [hP]; exact ENNReal.one_ne_top
  have key : ∀ k : ℕ, ∫⁻ x, ρ x * min (ρ x) k ^ 2 ≤ ∫⁻ ω, ENNReal.ofReal (π ω) ∂unit := by
    intro k
    set l : ℝ → ℝ≥0∞ := fun x ↦ min (ρ x) k with hl
    have ml : Measurable l := hρ.min measurable_const
    have mY : Measurable fun ω ↦ l (Y ω) := ml.comp h.meas
    have hlk : ∀ x, l x ≤ k := fun x ↦ min_le_right _ _
    have e1 : ∫⁻ x, ρ x * l x ^ 2 = ∫⁻ ω, l (Y ω) ^ 2 ∂unit := by
      rw [← lintegral_map (f := fun x ↦ l x ^ 2) (ml.pow_const 2) h.meas, e,
        lintegral_withDensity_eq_lintegral_mul _ hρ (ml.pow_const 2)]
      rfl
    have e2 : ∫⁻ ω, ENNReal.ofReal (g ω) * l (Y ω) ^ 3 ∂unit ≤ ∫⁻ x, ρ x * l x ^ 2 := by
      have := lintegral_mono' h.map_le (le_refl fun x ↦ l x ^ 3)
      rw [lintegral_map (ml.pow_const 3) h.meas, lintegral_withDensity_eq_lintegral_mul _
        h.meas_slope.ennreal_ofReal (mY.pow_const 3)] at this
      refine this.trans (lintegral_mono fun x ↦ ?_)
      rw [pow_succ' _ 2]
      exact mul_le_mul_left (min_le_left _ _) _
    have hne : ∫⁻ x, ρ x * l x ^ 2 ≠ ∞ := by
      rw [e1]
      refine ((lintegral_mono fun ω ↦ pow_le_pow_left' (hlk (Y ω)) 2).trans_lt ?_).ne
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (by finiteness) (by simp)
    have e3 : 3 * ∫⁻ ω, l (Y ω) ^ 2 ∂unit ≤
        ∫⁻ ω, ENNReal.ofReal (π ω) ∂unit + 2 * ∫⁻ ω, ENNReal.ofReal (g ω) * l (Y ω) ^ 3 ∂unit := by
      have mg : Measurable fun ω ↦ ENNReal.ofReal (g ω) * l (Y ω) ^ 3 :=
        h.meas_slope.ennreal_ofReal.mul (mY.pow_const 3)
      rw [← lintegral_const_mul _ (mY.pow_const 2), ← lintegral_const_mul _ mg,
        ← lintegral_add_right _ (mg.const_mul 2)]
      refine lintegral_mono_ae (h.cub.mono fun ω hω ↦ ?_)
      have hlt : l (Y ω) ≠ ∞ := ((hlk _).trans_lt (ENNReal.natCast_lt_top k)).ne
      have h0 := hω (l (Y ω)).toReal ENNReal.toReal_nonneg
      have hg := h.slope_nonneg ω
      rw [← ENNReal.ofReal_toReal hlt]
      set z := (l (Y ω)).toReal
      have hz : 0 ≤ z := ENNReal.toReal_nonneg
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_pow hz, ← ENNReal.ofReal_pow hz, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hω.nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [← e1] at e3
    have e4 := e3.trans (add_le_add_right (mul_le_mul_right e2 2) _)
    rw [show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul] at e4
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by simp) hne)).1 e4
  have hlim : Tendsto (fun k : ℕ ↦ ∫⁻ x, ρ x * min (ρ x) k ^ 2) atTop (𝓝 (∫⁻ x, ρ x ^ 3)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun k ↦ (hρ.mul ((hρ.min measurable_const).pow_const 2)).aemeasurable) (ae_of_all _ fun x a b hab ↦ ?_) ?_
    · simp only; gcongr
    · filter_upwards [hfin] with x hx
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.ne
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with k hk
      rw [min_eq_left (hn.le.trans (by exact_mod_cast hk)), ← pow_succ']
  exact le_of_tendsto' hlim key

end Spread

/-- A measurable family of absolutely continuous laws has a jointly measurable density. -/
theorem exists_density {κ : ℝ → Measure ℝ} (hκ : Measurable κ) (hp : ∀ t, IsProbabilityMeasure (κ t)) :
    ∃ ρ : ℝ → ℝ → ℝ≥0∞, Measurable (Function.uncurry ρ) ∧
      ∀ t, κ t ≪ volume → κ t = volume.withDensity (ρ t) := by
  set η : Measure ℝ := (volume : Measure ℝ).toFinite
  let k : ProbabilityTheory.Kernel ℝ ℝ := ⟨κ, hκ⟩
  have hk : ProbabilityTheory.IsMarkovKernel k := ⟨hp⟩
  let k' : ProbabilityTheory.Kernel ℝ ℝ := ProbabilityTheory.Kernel.const ℝ η
  have hm : Measurable fun p : ℝ × ℝ ↦ ProbabilityTheory.Kernel.rnDeriv k k' p.1 p.2 :=
    ProbabilityTheory.Kernel.measurable_rnDeriv k k'
  refine ⟨fun t x ↦ η.rnDeriv volume x * ProbabilityTheory.Kernel.rnDeriv k k' t x,
    ((Measure.measurable_rnDeriv η volume).comp measurable_snd).mul hm, fun t ht ↦ ?_⟩
  have h1 : k t ≪ k' t := ht.trans (absolutelyContinuous_toFinite _)
  have h2 : η = volume.withDensity (η.rnDeriv volume) :=
    (Measure.withDensity_rnDeriv_eq _ _ (toFinite_absolutelyContinuous _)).symm
  have h3 := ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure (κ := k) (η := k') (a := t)
  have h4 : κ t = η.withDensity fun x ↦ ProbabilityTheory.Kernel.rnDeriv k k' t x := by
    exact (Measure.withDensity_rnDeriv_eq _ _ h1).symm.trans (withDensity_congr_ae h3).symm
  rw [h4]
  conv_lhs => rw [h2]
  exact (withDensity_mul _ (Measure.measurable_rnDeriv η volume) (hm.comp measurable_prodMk_left)).symm

end Hciz
