import Hciz.Spread
import Hciz.Discretize

/-!
# From curves to an admissible trajectory

A family of curves indexed by the mass variable, glued to the quantile functions of `μ` and `ν` at both ends,
gives an admissible trajectory. Its energy is bounded by the energy of the curves.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

theorem Prim.rescale {f P : ℝ → ℝ} (h : Prim f P) {L : ℝ} (hL : 0 < L) (d : ℝ) :
    Prim (fun t ↦ L * f (L * t - d)) (fun t ↦ P (L * t - d)) := by
  constructor
  · intro a b
    have h1 := ((h.integrable (L * a - d) (L * b - d)).comp_sub_right d).comp_mul_left (c := L)
    simp only [sub_add_cancel, mul_div_cancel_left₀ _ hL.ne'] at h1
    exact h1.const_mul L
  · intro s t
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub _ hL.ne', smul_eq_mul,
      mul_inv_cancel_left₀ hL.ne', h.sub_eq]

theorem measurable_primitive {w : ℝ → ℝ → ℝ} (hw : Measurable (Function.uncurry w)) :
    Measurable fun p : ℝ × ℝ ↦ ∫ s, if 0 < s ∧ s ≤ p.2 then w p.1 s else 0 := by
  refine (StronglyMeasurable.integral_prod_right'
    (f := fun q : (ℝ × ℝ) × ℝ ↦ if 0 < q.2 ∧ q.2 ≤ q.1.2 then w q.1.1 q.2 else 0) ?_).measurable
  refine (Measurable.ite ?_ ?_ measurable_const).stronglyMeasurable
  · exact (measurableSet_lt (f := fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ)) measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  · exact hw.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2))

theorem primitive_eq (w : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, w s = ∫ s, if 0 < s ∧ s ≤ t then w s else 0 := by
  rw [intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
  congr 1 with s
  by_cases h : 0 < s ∧ s ≤ t <;> simp [indicator, h]

theorem measurable_cut {w : ℝ → ℝ → ℝ} (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry fun ω ↦ (Ioo (0 : ℝ) 1).indicator (w ω)) := by
  have : (Function.uncurry fun ω ↦ (Ioo (0 : ℝ) 1).indicator (w ω)) =
      (Prod.snd ⁻¹' Ioo (0 : ℝ) 1).indicator (Function.uncurry w) := by
    funext p; simp [Function.uncurry, indicator]
  rw [this]; exact hw.indicator (measurable_snd measurableSet_I)

section measurability

variable {η : ℝ} {a A B b : ℝ → ℝ} {w : ℝ → ℝ → ℝ}

theorem measurable_gluedVel (ha : Measurable a) (hA : Measurable A) (hB : Measurable B) (hb : Measurable b)
    (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry fun ω t ↦ gluedVel η (a ω) (A ω) (B ω) (b ω) (w ω) t) := by
  have le : ∀ c : ℝ, MeasurableSet {p : ℝ × ℝ | p.2 ≤ c} := fun c ↦ measurableSet_le measurable_snd measurable_const
  exact measurable_const.ite (le _) (((((hA.sub ha).div_const η).comp measurable_fst)).ite (le _)
    ((measurable_cut hw).ite (le _) ((((hb.sub hB).div_const η).comp measurable_fst).ite (le _) measurable_const)))

theorem measurable_gluedPath (ha : Measurable a) (hA : Measurable A) (hB : Measurable B) (hb : Measurable b)
    (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry fun ω t ↦ gluedPath η (a ω) (A ω) (B ω) (b ω) (w ω) t) := by
  have le : ∀ c : ℝ, MeasurableSet {p : ℝ × ℝ | p.2 ≤ c} := fun c ↦ measurableSet_le measurable_snd measurable_const
  have e : (Function.uncurry fun ω t ↦ gluedPath η (a ω) (A ω) (B ω) (b ω) (w ω) t) = fun p : ℝ × ℝ ↦
      if p.2 ≤ -η then a p.1 else if p.2 ≤ 0 then a p.1 + (p.2 - -η) * ((A p.1 - a p.1) / η) else
      if p.2 ≤ 1 then A p.1 + ∫ s, (if 0 < s ∧ s ≤ p.2 then (Ioo (0 : ℝ) 1).indicator (w p.1) s else 0) else
      if p.2 ≤ 1 + η then B p.1 + (p.2 - 1) * ((b p.1 - B p.1) / η) else b p.1 := by
    funext p
    simp only [Function.uncurry, gluedPath]
    split_ifs with h1 h2 h3
    all_goals first | rfl | skip
    rw [primitive_eq _ (not_le.1 h2).le]
  rw [e]
  have f : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have s : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  exact (ha.comp f).ite (le _) (((ha.comp f).add ((s.sub_const _).mul (((hA.comp f).sub (ha.comp f)).div_const η))).ite
    (le _) (((hA.comp f).add (measurable_primitive (measurable_cut hw))).ite (le _)
    (((hB.comp f).add ((s.sub_const _).mul (((hb.comp f).sub (hB.comp f)).div_const η))).ite (le _) (hb.comp f))))

end measurability

/-- A family of curves with slopes and pressures, near the quantile functions `Q₀` and `Q₁` at the ends. -/
structure Curves (Q₀ Y₀ Y₁ Q₁ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (C c d : ℝ) (r : ℝ → ℝ) : Prop where
  left : ∃ g π, Spread Q₀ g π ∧ ∃ g' π', Spread Y₀ g' π' ∧ ∫⁻ ω, ENNReal.ofReal (π ω + π' ω) ∂unit ≤ ENNReal.ofReal c
  right : ∃ g π, Spread Y₁ g π ∧ ∃ g' π', Spread Q₁ g' π' ∧ ∫⁻ ω, ENNReal.ofReal (π ω + π' ω) ∂unit ≤ ENNReal.ofReal d
  mid : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ g π, Spread (fun ω ↦ Y₀ ω + ∫ s in (0 : ℝ)..t, w ω s) g π ∧
    ∫⁻ ω, ENNReal.ofReal (π ω) ∂unit ≤ ENNReal.ofReal (r t)
  meas : Measurable (Function.uncurry w)
  bound : ∀ ω, ∀ t ∈ Ioo (0 : ℝ) 1, |w ω t| ≤ C
  finish : ∀ ω, Y₁ ω = Y₀ ω + ∫ s in (0 : ℝ)..1, w ω s
  bound_left : ∀ ω, |Y₀ ω - Q₀ ω| ≤ C
  bound_right : ∀ ω, |Q₁ ω - Y₁ ω| ≤ C
  c_nonneg : 0 ≤ c
  d_nonneg : 0 ≤ d
  r_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ r t
  r_int : IntegrableOn r (Ioo 0 1)

namespace Curves

variable {Q₀ Y₀ Y₁ Q₁ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {C c d : ℝ} {r : ℝ → ℝ}

/-- The glued curves are spread out at all times. -/
theorem spread (H : Curves Q₀ Y₀ Y₁ Q₁ w C c d r) {η : ℝ} (hη : 0 < η) (t : ℝ) :
    ∃ g π, Spread (fun ω ↦ gluedPath η (Q₀ ω) (Y₀ ω) (Y₁ ω) (Q₁ ω) (w ω) t) g π ∧
      (t ≠ 1 → ∫⁻ ω, ENNReal.ofReal (π ω) ∂unit ≤ ENNReal.ofReal (gluedPres c d r t)) := by
  obtain ⟨g₀, π₀, h₀, g₀', π₀', h₀', i₀⟩ := H.left
  obtain ⟨g₁, π₁, h₁, g₁', π₁', h₁', i₁⟩ := H.right
  have bridge : ∀ {Y Y' g g' π π' : ℝ → ℝ} {s : ℝ}, Spread Y g π → Spread Y' g' π' → 0 ≤ s → s ≤ η →
      ∃ g'', Spread (fun ω ↦ Y ω + s * ((Y' ω - Y ω) / η)) g'' (fun ω ↦ π ω + π' ω) := by
    intro Y Y' g g' π π' s h h' s0 s1
    have := h.mix h' (div_nonneg s0 hη.le) ((div_le_one hη).2 s1)
    have e : (fun ω ↦ Y ω + s * ((Y' ω - Y ω) / η)) = fun ω ↦ Y ω + s / η * (Y' ω - Y ω) := by
      funext ω; ring
    exact ⟨fun ω ↦ g ω + s / η * (g' ω - g ω), e ▸ this⟩
  unfold gluedPath gluedPres
  rcases le_or_gt t (-η) with c1 | c1
  · simp only [if_pos c1, if_pos (show t ≤ 0 by linarith)]
    exact ⟨_, _, h₀.mono_pres (h₀'.cub.mono fun ω h ↦ le_add_of_nonneg_right h.nonneg), fun _ ↦ i₀⟩
  rcases le_or_gt t 0 with c2 | c2
  · simp only [if_neg (not_le.2 c1), if_pos c2]
    obtain ⟨g, hg⟩ := bridge (s := t - -η) h₀ h₀' (by linarith) (by linarith)
    exact ⟨g, _, hg, fun _ ↦ i₀⟩
  rcases lt_trichotomy t 1 with c3 | c3 | c3
  · simp only [if_neg (not_le.2 c1), if_neg (not_le.2 c2), if_pos c3.le]
    obtain ⟨g, π, h, i⟩ := H.mid t ⟨c2, c3⟩
    refine ⟨g, π, ?_, fun _ ↦ ?_⟩
    · simpa only [integral_cut (⟨c2.le, c3.le⟩ : t ∈ Icc (0 : ℝ) 1)] using h
    · rwa [indicator_of_mem (⟨c2, c3⟩ : t ∈ Ioo (0 : ℝ) 1)]
  · subst c3
    simp only [if_neg (not_le.2 c1), if_neg (not_le.2 c2), if_pos le_rfl]
    refine ⟨g₁, π₁, ?_, fun h ↦ absurd rfl h⟩
    simpa only [integral_cut (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp), ← H.finish] using h₁
  rcases le_or_gt t (1 + η) with c4 | c4
  · simp only [if_neg (not_le.2 c1), if_neg (not_le.2 c2), if_neg (not_le.2 c3), if_pos c4]
    obtain ⟨g, hg⟩ := bridge (s := t - 1) h₁ h₁' (by linarith) (by linarith)
    exact ⟨g, _, hg, fun _ ↦ i₁⟩
  · simp only [if_neg (not_le.2 c1), if_neg (not_le.2 c2), if_neg (not_le.2 c3), if_neg (not_le.2 c4)]
    exact ⟨_, _, h₁'.mono_pres (h₁.cub.mono fun ω h ↦ le_add_of_nonneg_left h.nonneg), fun _ ↦ i₁⟩

/-- The kinetic energy of a glued curve. -/
noncomputable def kin (Q₀ Y₀ Y₁ Q₁ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (η ω : ℝ) : ℝ :=
  (Y₀ ω - Q₀ ω) ^ 2 / η + (∫ t in (0 : ℝ)..1, w ω t ^ 2) + (Q₁ ω - Y₁ ω) ^ 2 / η

theorem int_w (H : Curves Q₀ Y₀ Y₁ Q₁ w C c d r) (ω : ℝ) : IntegrableOn (w ω) (Ioo 0 1) ∧
    IntegrableOn (fun t ↦ w ω t ^ 2) (Ioo 0 1) := by
  have hm : Measurable (w ω) := H.meas.comp measurable_prodMk_left
  refine ⟨Measure.integrableOn_of_bounded (M := C) (by simp) hm.aestronglyMeasurable ?_,
    Measure.integrableOn_of_bounded (M := C ^ 2) (by simp) (hm.pow_const 2).aestronglyMeasurable ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_I] with t ht using H.bound ω t ht
  · filter_upwards [ae_restrict_mem measurableSet_I] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (H.bound ω t ht) 2

theorem integrable_kin (H : Curves Q₀ Y₀ Y₁ Q₁ w C c d r) {η : ℝ} (hη : 0 < η) :
    Integrable (kin Q₀ Y₀ Y₁ Q₁ w η) unit ∧ ∀ ω, 0 ≤ kin Q₀ Y₀ Y₁ Q₁ w η ω := by
  obtain ⟨_, _, h₀, _, _, h₀', _⟩ := H.left
  obtain ⟨_, _, h₁, _, _, h₁', _⟩ := H.right
  have hI0 : ∀ ω, 0 ≤ ∫ t in (0 : ℝ)..1, w ω t ^ 2 := fun ω ↦
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  have h0 : ∀ ω, 0 ≤ kin Q₀ Y₀ Y₁ Q₁ w η ω := fun ω ↦ by
    have := hI0 ω
    unfold kin; positivity
  refine ⟨?_, h0⟩
  have hm : Measurable fun ω ↦ ∫ t in (0 : ℝ)..1, w ω t ^ 2 := by
    simp_rw [integral_unit]
    exact (StronglyMeasurable.integral_prod_right (H.meas.pow_const 2).stronglyMeasurable).measurable
  refine Integrable.of_bound (C := C ^ 2 / η + C ^ 2 + C ^ 2 / η) ((((((h₀'.meas.sub h₀.meas).pow_const 2).div_const η).add hm).add
    (((h₁'.meas.sub h₁.meas).pow_const 2).div_const η)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (h0 ω)]
  have b1 := pow_le_pow_left₀ (abs_nonneg _) (H.bound_left ω) 2
  have b2 := pow_le_pow_left₀ (abs_nonneg _) (H.bound_right ω) 2
  rw [sq_abs] at b1 b2
  have b3 : ∫ t in (0 : ℝ)..1, w ω t ^ 2 ≤ C ^ 2 := by
    rw [integral_unit]
    refine (integral_mono_ae (H.int_w ω).2 (integrable_const (C ^ 2)) ?_).trans (by simp)
    filter_upwards [ae_restrict_mem measurableSet_I] with t ht
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (H.bound ω t ht) 2
  unfold kin
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right b1 hη.le) b3) (div_le_div_of_nonneg_right b2 hη.le)

/-- **The energy of a glued family of curves.** -/
theorem J_le (H : Curves Q₀ Y₀ Y₁ Q₁ w C c d r) {η : ℝ} (hη : 0 < η) :
    J (unit.map Q₀) (unit.map Q₁) ≤ ENNReal.ofReal (1 / 2 * ((1 + 6 * η) * (∫ ω, kin Q₀ Y₀ Y₁ Q₁ w η ω ∂unit) +
      Real.pi ^ 2 / 3 * (3 * η * c + (∫ t in (0 : ℝ)..1, r t) + 3 * η * d))) := by
  obtain ⟨_, _, h₀, _, _, h₀', _⟩ := H.left
  obtain ⟨_, _, h₁, _, _, h₁', _⟩ := H.right
  set L := 1 + 6 * η with hLdef
  have hL : 0 < L := by positivity
  have hL1 : 1 ≤ L := by linarith
  set z : ℝ → ℝ → ℝ := fun ω t ↦ gluedPath η (Q₀ ω) (Y₀ ω) (Y₁ ω) (Q₁ ω) (w ω) t
  set u : ℝ → ℝ → ℝ := fun ω t ↦ gluedVel η (Q₀ ω) (Y₀ ω) (Y₁ ω) (Q₁ ω) (w ω) t
  have hzm : Measurable (Function.uncurry z) := measurable_gluedPath h₀.meas h₀'.meas h₁.meas h₁'.meas H.meas
  have hum : Measurable (Function.uncurry u) := measurable_gluedVel h₀.meas h₀'.meas h₁.meas h₁'.meas H.meas
  set γ : ℝ → ℝ → ℝ := fun ω t ↦ z ω (L * t - 3 * η)
  set V : ℝ → ℝ → ℝ := fun ω t ↦ L * u ω (L * t - 3 * η)
  have hτ : Measurable fun p : ℝ × ℝ ↦ (p.1, L * p.2 - 3 * η) := by fun_prop
  have hγm : Measurable (Function.uncurry γ) := hzm.comp hτ
  have hVm : Measurable (Function.uncurry V) := (hum.comp hτ).const_mul L
  have hprim : ∀ ω, Prim (V ω) (γ ω) := fun ω ↦
    (prim_glued hη (H.int_w ω).1 (H.finish ω)).rescale hL (3 * η)
  -- the kinetic energy of one curve
  have hkin : ∀ ω, ∫⁻ t in Ioo (0 : ℝ) 1, ‖V ω t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (L * kin Q₀ Y₀ Y₁ Q₁ w η ω) := by
    intro ω
    obtain ⟨i1, i2⟩ := integral_gluedVel_sq (a := Q₀ ω) (A := Y₀ ω) (B := Y₁ ω) (b := Q₁ ω) hη (H.int_w ω).2
    have i3 : ∫ t in (0 : ℝ)..1, V ω t ^ 2 = L * kin Q₀ Y₀ Y₁ Q₁ w η ω := by
      have := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1) (fun t ↦ u ω t ^ 2) hL.ne' (3 * η)
      rw [show L * 0 - 3 * η = -(3 * η) by ring, show L * 1 - 3 * η = 1 + 3 * η by rw [hLdef]; ring, i2] at this
      simp only [V, mul_pow]
      rw [intervalIntegral.integral_const_mul, this, smul_eq_mul, kin]
      field_simp
    have i4 : IntegrableOn (fun t ↦ V ω t ^ 2) (Ioo 0 1) := by
      have h1 := ((i1 (L * 0 - 3 * η) (L * 1 - 3 * η)).comp_sub_right (3 * η)).comp_mul_left (c := L)
      simp only [sub_add_cancel, mul_div_cancel_left₀ _ hL.ne'] at h1
      have h2 := (h1.const_mul (L ^ 2)).1
      rw [integrableOn_Ioc_iff_integrableOn_Ioo] at h2
      exact h2.congr (ae_of_all _ fun t ↦ by simp only [V, u, mul_pow])
    rw [← i3, integral_unit, ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun t ↦ sq_nonneg _)]
    refine lintegral_congr fun t ↦ ?_
    rw [ENNReal.rpow_ofNat, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  obtain ⟨hki, hk0⟩ := H.integrable_kin hη
  have hkin' : ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) 1, ‖V ω t‖ₑ ^ (2 : ℝ)) ∂unit =
      ENNReal.ofReal (L * ∫ ω, kin Q₀ Y₀ Y₁ Q₁ w η ω ∂unit) := by
    simp_rw [hkin]
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hki.const_mul L)
      (ae_of_all _ fun ω ↦ mul_nonneg hL.le (hk0 ω))]
  have hlen : ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) 1, ‖V ω t‖ₑ) ∂unit < ∞ := by
    have hle : ∀ a : ℝ≥0∞, a ≤ 1 + a ^ (2 : ℝ) := fun a ↦ by
      rw [ENNReal.rpow_ofNat]
      rcases le_total a 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
    refine (lintegral_mono fun ω ↦ lintegral_mono fun t ↦ hle _).trans_lt ?_
    simp_rw [lintegral_add_left measurable_const]
    rw [hkin']
    simp
  obtain ⟨v, hce, -, hact⟩ := TauCeti.exists_isContinuityEquation_map (a := 0) (b := 1) unit hγm hVm
    (ae_of_all _ fun ω ↦ by
      have h1 := ((hprim ω).integrable 0 1).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
      have h2 := (LipschitzWith.const (γ ω 0)).lipschitzOnWith (s := uIcc 0 1) |>.absolutelyContinuousOnInterval.add h1
      refine h2.congr fun t _ ↦ ?_
      simp only [Pi.add_apply]; rw [← (hprim ω).sub_eq]; ring)
    (ae_of_all _ fun ω ↦ by
      filter_upwards [((hprim ω).integrable 0 1).ae_hasDerivAt_integral] with t ht htI
      have h1 := (ht (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self htI) 0 (by simp)).const_add (γ ω 0)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      simp only; rw [← (hprim ω).sub_eq]; ring) hlen
  have hact2 := hact 2 (by norm_num)
  rw [hkin'] at hact2
  have hγt : ∀ t, Measurable fun ω ↦ γ ω t := fun t ↦ hγm.comp measurable_prodMk_right
  have hunit : IsProbabilityMeasure unit := ⟨by simp⟩
  have hprob : ∀ t, IsProbabilityMeasure (unit.map fun ω ↦ γ ω t) := fun t ↦
    ⟨by rw [Measure.map_apply (hγt t) MeasurableSet.univ]; simp⟩
  obtain ⟨ρ', hρ'm, hρ'⟩ := exists_density hce.measurable hprob
  have hden : ∀ t, (unit.map fun ω ↦ γ ω t) = volume.withDensity (ρ' t) := fun t ↦ by
    obtain ⟨g, π, h, -⟩ := H.spread hη (L * t - 3 * η)
    exact hρ' t h.ac
  have hρt : ∀ t, Measurable (ρ' t) := fun t ↦ hρ'm.comp measurable_prodMk_left
  have hfin : ∀ t, ∀ᵐ x, ρ' t x < ∞ := fun t ↦ by
    have := (hprob t).measure_univ
    rw [hden, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact ae_lt_top (hρt t) (by rw [this]; exact ENNReal.one_ne_top)
  set ρ : ℝ → ℝ → ℝ := fun t x ↦ (ρ' t x).toReal
  have hρm : Measurable (Function.uncurry ρ) := hρ'm.ennreal_toReal
  have hρ0 : ∀ t x, 0 ≤ ρ t x := fun t x ↦ ENNReal.toReal_nonneg
  have hlaw : ∀ t, (unit.map fun ω ↦ γ ω t) = law ρ t := fun t ↦ by
    rw [hden, law]
    exact withDensity_congr_ae ((hfin t).mono fun x hx ↦ (ENNReal.ofReal_toReal hx.ne).symm)
  have hrest₀ : ∀ t, L * t ≤ 2 * η → law ρ t = unit.map Q₀ := fun t ht ↦ by
    rw [← hlaw]; congr 1; funext ω
    simp only [γ, z, gluedPath]; rw [if_pos (by linarith)]
  have hrest₁ : ∀ t, 1 + 4 * η < L * t → law ρ t = unit.map Q₁ := fun t ht ↦ by
    rw [← hlaw]; congr 1; funext ω
    simp only [γ, z, gluedPath]
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  have hadm : IsAdmissible (unit.map Q₀) (unit.map Q₁) ρ v := by
    refine ⟨hρm, hce.measurable_velocity, fun t _ x ↦ hρ0 t x, fun t _ ↦ ?_, ?_, fun φ hφ hc hs ↦ ?_,
      fun f _ _ ↦ ?_, fun f _ _ ↦ ?_⟩
    · have := (hprob t).measure_univ
      rwa [hlaw, law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    · have := hce.lintegral_lintegral_enorm_lt_top
      simp_rw [hlaw, lintegral_law hρm, enorm_mul_ofReal] at this
      exact this
    · refine Eq.trans ?_ (hce.integral_integral_fderiv_eq_zero hφ hc hs)
      simp_rw [hlaw, integral_law hρm (hρ0 _), fderiv_apply_one (hφ.differentiable (by simp))]
    · refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 2 * η / L := nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
      filter_upwards [this] with t ht
      rw [← integral_law hρm (hρ0 t) f, hrest₀ t (by rw [lt_div_iff₀ hL] at ht; linarith)]
    · refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ t in 𝓝[<] (1 : ℝ), (1 + 4 * η) / L < t :=
        nhdsWithin_le_nhds (lt_mem_nhds (by rw [div_lt_one hL]; linarith))
      filter_upwards [this] with t ht
      rw [← integral_law hρm (hρ0 t) f, hrest₁ t (by rw [div_lt_iff₀ hL] at ht; linarith)]
  -- the pressure
  obtain ⟨q1, q2⟩ := integral_gluedPres (c := c) (d := d) hη H.r_int
  have hp0 : ∀ t, 0 ≤ gluedPres c d r t := fun t ↦ by
    unfold gluedPres
    split_ifs with h1 h2
    · exact H.c_nonneg
    · exact indicator_nonneg H.r_nonneg t
    · exact H.d_nonneg
  have hpi : IntegrableOn (fun t ↦ Real.pi ^ 2 / 3 * gluedPres c d r (L * t - 3 * η)) (Ioo 0 1) := by
    have h1 := ((q1 (L * 0 - 3 * η) (L * 1 - 3 * η)).comp_sub_right (3 * η)).comp_mul_left (c := L)
    simp only [sub_add_cancel, mul_div_cancel_left₀ _ hL.ne'] at h1
    have h2 := (h1.const_mul (Real.pi ^ 2 / 3)).1
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at h2
  have hpv : ∫ t in Ioo (0 : ℝ) 1, Real.pi ^ 2 / 3 * gluedPres c d r (L * t - 3 * η) ≤
      Real.pi ^ 2 / 3 * (3 * η * c + (∫ t in (0 : ℝ)..1, r t) + 3 * η * d) := by
    rw [← integral_unit, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub (fun t ↦ gluedPres c d r t) hL.ne',
      show L * 0 - 3 * η = -(3 * η) by ring, show L * 1 - 3 * η = 1 + 3 * η by rw [hLdef]; ring, ← q2, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ?_ (inv_le_one_of_one_le₀ hL1)) (by positivity)
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hp0 t
  have hcube : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∫⁻ x, ENNReal.ofReal (Real.pi ^ 2 / 3 * ρ t x ^ 3) ≤
      ENNReal.ofReal (Real.pi ^ 2 / 3 * gluedPres c d r (L * t - 3 * η)) := by
    have hne : ∀ᵐ t : ℝ, t ≠ (1 + 3 * η) / L := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hne] with t ht
    obtain ⟨g, π, h, hπ⟩ := H.spread hη (L * t - 3 * η)
    have h1 := (h.lintegral_cube_le (hρt t) (hden t)).trans
      (hπ fun c ↦ ht (by rw [eq_div_iff hL.ne']; linarith))
    calc ∫⁻ x, ENNReal.ofReal (Real.pi ^ 2 / 3 * ρ t x ^ 3)
        ≤ ∫⁻ x, ENNReal.ofReal (Real.pi ^ 2 / 3) * ρ' t x ^ 3 := by
          refine lintegral_mono fun x ↦ ?_
          simp only
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (hρ0 t x)]
          gcongr
          exact ENNReal.ofReal_toReal_le
      _ = ENNReal.ofReal (Real.pi ^ 2 / 3) * ∫⁻ x, ρ' t x ^ 3 := lintegral_const_mul _ ((hρt t).pow_const 3)
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul_right h1 _
  refine (iInf₂_le_of_le ρ v (iInf_le _ hadm)).trans ?_
  have hsplit : ∀ t, ∫⁻ x, ENNReal.ofReal ((v t x ^ 2 + Real.pi ^ 2 / 3 * ρ t x ^ 2) * ρ t x) =
      (∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂unit.map fun ω ↦ γ ω t) + ∫⁻ x, ENNReal.ofReal (Real.pi ^ 2 / 3 * ρ t x ^ 3) := by
    intro t
    have m1 : Measurable fun x ↦ ENNReal.ofReal (ρ t x) * ‖v t x‖ₑ ^ (2 : ℝ) :=
      (hρm.comp measurable_prodMk_left).ennreal_ofReal.mul
        ((hce.measurable_velocity.comp measurable_prodMk_left).enorm.pow_const _)
    rw [hlaw, lintegral_law hρm, ← lintegral_add_left m1]
    refine lintegral_congr fun x ↦ ?_
    have := hρ0 t x
    rw [ENNReal.rpow_ofNat, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      ← ENNReal.ofReal_mul this, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  unfold energy
  simp_rw [hsplit]
  have hI0 : 0 ≤ ∫ ω, kin Q₀ Y₀ Y₁ Q₁ w η ω ∂unit := integral_nonneg hk0
  have hr0 : 0 ≤ ∫ t in (0 : ℝ)..1, r t := by
    rw [integral_unit]; exact setIntegral_nonneg measurableSet_I H.r_nonneg
  have hc0 := H.c_nonneg
  have hd0 := H.d_nonneg
  calc 2⁻¹ * ∫⁻ t in Ioo (0 : ℝ) 1, ((∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂unit.map fun ω ↦ γ ω t) +
        ∫⁻ x, ENNReal.ofReal (Real.pi ^ 2 / 3 * ρ t x ^ 3))
      ≤ 2⁻¹ * ∫⁻ t in Ioo (0 : ℝ) 1, ((∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂unit.map fun ω ↦ γ ω t) +
        ENNReal.ofReal (Real.pi ^ 2 / 3 * gluedPres c d r (L * t - 3 * η))) := by
        gcongr 2⁻¹ * ?_
        exact lintegral_mono_ae (hcube.mono fun t ht ↦ add_le_add_right ht _)
    _ = 2⁻¹ * ((∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂unit.map fun ω ↦ γ ω t) +
        ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, Real.pi ^ 2 / 3 * gluedPres c d r (L * t - 3 * η))) := by
        rw [lintegral_add_right' _ hpi.aemeasurable.ennreal_ofReal, ofReal_integral_eq_lintegral_ofReal hpi
          (ae_of_all _ fun t ↦ mul_nonneg (by positivity) (hp0 _))]
    _ ≤ 2⁻¹ * (ENNReal.ofReal (L * ∫ ω, kin Q₀ Y₀ Y₁ Q₁ w η ω ∂unit) +
        ENNReal.ofReal (Real.pi ^ 2 / 3 * (3 * η * c + (∫ t in (0 : ℝ)..1, r t) + 3 * η * d))) := by
        gcongr 2⁻¹ * ?_
        exact add_le_add hact2 (ENNReal.ofReal_le_ofReal hpv)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp

end Curves

end Hciz
