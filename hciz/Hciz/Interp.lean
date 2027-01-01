import Hciz.Curves

/-!
# Quantile functions and interpolated particles

The quantile function of a boundary measure, and the piecewise linear interpolation of particles in the mass
variable, are spread-out maps, and they are close to each other.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

theorem cub_one {G : ℝ} (hG : 0 < G) : Cub 1 G (G ^ 2)⁻¹ := fun l hl ↦ by
  have h : 0 ≤ (G * l - 1) ^ 2 * (2 * (G * l) + 1) := by positivity
  have e : (G ^ 2)⁻¹ + 2 * l ^ 3 * G - 3 * l ^ 2 * 1 = (G ^ 2)⁻¹ * ((G * l - 1) ^ 2 * (2 * (G * l) + 1)) := by
    field_simp; ring
  have := mul_nonneg (inv_nonneg.2 (sq_nonneg G)) h
  linarith

/-! ### The quantile function -/

/-- The quantile function, with the value `-R` at `0`. -/
noncomputable def qf (μ : Measure ℝ) (R ω : ℝ) : ℝ := if ω ≤ 0 then -R else μ.quantile ω

namespace Bdy

variable {μ : Measure ℝ} {R : ℝ} {r : ℝ → ℝ} {N : ℕ} {q : ℕ → ℝ}

theorem qf_le_iff (h : Bdy μ R r) {ω x : ℝ} (h0 : 0 < ω) (h1 : ω ≤ 1) : qf μ R ω ≤ x ↔ ω ≤ μ.real (Iic x) := by
  have := h.prob
  rw [qf, if_neg (not_le.2 h0), ← ProbabilityTheory.cdf_eq_real]
  exact μ.quantile_le_iff_of_nonempty h0 ⟨R, by
    simp only [mem_ofPred_eq, ProbabilityTheory.cdf_eq_real, h.right R le_rfl]; exact h1⟩

theorem qf_mem (h : Bdy μ R r) {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1) : qf μ R ω ∈ Icc (-R) R := by
  have hR := h.pos
  rcases hω.1.eq_or_lt with h0 | h0
  · rw [qf, if_pos h0.symm.le]; constructor <;> linarith
  · refine ⟨le_of_forall_lt fun x hx ↦ not_le.1 fun c ↦ ?_, ?_⟩
    · rw [h.qf_le_iff h0 hω.2, h.left x hx] at c; linarith
    · rw [h.qf_le_iff h0 hω.2, h.right R le_rfl]; exact hω.2

theorem abs_qf_le (h : Bdy μ R r) (ω : ℝ) : |qf μ R ω| ≤ R := by
  have hR := h.pos
  by_cases h0 : ω ≤ 0
  · rw [qf, if_pos h0, abs_neg, abs_of_pos hR]
  by_cases h1 : ω ≤ 1
  · exact abs_le.2 (h.qf_mem ⟨(not_le.1 h0).le, h1⟩)
  · rw [qf, if_neg h0, Measure.quantile_of_one_lt μ (not_le.1 h1), abs_zero]; exact hR.le

theorem qf_mono (h : Bdy μ R r) : MonotoneOn (qf μ R) (Icc 0 1) := by
  intro a ha b hb hab
  rcases ha.1.eq_or_lt with h0 | h0
  · rw [qf, if_pos h0.symm.le]; exact (h.qf_mem hb).1
  · rw [h.qf_le_iff h0 ha.2]
    exact hab.trans ((h.qf_le_iff (h0.trans_le hab) hb.2).1 le_rfl)

theorem measurable_qf (h : Bdy μ R r) : Measurable (qf μ R) :=
  Measurable.ite measurableSet_Iic measurable_const (Measure.measurable_quantile μ)

theorem map_qf (h : Bdy μ R r) : unit.map (qf μ R) = μ := by
  have := h.prob
  conv_rhs => rw [← μ.map_quantile_volume_Ioo]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_I] with ω hω
  rw [qf, if_neg (not_le.2 hω.1)]

theorem lintegral_qf (h : Bdy μ R r) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (qf μ R ω) ∂unit = ∫⁻ x, ENNReal.ofReal (r x) * f x := by
  rw [← lintegral_map hf h.measurable_qf, h.map_qf]
  conv_lhs => rw [h.eq_law]
  exact lintegral_law (measurable_uncurry_const h.meas) 0 f

/-- The quantile function is spread out, with slope `1 / r`. -/
theorem spread_qf (h : Bdy μ R r) :
    Spread (qf μ R) (fun ω ↦ (r (qf μ R ω))⁻¹) (fun ω ↦ r (qf μ R ω) ^ 2) where
  meas := h.measurable_qf
  meas_slope := (h.meas.comp h.measurable_qf).inv
  slope_nonneg ω := inv_nonneg.2 (h.nonneg _)
  mono := h.qf_mono
  le s hs s' hs' hss := by
    set f : ℝ → ℝ≥0∞ := (Icc (qf μ R s) (qf μ R s')).indicator fun x ↦ ENNReal.ofReal (r x)⁻¹
    have hf : Measurable f := h.meas.inv.ennreal_ofReal.indicator measurableSet_Icc
    calc ∫⁻ ω in Ioc s s', ENNReal.ofReal (r (qf μ R ω))⁻¹
        = ∫⁻ ω in Ioo s s', ENNReal.ofReal (r (qf μ R ω))⁻¹ := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      _ ≤ ∫⁻ ω in Ioo s s', f (qf μ R ω) := by
          refine setLIntegral_mono (hf.comp h.measurable_qf) fun ω hω ↦ ?_
          have hω' : ω ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hω.1.le, hω.2.le.trans hs'.2⟩
          have hmem : qf μ R ω ∈ Icc (qf μ R s) (qf μ R s') :=
            ⟨h.qf_mono hs hω' hω.1.le, h.qf_mono hω' hs' hω.2.le⟩
          exact (indicator_of_mem hmem fun x ↦ ENNReal.ofReal (r x)⁻¹).ge
      _ ≤ ∫⁻ ω, f (qf μ R ω) ∂unit := lintegral_mono_set (Ioo_subset_Ioo hs.1 hs'.2)
      _ = ∫⁻ x, ENNReal.ofReal (r x) * f x := h.lintegral_qf hf
      _ ≤ ∫⁻ x, (Icc (qf μ R s) (qf μ R s')).indicator 1 x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ Icc (qf μ R s) (qf μ R s')
          · simp only [f, indicator_of_mem hx, Pi.one_apply]
            rw [← ENNReal.ofReal_mul (h.nonneg x), ENNReal.ofReal_le_one]
            exact mul_inv_le_one
          · simp only [f, indicator_of_notMem hx, mul_zero, le_refl]
      _ = _ := by rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  cub := by
    have h0 : ∫⁻ ω, ({x | r x = 0} : Set ℝ).indicator 1 (qf μ R ω) ∂unit = 0 := by
      have hm : MeasurableSet {x | r x = 0} := h.meas (measurableSet_singleton 0)
      rw [h.lintegral_qf (measurable_one.indicator hm)]
      refine (lintegral_eq_zero_iff (h.meas.ennreal_ofReal.mul (measurable_one.indicator hm))).2
        (ae_of_all _ fun x ↦ ?_)
      by_cases hx : r x = 0 <;> simp [hx]
    have hm : MeasurableSet {x | r x = 0} := h.meas (measurableSet_singleton 0)
    replace h0 := (lintegral_eq_zero_iff ((measurable_one.indicator hm).comp h.measurable_qf)).1 h0
    filter_upwards [h0] with ω hω
    have hne : r (qf μ R ω) ≠ 0 := fun c ↦ by
      simp [indicator, c] at hω
    have := cub_one (inv_pos.2 (lt_of_le_of_ne (h.nonneg _) hne.symm))
    rwa [inv_pow, inv_inv] at this

theorem lintegral_pres_qf (h : Bdy μ R r) :
    ∫⁻ ω, ENNReal.ofReal (r (qf μ R ω) ^ 2) ∂unit = ENNReal.ofReal (∫ x, r x ^ 3) := by
  rw [h.lintegral_qf (f := fun x ↦ ENNReal.ofReal (r x ^ 2)) (h.meas.pow_const 2).ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal h.cube (ae_of_all _ fun x ↦ pow_nonneg (h.nonneg x) 3)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (h.nonneg x)]; congr 1; ring

end Bdy

/-! ### Interpolation -/

/-- The cell `i` of the mass variable, when the particles `1, …, M + 1` are placed at `0, 1 / M, …, 1`. -/
noncomputable def cell (M : ℝ) (i : ℕ) (ω : ℝ) : ℝ := (Ioc (0 : ℝ) 1).indicator 1 (1 + M * ω - i)

/-- The interpolation of the positions `X 1, …, X N`, with an extra slope `e`. -/
noncomputable def interp (N : ℕ) (e : ℝ) (X : ℕ → ℝ) (ω : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, hat (1 + (N - 1) * ω - i) * X i + e * ramp ω

theorem integral_indicator_unit {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, (Ioc (0 : ℝ) 1).indicator 1 x = ramp b - ramp a := by
  rw [intervalIntegral.integral_of_le hab, integral_indicator_one measurableSet_Ioc,
    measureReal_restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, Real.volume_real_Ioc]
  unfold ramp
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem measurable_cell (M : ℝ) (i : ℕ) : Measurable (cell M i) :=
  (measurable_one.indicator measurableSet_Ioc).comp (by fun_prop : Measurable fun ω : ℝ ↦ 1 + M * ω - i)

theorem cell_nonneg (M : ℝ) (i : ℕ) (ω : ℝ) : 0 ≤ cell M i ω := indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem cell_le_one (M : ℝ) (i : ℕ) (ω : ℝ) : cell M i ω ≤ 1 := by
  unfold cell indicator; split_ifs <;> simp

theorem intervalIntegrable_cell (M : ℝ) (i : ℕ) (a b : ℝ) : IntervalIntegrable (cell M i) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (measurable_cell M i).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [Real.norm_of_nonneg (cell_nonneg _ _ _), norm_one]; exact cell_le_one _ _ _

theorem integral_cell {M : ℝ} (hM : 0 < M) (i : ℕ) {a b : ℝ} (hab : a ≤ b) :
    M * ∫ ω in a..b, cell M i ω = ramp (1 + M * b - i) - ramp (1 + M * a - i) := by
  have h := intervalIntegral.integral_comp_mul_add (a := a) (b := b) ((Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) hM.ne' (1 - i)
  have e : ∀ ω, cell M i ω = (Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (M * ω + (1 - i)) := fun ω ↦ by
    unfold cell; congr 1; ring
  simp_rw [e]
  rw [h, smul_eq_mul, mul_inv_cancel_left₀ hM.ne', integral_indicator_unit (by nlinarith)]
  congr 2 <;> ring

/-- The sum of a step function over the cells. -/
theorem integral_cells {N : ℕ} (hN : 2 ≤ N) (c : ℕ → ℝ) :
    ∫ ω in (0 : ℝ)..1, ∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * c i =
      1 / (N - 1) * ∑ i ∈ Finset.Ico 1 N, c i := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (0 : ℝ) < N - 1 := by linarith
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (intervalIntegrable_cell _ i 0 1).mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [intervalIntegral.integral_mul_const]
  have h := integral_cell hM i zero_le_one
  rw [Finset.mem_Ico] at hi
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
  have h2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi.2
  rw [ramp_of_one_le (by linarith), ramp_of_nonpos (by linarith), sub_zero] at h
  rw [show ∫ ω in (0 : ℝ)..1, cell (N - 1) i ω = 1 / (N - 1) by rw [eq_div_iff hM.ne', mul_comm]; linarith]

theorem exists_cell {N : ℕ} {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (hN : 2 ≤ N) :
    ∃ i ∈ Finset.Ico 1 N, 1 + (N - 1) * ω - i ∈ Ioc (0 : ℝ) 1 ∧
      ∀ c : ℕ → ℝ, ∑ j ∈ Finset.Ico 1 N, cell (N - 1) j ω * c j = c i := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (0 : ℝ) < N - 1 := by linarith
  have hs : 0 < (N - 1) * ω := mul_pos hM hω.1
  have hs' : (N - 1) * ω < N - 1 := by nlinarith [hω.2]
  set i := ⌈((N : ℝ) - 1) * ω⌉₊
  have i1 : ((N : ℝ) - 1) * ω ≤ i := Nat.le_ceil _
  have i2 : (i : ℝ) < (N - 1) * ω + 1 := Nat.ceil_lt_add_one hs.le
  have i3 : 1 ≤ i := Nat.ceil_pos.2 hs
  have i4 : i < N := by
    have : (i : ℝ) < N := by linarith
    exact_mod_cast this
  have hmem : 1 + (N - 1) * ω - i ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hi := Finset.mem_Ico.2 ⟨i3, i4⟩
  refine ⟨i, hi, hmem, fun c ↦ ?_⟩
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hj ↦ ?_]
  · rw [cell, indicator_of_mem hmem, Pi.one_apply, one_mul]
  · have : 1 + (N - 1) * ω - j ∉ Ioc (0 : ℝ) 1 := fun c ↦ hj (by
      have a1 : (j : ℝ) < i + 1 := by linarith [c.1, hmem.2]
      have a2 : (i : ℝ) < j + 1 := by linarith [c.2, hmem.1]
      have b1 : j < i + 1 := by exact_mod_cast a1
      have b2 : i < j + 1 := by exact_mod_cast a2
      omega)
    rw [cell, indicator_of_notMem this, zero_mul]

theorem interp_eq {N : ℕ} (hN : 1 ≤ N) (e : ℝ) (X : ℕ → ℝ) {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1) :
    interp N e X ω = X 1 + ∑ i ∈ Finset.Ico 1 N, ramp (1 + (N - 1) * ω - i) * (X (i + 1) - X i) + e * ω := by
  have key : ∀ s : ℝ, 1 ≤ s → ∑ i ∈ Finset.Icc 1 N, hat (s - i) * X i =
      X 1 + ∑ i ∈ Finset.Ico 1 N, ramp (s - i) * (X (i + 1) - X i) - ramp (s - N) * X N := by
    intro s hs
    induction N, hN using Nat.le_induction with
    | base => simp [hat, ramp_of_one_le hs]; ring
    | succ N hN ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hN, hat]
      have : s - ((N + 1 : ℕ) : ℝ) + 1 = s - N := by push_cast; ring
      rw [this]; ring
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [interp, key _ (by nlinarith [hω.1, mul_nonneg (sub_nonneg.2 hN') hω.1]), ramp_of_mem hω,
    ramp_of_nonpos (x := 1 + (N - 1) * ω - N) (by nlinarith [mul_le_mul_of_nonneg_left hω.2 (sub_nonneg.2 hN')])]
  ring

theorem measurable_interp (N : ℕ) (e : ℝ) (X : ℕ → ℝ) : Measurable (interp N e X) := by
  refine (Finset.measurable_fun_sum _ fun i _ ↦ ?_).add (continuous_ramp.measurable.const_mul e)
  exact (continuous_hat.measurable.comp (by fun_prop : Measurable fun ω : ℝ ↦ 1 + ((N : ℝ) - 1) * ω - i)).mul_const _

theorem sum_hat_le_one (N : ℕ) (s : ℝ) : ∑ i ∈ Finset.Icc 1 N, hat (s - i) ≤ 1 := by
  have h : ∑ i ∈ Finset.Icc 1 N, hat (s - i) = ramp s - ramp (s - N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, hat]
      have : s - ((N + 1 : ℕ) : ℝ) + 1 = s - N := by push_cast; ring
      rw [this]; ring
  rw [h]; linarith [ramp_le_one s, ramp_nonneg (s - N)]

theorem abs_sum_hat_le (N : ℕ) (X : ℕ → ℝ) (s : ℝ) :
    |∑ i ∈ Finset.Icc 1 N, hat (s - i) * X i| ≤ ∑ i ∈ Finset.Icc 1 N, |X i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hat_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hat_le_one _)

/-- Interpolated particles are spread out. -/
theorem spread_interp {N : ℕ} (hN : 2 ≤ N) {e : ℝ} (he : 0 < e) {X : ℕ → ℝ}
    (hX : ∀ i ∈ Finset.Ico 1 N, X i ≤ X (i + 1)) :
    Spread (interp N e X) (fun ω ↦ ∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * ((N - 1) * (X (i + 1) - X i)) + e)
      (fun ω ↦ ∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * (((N - 1) * (X (i + 1) - X i) + e) ^ 2)⁻¹) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (0 : ℝ) < N - 1 := by linarith
  have hg : ∀ i ∈ Finset.Ico 1 N, 0 ≤ X (i + 1) - X i := fun i hi ↦ sub_nonneg.2 (hX i hi)
  have hm : Measurable fun ω ↦ ∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * ((N - 1) * (X (i + 1) - X i)) + e :=
    (Finset.measurable_fun_sum _ fun i _ ↦ (measurable_cell _ i).mul_const _).add_const e
  have h0 : ∀ ω, 0 ≤ ∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * ((N - 1) * (X (i + 1) - X i)) + e := fun ω ↦
    add_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (cell_nonneg _ _ _) (mul_nonneg hM.le (hg i hi))) he.le
  have hii : ∀ a b, IntervalIntegrable
      (fun ω ↦ ∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * ((N - 1) * (X (i + 1) - X i))) volume a b := fun a b ↦ by
    have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (Finset.Ico 1 N)
      (f := fun i ω ↦ cell (N - 1) i ω * ((N - 1) * (X (i + 1) - X i)))
      fun i _ ↦ (intervalIntegrable_cell _ i a b).mul_const _
    convert this using 1
    funext ω; simp
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ s' →
      ∫ ω in s..s', (∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * ((N - 1) * (X (i + 1) - X i)) + e) =
        interp N e X s' - interp N e X s := by
    intro s hs s' hs' hss
    rw [intervalIntegral.integral_add (hii _ _) intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_finsetSum fun i _ ↦ (intervalIntegrable_cell _ i _ _).mul_const _,
      interp_eq (by omega) e X hs, interp_eq (by omega) e X hs', smul_eq_mul]
    have : ∀ i ∈ Finset.Ico 1 N, ∫ ω in s..s', cell (N - 1) i ω * ((N - 1) * (X (i + 1) - X i)) =
        ramp (1 + (N - 1) * s' - i) * (X (i + 1) - X i) - ramp (1 + (N - 1) * s - i) * (X (i + 1) - X i) :=
      fun i _ ↦ by
        rw [intervalIntegral.integral_mul_const, ← sub_mul, ← integral_cell hM i hss]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]; ring
  refine ⟨measurable_interp N e X, hm, h0, fun s hs s' hs' hss ↦ ?_, fun s hs s' hs' hss ↦ ?_, ?_⟩
  · have := intervalIntegral.integral_nonneg (μ := volume) hss fun ω _ ↦ h0 ω
    rw [hint s hs s' hs' hss] at this; linarith
  · rw [← hint s hs s' hs' hss, intervalIntegral.integral_of_le hss, ofReal_integral_eq_lintegral_ofReal
      ((hii s s').add intervalIntegrable_const).1 (ae_of_all _ h0)]
  · filter_upwards [ae_restrict_mem measurableSet_I] with ω hω
    obtain ⟨i, hi, -, h⟩ := exists_cell hω hN
    rw [h, h]
    exact cub_one (add_pos_of_nonneg_of_pos (mul_nonneg hM.le (hg i hi)) he)

theorem lintegral_cells {N : ℕ} (hN : 2 ≤ N) {c : ℕ → ℝ} (hc : ∀ i ∈ Finset.Ico 1 N, 0 ≤ c i) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * c i) ∂unit =
      ENNReal.ofReal (1 / (N - 1) * ∑ i ∈ Finset.Ico 1 N, c i) := by
  rw [← integral_cells hN c, integral_unit, ofReal_integral_eq_lintegral_ofReal]
  · refine integrable_finsetSum _ fun i _ ↦ ?_
    have := ((intervalIntegrable_cell (N - 1) i 0 1).mul_const (c i)).1
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at this
  · exact ae_of_all _ fun ω ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg (cell_nonneg _ _ _) (hc i hi)

end Hciz
