import ShallowRelu.Curvature
import ShallowRelu.Init
import ShallowRelu.Sanity

/-! # Printed claims that fail -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal

namespace ShallowRelu

/-- Two equal inputs, one neuron: the curvature is `4`, the printed bound is `2`. -/
theorem not_lemma7UpperPrinted : ¬ Lemma7UpperPrinted := by
  intro h
  obtain ⟨e, hn⟩ : ∃ e : Vec 1, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have he : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h1 : relu 1 = 1 := relu_of_pos zero_le_one
  set θ : Params 1 1 := fun _ ↦ (1, e)
  set x : Fin 2 → Vec 1 := fun _ ↦ e
  have hr : ∀ i, residual x (fun _ ↦ 2) θ i = 1 := fun i ↦ by
    simp only [residual, network, θ, x, he, h1]; norm_num
  have hs : ∀ j i, paperSlope x θ j i = 1 := fun j i ↦ by
    simp only [paperSlope, θ, x, he, zero_lt_one, ite_true]
  have hl : loss x (fun _ ↦ 2) θ = 1 / 2 := by simp only [loss, hr]; norm_num
  have h2 := h 2 1 1 x (fun _ ↦ 2) θ 1 (fun _ ↦ hn.le) (by rw [hl]; norm_num)
  have hv : ∀ j, velocity x (fun _ ↦ 2) θ (paperSlope x θ) j = (1, e) := fun j ↦ by
    simp only [velocity, hr, hs, θ, x, he, h1, Fin.sum_univ_two, Fintype.card_fin, mul_one, one_smul,
      ← two_smul ℝ e, smul_smul]
    norm_num
  rw [curvature, hl] at h2
  simp only [hv, hs, hn, θ] at h2
  norm_num at h2

/-- Three times the same input and three neurons: the event has probability `37/64 > 1/2`. -/
theorem not_lemma5NecessityPrinted : ¬ Lemma5NecessityPrinted := by
  intro h
  obtain ⟨hν, -⟩ := exists_isInitLaw 1 one_pos
  set ν := signLaw.prod (ballLaw 1)
  have := hν.prob
  set e : Vec 1 := EuclideanSpace.single 0 1
  have he : e ≠ 0 := by
    intro h0; have : ‖e‖ = 1 := by simp [e]
    rw [h0, norm_zero] at this; exact zero_ne_one this
  have hlog : (5 / 3 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp (5 / 3) ^ 3 ≤ 6 ^ 3 := by
      rw [← Real.exp_natCast_mul, show ((3 : ℕ) : ℝ) * (5 / 3) = ((5 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_natCast_mul]
      calc Real.exp 1 ^ 5 ≤ 2.72 ^ 5 := by
            gcongr; linarith [Real.exp_one_lt_d9]
        _ ≤ _ := by norm_num
    exact le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) h1
  have h1 := h 3 3 1 ν 2 hν (fun _ ↦ e) (fun _ ↦ 1) (1 / 2) (by norm_num) (by norm_num)
    (fun _ ↦ he) (fun _ ↦ one_ne_zero) (by
      rw [show ((3 : ℕ) : ℝ) / (1 / 2) = 6 by norm_num]; push_cast; linarith)
  set S : Set (ℝ × Vec 1) := {q | 0 < ⟪q.2, e⟫_ℝ ∧ 0 < q.1 * 1}
  have hS : MeasurableSet S := measurableSet_pattern e 1
  have hq : ν S = 1 / 4 := hν.quarter he one_ne_zero
  have hq' : ν.real Sᶜ = 3 / 4 := by
    rw [probReal_compl_eq_one_sub hS, Measure.real, hq]; norm_num
  have hev : {θ : Params 3 1 | WellInitialized (fun _ : Fin 3 ↦ e) (fun _ ↦ 1) θ} =
      (Set.univ.pi fun _ : Fin 3 ↦ Sᶜ)ᶜ := by
    ext θ
    simp [WellInitialized, S, not_or, Set.mem_pi]
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin 3 ↦ Sᶜ) :=
    MeasurableSet.univ_pi fun _ ↦ hS.compl
  have h2 : (initMeasure 3 ν).real
      {θ : Params 3 1 | WellInitialized (fun _ : Fin 3 ↦ e) (fun _ ↦ 1) θ} = 37 / 64 := by
    rw [hev, probReal_compl_eq_one_sub hm]
    have h3 : (initMeasure 3 ν).real (Set.univ.pi fun _ : Fin 3 ↦ Sᶜ) = (3 / 4) ^ 3 := by
      rw [initMeasure, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      simp only [← measureReal_def, hq', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h3]; norm_num
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by norm_num)] at h3
  rw [Measure.real] at h2
  rw [h2] at h3
  norm_num at h3

/-- Inputs drawn uniformly among the `±eₖ`: two of them coincide with probability at least `1/(2d)²`,
which is larger than an `ε` for which the printed lemma would need `d ≥ C (4 + 2 log(1/ε))`. -/
theorem not_lemma3Printed : ¬ Lemma3Printed := by
  intro h
  obtain ⟨C, hC, h⟩ := h 1 1 1 1 1 one_pos one_pos le_rfl le_rfl one_pos
  obtain ⟨m, hm⟩ := exists_nat_ge (20 * C + 1)
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : 0 < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
  set d := m ^ 2 with hd
  have hd0 : 0 < d := by positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  -- the law
  set P : Measure (Fin d × Bool) := ((2 * d : ℕ) : ℝ≥0∞)⁻¹ • Measure.count
  have hPs : ∀ a, P {a} = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := fun a ↦ by simp [P]
  have hPr : ∀ a, P.real {a} = 1 / (2 * d) := fun a ↦ by
    rw [Measure.real, hPs]; simp [mul_comm]
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm d 2]
    exact ENNReal.inv_mul_cancel (by simp; omega) (ENNReal.natCast_ne_top _)⟩
  set f : Fin d × Bool → Vec d × ℝ := fun a ↦
    ((if a.2 then (1 : ℝ) else -1) • EuclideanSpace.single a.1 1, 1)
  have hf : Measurable f := measurable_of_finite f
  set μ := P.map f
  have hμ : IsProbabilityMeasure μ :=
    inferInstance
  have hfn : ∀ a, ‖(f a).1‖ = 1 := fun a ↦ by
    simp only [f, norm_smul]; split_ifs <;> simp
  have hint : ∀ g : Vec d × ℝ → ℝ, Continuous g → ∫ q, g q ∂μ = 1 / (2 * d) * ∑ a, g (f a) := by
    intro g hg
    rw [integral_map hf.aemeasurable hg.aestronglyMeasurable, integral_fintype Integrable.of_finite,
      Finset.mul_sum]
    simp only [hPr, smul_eq_mul]
  have hin : ∀ (v : Vec d) a, ⟪v, (f a).1⟫_ℝ = (if a.2 then (1 : ℝ) else -1) * v a.1 := fun v a ↦ by
    simp only [f, inner_smul_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  -- the dimension is large enough
  set ε : ℝ := 1 / (8 * d ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hdim : C * (((2 : ℕ) : ℝ) ^ 2 + (2 : ℕ) * Real.log (1 / ε)) ≤ d := by
    have h1 : Real.log (1 / ε) ≤ 8 * m := by
      have h2 : 1 / ε ≤ (2 * m) ^ 4 := by
        rw [hε, hd]; push_cast; field_simp; nlinarith [pow_pos (by linarith : (0 : ℝ) < m) 4]
      calc _ ≤ Real.log ((2 * m) ^ 4) := Real.log_le_log (by positivity) h2
        _ = 4 * Real.log (2 * m) := by rw [Real.log_pow]; norm_num
        _ ≤ 4 * (2 * m - 1) := by gcongr; exact Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ _ := by linarith
    calc _ ≤ C * (4 * m + 2 * (8 * m)) := by
          push_cast; gcongr; linarith
      _ = 20 * C * m := by ring
      _ ≤ m * m := by gcongr; linarith
      _ = d := by rw [hd]; push_cast; ring
  have m1 : MeasurableSet {q : Vec d × ℝ | 1 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 1} :=
    (measurableSet_le measurable_const measurable_fst.norm).inter
      (measurableSet_le measurable_fst.norm measurable_const)
  have m2 : MeasurableSet {q : Vec d × ℝ | 1 ≤ |q.2| ∧ |q.2| ≤ 1} :=
    (measurableSet_le measurable_const measurable_snd.norm).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  have key := h 2 d μ ε two_pos hε0 (by
      rw [hε, div_le_one (by positivity)]; nlinarith) hμ
    ((ae_map_iff hf.aemeasurable m1).2 (ae_of_all _ fun a ↦ ⟨(hfn a).ge, (hfn a).le⟩))
    ((ae_map_iff hf.aemeasurable m2).2 (ae_of_all _ fun a ↦ by simp [f]))
    (fun v ↦ by
      rw [hint (fun q ↦ ⟪v, q.1⟫_ℝ) (by fun_prop)]
      simp [hin, Fintype.sum_prod_type])
    (fun v ↦ by
      rw [hint (fun q ↦ ⟪v, q.1⟫_ℝ ^ 2) (by fun_prop), EuclideanSpace.norm_sq_eq]
      simp only [hin, Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
        Real.norm_eq_abs, sq_abs, mul_pow, neg_one_sq, one_pow, one_mul, ← two_mul, ← Finset.mul_sum]
      field_simp) hdim
  -- both inputs are `e₀` with probability at least `1/(2d)²`
  set a₀ : Fin d × Bool := (⟨0, hd0⟩, true)
  have hsub : (Set.univ.pi fun _ : Fin 2 ↦ ({f a₀} : Set (Vec d × ℝ))) ⊆
      {D | ¬ LowCorrelation (fun i ↦ (D i).1) 1 1 1} := by
    intro D hD hlow
    have hDi : ∀ i, (D i).1 = (f a₀).1 := fun i ↦ by rw [show D i = f a₀ from hD i (mem_univ i)]
    simp only [hDi] at hlow
    have h1 := (abs_le.1 (abs_norm_sq_sub_le (fun _ : Fin 2 ↦ (f a₀).1) fun _ ↦ 1)).2
    have h2 : ‖∑ _i : Fin 2, (1 : ℝ) • (f a₀).1‖ ^ 2 = 4 := by
      rw [Fin.sum_univ_two, one_smul, ← two_smul ℝ, norm_smul, hfn]; norm_num
    rw [h2] at h1
    simp only [hfn, Fin.sum_univ_two] at h1
    have h3 : 1 ≤ √((Fintype.card (Fin 2) : ℕ) : ℝ) := by
      rw [Real.one_le_sqrt]; simp
    have h4 : (1 : ℝ) ^ 2 / (2 * √((Fintype.card (Fin 2) : ℕ) : ℝ)) * (1 / 1) ≤ 1 / 2 := by
      rw [div_one, mul_one, one_pow]
      exact one_div_le_one_div_of_le two_pos (by linarith)
    unfold LowCorrelation at hlow
    linarith
  have hpt : ((2 * d : ℕ) : ℝ≥0∞)⁻¹ ≤ μ {f a₀} := by
    rw [Measure.map_apply hf (measurableSet_singleton _), ← hPs a₀]
    exact measure_mono (by simp)
  have hlow : ((2 * d : ℕ) : ℝ≥0∞)⁻¹ ^ 2 ≤ ENNReal.ofReal ε := by
    refine le_trans ?_ ((measure_mono hsub).trans key)
    rw [Measure.pi_pi, Fin.prod_univ_two, pow_two]
    gcongr
  have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlow
  rw [ENNReal.toReal_ofReal hε0.le, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    hε, inv_pow, ← one_div] at h5
  have h6 : 1 / (8 * (d : ℝ) ^ 2) < 1 / (((2 * d : ℕ) : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast; nlinarith [pow_pos hd' 2]
  linarith

end ShallowRelu
