import ShallowRelu.Init
import TauCeti.Analysis.InnerProductSpace.CoveringNumber
import TauCeti.Analysis.InnerProductSpace.BilinearNet

/-! # Random data: Lemma 3 and Corollary 1 -/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace ShallowRelu

/-! ### A net bound for the interaction -/

theorem isSymmetric_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (x : ι → Vec d) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.gram ℝ x - Matrix.diagonal fun i ↦ ‖x i‖ ^ 2)).IsSymmetric := by
  have h : (Matrix.gram ℝ x - Matrix.diagonal fun i ↦ ‖x i‖ ^ 2).IsHermitian :=
    (Matrix.isHermitian_gram ℝ x).sub (Matrix.isHermitian_diagonal _)
  have h1 := Matrix.isSymmetric_toEuclideanLin_iff.2 h
  rwa [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at h1

theorem exists_net (n : ℕ) : ∃ N : Finset (EuclideanSpace ℝ (Fin n)), (N.card : ℝ) ≤ 9 ^ n ∧
    (∀ v ∈ N, ‖v‖ = 1) ∧ ∀ (d : ℕ) (x : Fin n → Vec d) (M : ℝ), 0 ≤ M →
      (∀ v ∈ N, |‖∑ i, v i • x i‖ ^ 2 - ∑ i, v i ^ 2 * ‖x i‖ ^ 2| ≤ M) → interaction x ≤ 2 * M := by
  obtain ⟨N, h1, h2, h3⟩ := TauCeti.exists_finset_isCover_coordinateSphere (𝕜 := ℝ)
    (Finset.univ : Finset (Fin n)) (η := 1 / 4) (by norm_num)
  have h1' : ∀ v ∈ N, ‖v‖ = 1 := fun v hv ↦ (h1 hv).1
  refine ⟨N, ?_, h1', fun d x M hM hN ↦ ?_⟩
  · refine h3.trans (le_of_eq ?_)
    simp; norm_num
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.gram ℝ x - Matrix.diagonal fun i ↦ ‖x i‖ ^ 2)
    with hT
  have hsph : ∀ v, ‖v‖ = 1 → |⟪v, T v⟫_ℝ| ≤ M + ‖T‖ / 2 := by
    intro v hv
    obtain ⟨u, hu, hvu⟩ := h2.exists_norm_sub_le (show v ∈ _ from ⟨hv, by simp⟩)
    have h4 := ContinuousLinearMap.abs_real_inner_sub_le T (η := 1 / 4) hv.le (h1' u hu).le
      (by simpa using hvu) (by simpa using hvu)
    have h5 := hN u hu
    rw [norm_sq_sub_eq, ← hT] at h5
    have := abs_sub_abs_le_abs_sub ⟪v, T v⟫_ℝ ⟪u, T u⟫_ℝ
    linarith
  have h6 : ‖T‖ ≤ M + ‖T‖ / 2 := by
    conv_lhs => rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T (isSymmetric_gram x)]
    refine ciSup_le fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      positivity
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h7 := hsph (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne'])
    rw [map_smul, inner_smul_left, inner_smul_right] at h7
    convert! h7 using 2
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, RCLike.conj_to_real, real_inner_comm]
    field_simp
  have : interaction x = ‖T‖ := rfl
  linarith

/-! ### Exponential moments of the quadratic form -/

section Moments
variable {d : ℕ} {μ : Measure (Vec d × ℝ)} {cx Cx cy Cy Kd : ℝ}

theorem IsDataLaw.lintegral_exp (h : IsDataLaw μ cx Cx cy Cy Kd) (v : Vec d) :
    ∫⁻ q, ENNReal.ofReal (Real.exp ⟪v, q.1⟫_ℝ) ∂μ ≤
      ENNReal.ofReal (Real.exp (Kd ^ 2 * ‖v‖ ^ 2 / (2 * d))) := by
  have := h.prob
  have hi : Integrable (fun q : Vec d × ℝ ↦ Real.exp ⟪v, q.1⟫_ℝ) μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (‖v‖ * Cx)) ?_
    filter_upwards [h.norm_fst] with q hq
    rw [Real.norm_eq_abs, Real.abs_exp]
    apply Real.exp_le_exp.2
    exact (real_inner_le_norm _ _).trans (by gcongr; exact hq.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun q ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (h.subgaussian v)

theorem quadratic_mgf (h : IsDataLaw μ cx Cx cy Cy Kd) {m κ : ℝ} (hκ : κ = 8 * m ^ 2 * Kd ^ 2 / d)
    (hm : κ ≤ |m|) (n : ℕ) : ∀ (v : Fin n → ℝ) (S : Vec d), ∑ i, v i ^ 2 ≤ 1 →
    ∫⁻ D, ENNReal.ofReal (Real.exp (m * (‖S + ∑ i, v i • (D i).1‖ ^ 2 - ‖S‖ ^ 2 -
      ∑ i, v i ^ 2 * ‖(D i).1‖ ^ 2))) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal (Real.exp (κ * (∑ i, v i ^ 2) * (‖S‖ ^ 2 + Cx ^ 2))) := by
  have := h.prob
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  induction n with
  | zero => intro v S _; simp
  | succ n ih =>
    intro v S hv
    rw [Fin.sum_univ_succ] at hv
    set s := ∑ i : Fin n, v i.succ ^ 2
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hs1 : s ≤ 1 := by nlinarith [sq_nonneg (v 0)]
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    set F : (Vec d × ℝ) × (Fin n → Vec d × ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp
      (2 * m * v 0 * ⟪S, z.1.1⟫_ℝ)) * ENNReal.ofReal (Real.exp (m * (‖(S + v 0 • z.1.1) +
        ∑ i, v i.succ • (z.2 i).1‖ ^ 2 - ‖S + v 0 • z.1.1‖ ^ 2 -
        ∑ i, v i.succ ^ 2 * ‖(z.2 i).1‖ ^ 2)))
    have hF : Measurable F := by fun_prop
    have h1 : ∀ D : Fin (n + 1) → Vec d × ℝ, ENNReal.ofReal (Real.exp (m * (‖S + ∑ i, v i •
        (D i).1‖ ^ 2 - ‖S‖ ^ 2 - ∑ i, v i ^ 2 * ‖(D i).1‖ ^ 2))) =
        F (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Vec d × ℝ) 0 D) := by
      intro D
      have e1 : MeasurableEquiv.piFinSuccAbove (fun _ ↦ Vec d × ℝ) 0 D =
        (D 0, fun i : Fin n ↦ D i.succ) := rfl
      rw [e1]
      simp only [F]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc, norm_add_sq_real S (v 0 • (D 0).1),
        norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [h1]
    rw [hmp.lintegral_comp hF, lintegral_prod _ hF.aemeasurable]
    have h2 : ∀ᵐ z ∂μ, ∫⁻ D, F (z, D) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
        ENNReal.ofReal (Real.exp (κ * s * (‖S‖ ^ 2 + Cx ^ 2) + κ * s * v 0 ^ 2 * Cx ^ 2)) *
          ENNReal.ofReal (Real.exp ⟪(2 * v 0 * (m + κ * s)) • S, z.1⟫_ℝ) := by
      filter_upwards [h.norm_fst] with z hz
      simp only [F]
      rw [lintegral_const_mul _ (by fun_prop)]
      refine (mul_le_mul_right (ih (fun i ↦ v i.succ) (S + v 0 • z.1) hs1) _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.2
      rw [norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs,
        inner_smul_left, RCLike.conj_to_real]
      have h3 : ‖z.1‖ ^ 2 ≤ Cx ^ 2 := by gcongr; exact hz.2
      have h4 : κ * s * (v 0 ^ 2 * ‖z.1‖ ^ 2) ≤ κ * s * (v 0 ^ 2 * Cx ^ 2) := by gcongr
      change _ + κ * s * _ ≤ _
      linarith
    have hm1 : Measurable fun z : Vec d × ℝ ↦
        ENNReal.ofReal (Real.exp ⟪(2 * v 0 * (m + κ * s)) • S, z.1⟫_ℝ) := by fun_prop
    refine (lintegral_mono_ae h2).trans ?_
    rw [lintegral_const_mul _ hm1]
    refine (mul_le_mul_right (h.lintegral_exp _) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.2
    rw [Fin.sum_univ_succ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    change _ ≤ κ * (v 0 ^ 2 + s) * _
    have h5 : (m + κ * s) ^ 2 ≤ 4 * m ^ 2 := by
      have h6 : |m + κ * s| ≤ 2 * |m| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ κ * s)]
        nlinarith
      have := pow_le_pow_left₀ (abs_nonneg _) h6 2
      rw [mul_pow, sq_abs, sq_abs] at this
      linarith
    have h7 : Kd ^ 2 * ((2 * v 0 * (m + κ * s)) ^ 2 * ‖S‖ ^ 2) / (2 * d) ≤
        κ * v 0 ^ 2 * ‖S‖ ^ 2 := by
      calc _ = 2 * Kd ^ 2 * v 0 ^ 2 * ‖S‖ ^ 2 / d * (m + κ * s) ^ 2 := by ring
        _ ≤ 2 * Kd ^ 2 * v 0 ^ 2 * ‖S‖ ^ 2 / d * (4 * m ^ 2) := by gcongr
        _ = _ := by rw [hκ]; ring
    have h8 : κ * s * v 0 ^ 2 * Cx ^ 2 ≤ κ * v 0 ^ 2 * Cx ^ 2 := by
      have : 0 ≤ κ * (v 0 ^ 2 * Cx ^ 2) := by positivity
      nlinarith
    linarith

/-- Tail of the quadratic form of `XᵀX - D_X` at a unit vector. -/
theorem quadratic_tail (h : IsDataLaw μ cx Cx cy Cy Kd) (hCx : 0 < Cx) (hK : 0 < Kd) (hd : 0 < d)
    {n : ℕ} {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 2 * Cx ^ 2) :
    (Measure.pi fun _ : Fin n ↦ μ) {D | t ≤ |‖∑ i, v i • (D i).1‖ ^ 2 -
      ∑ i, v i ^ 2 * ‖(D i).1‖ ^ 2|} ≤
      ENNReal.ofReal (2 * Real.exp (-(d * t ^ 2 / (32 * Kd ^ 2 * Cx ^ 2)))) := by
  have := h.prob
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set m := d * t / (16 * Kd ^ 2 * Cx ^ 2) with hm
  have hm0 : 0 < m := by positivity
  set Q : (Fin n → Vec d × ℝ) → ℝ := fun D ↦ ‖∑ i, v i • (D i).1‖ ^ 2 -
    ∑ i, v i ^ 2 * ‖(D i).1‖ ^ 2
  have side : ∀ l : ℝ, |l| = m → (Measure.pi fun _ : Fin n ↦ μ) {D | m * t ≤ l * Q D} ≤
      ENNReal.ofReal (Real.exp (-(d * t ^ 2 / (32 * Kd ^ 2 * Cx ^ 2)))) := by
    intro l hl
    have hl2 : l ^ 2 = m ^ 2 := by rw [← sq_abs, hl]
    have h1 := quadratic_mgf h (m := l) (κ := 8 * l ^ 2 * Kd ^ 2 / d) rfl (by
      rw [hl2, hl, div_le_iff₀ hd']
      have : 8 * m * Kd ^ 2 ≤ d := by
        rw [hm, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : 0 < d * Kd ^ 2 := by positivity
        nlinarith
      nlinarith) n v 0 hv.le
    simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, hv, mul_one] at h1
    have h2 : {D | m * t ≤ l * Q D} ⊆ {D | ENNReal.ofReal (Real.exp (m * t)) ≤
        ENNReal.ofReal (Real.exp (l * Q D))} := fun D hD ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hD)
    refine (measure_mono h2).trans ((meas_ge_le_lintegral_div (by fun_prop)
      (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).trans ?_)
    refine (ENNReal.div_le_div_right h1 _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.2
    rw [hl2, hm]
    apply le_of_eq; field_simp; ring
  have hsub : {D | t ≤ |Q D|} ⊆ {D | m * t ≤ m * Q D} ∪ {D | m * t ≤ (-m) * Q D} := by
    intro D hD
    simp only [mem_ofPred_eq, mem_union] at hD ⊢
    rcases le_abs.1 hD with h | h
    · left; gcongr
    · right; rw [neg_mul, ← mul_neg]; gcongr
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add (side _ (abs_of_pos hm0)) (side _ (by rw [abs_neg, abs_of_pos hm0]))

end Moments

/-! ### Lemma 3 -/

theorem lemma3 : Lemma3 := by
  intro cx Cx cy Cy Kd hcx hcy hx hy hK
  have hCx : 0 < Cx := hcx.trans_le hx
  have hCy : 0 < Cy := hcy.trans_le hy
  set c := cx ^ 2 / 4 * (cy / Cy)
  have hc : 0 < c := by positivity
  have hcC : c ≤ 2 * Cx ^ 2 := by
    have h1 : cy / Cy ≤ 1 := (div_le_one hCy).2 hy
    have h2 : cx ^ 2 ≤ Cx ^ 2 := by gcongr
    have h3 : c ≤ cx ^ 2 / 4 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [sq_nonneg Cx]
  refine ⟨3 * (32 * Kd ^ 2 * Cx ^ 2 / c ^ 2), by positivity, fun n d μ ε hn hε hε1 h hd ↦ ?_⟩
  have := h.prob
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd
    exact_mod_cast this
  obtain ⟨N, hN, hN1, hNb⟩ := exists_net n
  set t := c / √n
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 2 * Cx ^ 2 := (div_le_self hc.le (Real.one_le_sqrt.2 hn')).trans hcC
  have hsub : {D : Fin n → Vec d × ℝ | ¬ LowCorrelation (fun i ↦ (D i).1) cx cy Cy} ⊆
      ⋃ v ∈ N, {D | t ≤ |‖∑ i, v i • (D i).1‖ ^ 2 - ∑ i, v i ^ 2 * ‖(D i).1‖ ^ 2|} := by
    intro D hD
    by_contra hno
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le, exists_prop, not_and] at hno
    apply hD
    -- the maximum over the net is still below `t`
    obtain ⟨M, hM0, hMt, hM⟩ : ∃ M, 0 ≤ M ∧ M < t ∧ ∀ v ∈ N, |‖∑ i, v i • (D i).1‖ ^ 2 -
        ∑ i, v i ^ 2 * ‖(D i).1‖ ^ 2| ≤ M := by
      rcases N.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, ht, by simp⟩
      · obtain ⟨v, hv, hmax⟩ := N.exists_max_image (fun v ↦ |‖∑ i, v i • (D i).1‖ ^ 2 -
          ∑ i, v i ^ 2 * ‖(D i).1‖ ^ 2|) hne
        exact ⟨_, abs_nonneg _, hno v hv, hmax⟩
    have h1 := hNb d (fun i ↦ (D i).1) M hM0 hM
    unfold LowCorrelation
    rw [Fintype.card_fin]
    refine h1.trans_lt ?_
    calc 2 * M < 2 * t := by linarith
      _ = _ := by simp only [t, c]; ring
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h1 : ∀ v ∈ N, (Measure.pi fun _ : Fin n ↦ μ) {D | t ≤ |‖∑ i, v i • (D i).1‖ ^ 2 -
      ∑ i, v i ^ 2 * ‖(D i).1‖ ^ 2|} ≤ ENNReal.ofReal (2 * (Real.exp (-3 * n) * ε)) := by
    intro v hv
    have h2 : ∑ i, v i ^ 2 = 1 := by
      have := hN1 v hv
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      simpa using this
    refine (quadratic_tail h hCx hK hd0 h2 ht ht1).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 3 * n + Real.log (1 / ε) ≤ d * t ^ 2 / (32 * Kd ^ 2 * Cx ^ 2) := by
      have h4 : t ^ 2 = c ^ 2 / n := by rw [div_pow, Real.sq_sqrt (by linarith)]
      calc 3 * n + Real.log (1 / ε) ≤ 3 * (n + Real.log (1 / ε)) := by linarith
        _ = 3 * (32 * Kd ^ 2 * Cx ^ 2 / c ^ 2) * (n ^ 2 + n * Real.log (1 / ε)) *
            (c ^ 2 / n) / (32 * Kd ^ 2 * Cx ^ 2) := by field_simp
        _ ≤ _ := by rw [h4]; gcongr
    have h5 : Real.exp (-3 * n) * ε = Real.exp (-(3 * n + Real.log (1 / ε))) := by
      rw [neg_add, Real.exp_add, one_div, Real.log_inv, neg_neg, Real.exp_log hε]; ring_nf
    rw [h5]; gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have h6 : (9 : ℝ) ^ n * 2 * Real.exp (-3 * n) ≤ 1 := by
    have h7 : (18 : ℝ) ≤ Real.exp 3 := by
      have := Real.exp_one_gt_d9
      have h8 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h8]
      calc (18 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ _ := by gcongr; linarith
    have h9 : Real.exp (-3 * n) = (Real.exp 3 ^ n)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]; ring_nf
    rw [h9, ← div_eq_mul_inv, div_le_one (by positivity)]
    calc (9 : ℝ) ^ n * 2 ≤ 9 ^ n * 2 ^ n := by
          gcongr; exact le_self_pow₀ (by norm_num) hn.ne'
      _ = 18 ^ n := by rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr
  calc (N.card : ℝ) * (2 * (Real.exp (-3 * n) * ε)) ≤ 9 ^ n * (2 * (Real.exp (-3 * n) * ε)) := by
        gcongr
    _ = (9 ^ n * 2 * Real.exp (-3 * n)) * ε := by ring
    _ ≤ 1 * ε := by gcongr
    _ = ε := one_mul ε

/-! ### Corollary 1 -/

theorem prod_le_of_slice {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {ν : Measure B} [IsProbabilityMeasure μ] [SFinite ν] {S : Set (A × B)} (hS : MeasurableSet S)
    {c : ℝ≥0∞} (h : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' S) ≤ c) : (μ.prod ν) S ≤ c := by
  rw [Measure.prod_apply hS]
  exact (lintegral_mono_ae h).trans (by simp)

/-- The initialization is bad for the data. -/
def badInit (n p d : ℕ) (Cy : ℝ) : Set ((Fin n → Vec d × ℝ) × Params p d) :=
  {ω | ¬ (WellInitialized (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2 ∧
    loss (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2 ≤ 2 * Cy ^ 2)}

theorem measurableSet_badInit (n p d : ℕ) (Cy : ℝ) : MeasurableSet (badInit n p d Cy) := by
  have hr := relu_continuous.measurable
  have h1 : MeasurableSet {ω : (Fin n → Vec d × ℝ) × Params p d |
      WellInitialized (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2} := by
    have : {ω : (Fin n → Vec d × ℝ) × Params p d |
        WellInitialized (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2} =
        ⋂ i, ⋃ j, ({ω | 0 < ⟪(ω.2 j).2, (ω.1 i).1⟫_ℝ} ∩ {ω | 0 < (ω.2 j).1 * (ω.1 i).2}) := by
      ext; simp [WellInitialized]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun j ↦
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
  have h2 : MeasurableSet {ω : (Fin n → Vec d × ℝ) × Params p d |
      loss (fun i ↦ (ω.1 i).1) (fun i ↦ (ω.1 i).2) ω.2 ≤ 2 * Cy ^ 2} := by
    refine measurableSet_le ?_ measurable_const
    unfold loss residual network
    fun_prop
  exact (h1.inter h2).compl

theorem badInit_le {n p d : ℕ} {μ : Measure (Vec d × ℝ)} {ν : Measure (ℝ × Vec d)}
    {K cx Cx cy Cy ε : ℝ} [IsProbabilityMeasure μ] (hν : IsInitLaw ν K) (hn : 0 < n) (hε : 0 < ε)
    (hb : ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ μ),
      DataBounds (fun i ↦ (D i).1) (fun i ↦ (D i).2) cx Cx cy Cy)
    (hp : 4 * Real.log (4 * n / ε) * (1 + (K ^ 2 / 2 * (Cx / Cy)) ^ 2) ≤ p) :
    ((Measure.pi fun _ : Fin n ↦ μ).prod (initMeasure p ν)) (badInit n p d Cy) ≤
      ENNReal.ofReal ε := by
  have := hν.prob
  refine prod_le_of_slice (measurableSet_badInit n p d Cy) ?_
  filter_upwards [hb] with D hD
  refine (measure_mono fun θ hθ ↦ ?_).trans (init_good hν hn hε hD hp)
  exact hθ

theorem corollary1 : Corollary1 := by
  intro cx Cx cy Cy Kd hcx hcy hx hy hK
  obtain ⟨C, hC, h3⟩ := lemma3 cx Cx cy Cy Kd hcx hcy hx hy hK
  refine ⟨3 * C, by positivity, fun n p d μ ν K ε hn hε hε1 hμ hν hasym hp hd ↦ ?_⟩
  have := hμ.prob
  have := hν.prob
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := h3 n d μ (ε / 3) hn (by positivity) (by linarith) hμ (by
    refine le_trans ?_ hd
    have e1 : Real.log (1 / (ε / 3)) = Real.log 3 + Real.log (1 / ε) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
    have e2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
    have e3 : (n : ℝ) ^ 2 + n * Real.log (1 / (ε / 3)) ≤ 3 * (n ^ 2 + n * Real.log (1 / ε)) := by
      rw [e1]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) hlog]
    calc _ ≤ C * (3 * (n ^ 2 + n * Real.log (1 / ε))) := by gcongr
      _ = _ := by ring)
  set P := (Measure.pi fun _ : Fin n ↦ μ).prod (initMeasure p ν)
  have hb : ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ μ),
      DataBounds (fun i ↦ (D i).1) (fun i ↦ (D i).2) cx Cx cy Cy := by
    have : ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ i,
        (cx ≤ ‖(D i).1‖ ∧ ‖(D i).1‖ ≤ Cx) ∧ (cy ≤ |(D i).2| ∧ |(D i).2| ≤ Cy) :=
      ae_all_iff.2 fun i ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae
        (hμ.norm_fst.and hμ.abs_snd)
    filter_upwards [this] with D hD
    exact ⟨hcx, hcy, fun i ↦ (hD i).1.1, fun i ↦ (hD i).1.2, fun i ↦ (hD i).2.1,
      fun i ↦ (hD i).2.2⟩
  -- the four bad events
  set S₁ : Set ((Fin n → Vec d × ℝ) × Params p d) :=
    Prod.fst ⁻¹' {D | ¬ LowCorrelation (fun i ↦ (D i).1) cx cy Cy}
  set S₂ : Set ((Fin n → Vec d × ℝ) × Params p d) := badInit n p d Cy
  set S₃ : Set ((Fin n → Vec d × ℝ) × Params p d) :=
    Prod.fst ⁻¹' {D | ¬ DataBounds (fun i ↦ (D i).1) (fun i ↦ (D i).2) cx Cx cy Cy}
  set S₄ : Set ((Fin n → Vec d × ℝ) × Params p d) :=
    Prod.snd ⁻¹' {θ | ¬ ∀ j, ‖(θ j).2‖ ≤ |(θ j).1|}
  have hsub : {ω : (Fin n → Vec d × ℝ) × Params p d | ¬ ConvergesAtRate (fun i ↦ (ω.1 i).1)
      (fun i ↦ (ω.1 i).2) (6 / 5 * (cx ^ 2 / Cx) * cy) ω.2} ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro ω hω
    by_contra hno
    simp only [S₁, S₂, S₃, S₄, badInit, mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hno
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hno
    exact hω (converges_of_good (g2.1 ⟨0, hn⟩).choose.pos g3 g1 g4 g2.1 g2.2)
  have m1 : P S₁ ≤ ENNReal.ofReal (ε / 3) :=
    by
    simp only [P, S₁, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
    exact h1
  have m3 : P S₃ = 0 := Measure.quasiMeasurePreserving_fst.preimage_null (ae_iff.1 hb)
  have m4 : P S₄ = 0 := Measure.quasiMeasurePreserving_snd.preimage_null
    (ae_init (P := fun q ↦ ‖q.2‖ ≤ |q.1|) hasym)
  have e4 : 4 * n / (2 * ε / 3) = 6 * n / ε := by field_simp; norm_num
  have m2 : P S₂ ≤ ENNReal.ofReal (2 * ε / 3) :=
    badInit_le hν hn (by positivity) hb (by rwa [e4])
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [m4, add_zero]
  refine (measure_union_le _ _).trans ?_
  rw [m3, add_zero]
  refine (measure_union_le _ _).trans ((add_le_add m1 m2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq; congr 1; ring

end ShallowRelu
