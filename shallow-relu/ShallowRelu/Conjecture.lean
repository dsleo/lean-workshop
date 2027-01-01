import ShallowRelu.Typical
import ShallowRelu.Existence
import ShallowRelu.Sanity

/-!
# Conjecture 1 fails for unbalanced labels

Take orthonormal inputs, one label `1` and all the others `-1`. After the extinction phase of Lemma 8, a neuron
that is active on the lone example is active on no other one. The mean of `aⱼ²` over these neurons stays bounded,
because it is tied to the output on this single example. So this residual decays at a rate of order `1/n`, and the
average curvature cannot be of order `1/√n`.
-/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal

namespace ShallowRelu

section Lone
variable {ι : Type*} [Fintype ι] {p d : ℕ} {x : ι → Vec d} {y : ι → ℝ} {θ : ℝ → Params p d}
  {s : ℝ → Fin p → ι → ℝ}

/-- If from time `T` on the neurons active on example `o` are active on no other example, the residual of `o`
decays at most at a rate of order `1/n`. -/
theorem lone_residual (h : IsGradientFlow x y θ s) (ho : OrthogonalInputs x) (hx : ∀ i, ‖x i‖ = 1)
    (o : ι) (hyo : y o = 1) (hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|) {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t)
    (hlone : ∀ v, T ≤ v → ∀ j, 0 < ⟪(θ v j).2, x o⟫_ℝ →
      0 ≤ (θ v j).1 ∧ ∀ i, i ≠ o → ⟪(θ v j).2, x i⟫_ℝ ≤ 0)
    (hsmall : |network (θ T) (x o)| ≤ 1 / 2) :
    1 / 4 * Real.exp (-(2 * ((1 / p) * ∑ j, (θ 0 j).1 ^ 2 + 5) / Fintype.card ι) * (t - T)) ≤
      residual x y (θ t) o ^ 2 := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := by
    have : Nonempty ι := ⟨o⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  set M := (1 / (p : ℝ)) * ∑ j, (θ 0 j).1 ^ 2
  set r : ℝ → ℝ := fun v ↦ residual x y (θ v) o
  set G : ℝ → Fin p → ℝ := fun v j ↦
    relu ⟪(θ v j).2, x o⟫_ℝ ^ 2 + (θ v j).1 ^ 2 * paperSlope x (θ v) j o
  have hG0 : ∀ v j, 0 ≤ G v j := fun v j ↦ by
    have : 0 ≤ paperSlope x (θ v) j o := by unfold paperSlope; split_ifs <;> norm_num
    positivity
  have hxne : ∀ i, x i ≠ 0 := fun i h0 ↦ by simpa [h0] using hx i
  have hG1 : ∀ v, T ≤ v → ∀ j,
      G v j ≤ (θ 0 j).1 ^ 2 + 2 * ((θ v j).1 * relu ⟪(θ v j).2, x o⟫_ℝ) := by
    intro v hv j
    rcases lt_or_ge 0 ⟪(θ v j).2, x o⟫_ℝ with hu | hu
    · obtain ⟨ha, hoth⟩ := hlone v hv j hu
      have h1 := h.sq_sub_sum_relu ho hxne j (hT.trans hv)
      have h2 : ∑ i, relu ⟪(θ v j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2 = relu ⟪(θ v j).2, x o⟫_ℝ ^ 2 := by
        rw [Finset.sum_eq_single o]
        · rw [hx]; simp
        · intro i _ hi; rw [relu_of_nonpos (hoth i hi)]; simp
        · simp
      have h3 : 0 ≤ ∑ i, relu ⟪(θ 0 j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2 := by positivity
      have h4 : relu ⟪(θ v j).2, x o⟫_ℝ ≤ (θ v j).1 := by
        calc _ ≤ |⟪(θ v j).2, x o⟫_ℝ| := relu_le_abs _
          _ ≤ ‖(θ v j).2‖ * ‖x o‖ := abs_real_inner_le_norm _ _
          _ ≤ |(θ v j).1| := by rw [hx, mul_one]; exact h.norm_le_abs j (hb j) (hT.trans hv)
          _ = _ := abs_of_nonneg ha
      have h5 : paperSlope x (θ v) j o = 1 := by simp [paperSlope, hu]
      have h6 := mul_le_mul_of_nonneg_right h4 (relu_nonneg ⟪(θ v j).2, x o⟫_ℝ)
      simp only [G, h5]
      nlinarith
    · have h5 : paperSlope x (θ v) j o = 0 := by simp [paperSlope, hu]
      simp only [G, h5, relu_of_nonpos hu]
      nlinarith [sq_nonneg (θ 0 j).1]
  have hS : ∀ v, T ≤ v → (1 / (p : ℝ)) * ∑ j, G v j ≤ M + 2 * (1 - r v) := by
    intro v hv
    have e : 1 - r v = (1 / (p : ℝ)) * ∑ j, (θ v j).1 * relu ⟪(θ v j).2, x o⟫_ℝ := by
      simp [r, residual, network, hyo]
    calc _ ≤ (1 / (p : ℝ)) * ∑ j, ((θ 0 j).1 ^ 2 + 2 * ((θ v j).1 * relu ⟪(θ v j).2, x o⟫_ℝ)) := by
          gcongr with j; exact hG1 v hv j
      _ = _ := by rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  -- the equation of the residual
  have hode : ∀ᵐ v, v ∈ Ioo T t →
      HasDerivAt (fun τ ↦ r τ ^ 2) (-(2 / N * ((1 / (p : ℝ)) * ∑ j, G v j)) * r v ^ 2) v := by
    filter_upwards [h.ode_fst, h.ode_relu ho (hT.trans hTt)] with v h1 h2 hv
    have hv0 : 0 < v := hT.trans_lt hv.1
    have h3 := ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (h1 hv0 j).fun_mul (h2 ⟨hv0, hv.2⟩ j o)).const_mul (1 / (p : ℝ))).const_sub (y o)
    have h4 : HasDerivAt r _ v := h3
    refine (h4.fun_pow 2).congr_deriv ?_
    have h5 : ∀ j, 1 / (Fintype.card ι : ℝ) * (∑ i, residual x y (θ v) i * relu ⟪(θ v j).2, x i⟫_ℝ) *
        relu ⟪(θ v j).2, x o⟫_ℝ + (θ v j).1 * ((θ v j).1 / Fintype.card ι *
          (residual x y (θ v) o * ‖x o‖ ^ 2) * paperSlope x (θ v) j o) = r v / N * G v j := by
      intro j
      rcases lt_or_ge 0 ⟪(θ v j).2, x o⟫_ℝ with hu | hu
      · have : ∑ i, residual x y (θ v) i * relu ⟪(θ v j).2, x i⟫_ℝ =
            r v * relu ⟪(θ v j).2, x o⟫_ℝ := by
          rw [Finset.sum_eq_single o]
          · intro i _ hi; rw [relu_of_nonpos ((hlone v hv.1.le j hu).2 i hi), mul_zero]
          · simp
        rw [this, hx]; simp only [G, r, N]; ring
      · have h5 : paperSlope x (θ v) j o = 0 := by simp [paperSlope, hu]
        simp only [G, h5, relu_of_nonpos hu]; ring
    simp only [h5, ← Finset.mul_sum]
    norm_num
    ring
  have hac : ∀ u, T ≤ u → AbsolutelyContinuousOnInterval (fun τ ↦ r τ ^ 2) T u := by
    intro u hu
    have := h.ac_residual o (hT.trans hu)
    have h2 : AbsolutelyContinuousOnInterval (fun τ ↦ r τ ^ 2) 0 u := by
      simpa only [pow_two] using this.fun_mul this
    exact h2.mono (by
      rw [uIcc_of_le hu, uIcc_of_le (hT.trans hu)]; exact Icc_subset_Icc_left hT)
  have hr0 : 1 / 4 ≤ r T ^ 2 ∧ r T ^ 2 ≤ 9 / 4 := by
    have e : r T = 1 - network (θ T) (x o) := by simp [r, residual, hyo]
    obtain ⟨h1, h2⟩ := abs_le.1 hsmall
    rw [e]; constructor <;> nlinarith
  have hdec : ∀ v ∈ Ioo T t, r v ^ 2 ≤ 9 / 4 := by
    intro v hv
    have := ac_le_of_deriv_nonneg hv.1.le (hac v hv.1.le).fun_neg (by
      filter_upwards [hode] with u h1 hu
      refine ⟨_, (h1 ⟨hu.1, hu.2.trans hv.2⟩).fun_neg, ?_⟩
      have : 0 ≤ (1 / (p : ℝ)) * ∑ j, G u j :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hG0 u j)
      have : 0 ≤ 2 / N * ((1 / (p : ℝ)) * ∑ j, G u j) * r u ^ 2 := by positivity
      linarith)
    linarith [hr0.2]
  have key := ac_exp_le (c := -(2 * (M + 5) / N)) hTt (hac t hTt) (by
    filter_upwards [hode] with v h1 hv
    refine ⟨_, h1 hv, ?_⟩
    have h2 : -(3 / 2) ≤ r v := by nlinarith [hdec v hv]
    have h3 : (1 / (p : ℝ)) * ∑ j, G v j ≤ M + 5 := by linarith [hS v hv.1.le]
    have h4 : 2 / N * ((1 / (p : ℝ)) * ∑ j, G v j) ≤ 2 * (M + 5) / N := by
      calc _ ≤ 2 / N * (M + 5) := by gcongr
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (r v))])
  exact (mul_le_mul_of_nonneg_right hr0.1 (Real.exp_pos _).le).trans key

end Lone

/-- `a = ±2` and `w` uniform on the ball: a law with a gap. -/
theorem exists_isInitLaw_gap (d : ℕ) (hd : 0 < d) :
    ∃ ν : Measure (ℝ × Vec d), IsInitLaw ν 4 ∧ ∀ᵐ q ∂ν, 3 ≤ q.1 ^ 2 - ‖q.2‖ ^ 2 := by
  obtain ⟨h, -⟩ := exists_isInitLaw d hd
  have hae := ae_sign_ball d hd
  set μ := signLaw.prod (ballLaw d)
  set f : ℝ × Vec d → ℝ × Vec d := fun q ↦ (2 * q.1, q.2)
  have hf : Measurable f := by fun_prop
  have m1 : MeasurableSet {q : ℝ × Vec d | |q.1| = 2 ∧ ‖q.2‖ ≤ 1 ∧ q.2 ≠ 0} :=
    (measurableSet_eq_fun measurable_fst.norm measurable_const).inter
      ((measurableSet_le measurable_snd.norm measurable_const).inter
        (measurable_snd (measurableSet_singleton 0).compl))
  have hae' : ∀ᵐ q ∂(μ.map f), |q.1| = 2 ∧ ‖q.2‖ ≤ 1 ∧ q.2 ≠ 0 := by
    refine (ae_map_iff hf.aemeasurable m1).2 ?_
    filter_upwards [hae] with q hq
    exact ⟨by simp [f, abs_mul, hq.1], hq.2⟩
  have hprob := h.prob
  have hprob' : IsProbabilityMeasure (μ.map f) := inferInstance
  refine ⟨μ.map f, ⟨hprob', ?_, fun O ↦ ?_, ?_, ?_, by norm_num, ?_⟩, ?_⟩
  · have hg : Measurable fun q : ℝ × Vec d ↦ (-q.1, q.2) := by fun_prop
    conv_rhs => rw [← h.sign_symm]
    rw [Measure.map_map hg hf, Measure.map_map hf hg]
    congr 1; ext q <;> simp [f]
  · have hg : Measurable fun q : ℝ × Vec d ↦ (q.1, O q.2) :=
      measurable_fst.prodMk (O.continuous.measurable.comp measurable_snd)
    conv_rhs => rw [← h.rotation O]
    rw [Measure.map_map hg hf, Measure.map_map hf hg]
    rfl
  · filter_upwards [hae'] with q hq h0
    rw [h0, abs_zero] at hq; norm_num at hq
  · filter_upwards [hae'] with q hq using hq.2.2
  · calc _ ≤ ∫⁻ _q, 2 ∂(μ.map f) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae'] with q hq
          refine (ENNReal.ofReal_le_ofReal (q := 2) ?_).trans (by simp)
          have h3 : q.1 ^ 2 = 4 := by rw [← sq_abs, hq.1]; norm_num
          have h4 : ‖q.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.2.1
          have h5 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_natCast_mul]
            norm_num
            linarith [Real.exp_one_lt_d9]
          refine (Real.exp_le_exp.2 (by linarith : (q.1 ^ 2 + ‖q.2‖ ^ 2) / 4 ^ 2 ≤ 1 / 2)).trans ?_
          exact le_of_sq_le_sq h5 (by norm_num)
      _ = 2 := by simp
  · filter_upwards [hae'] with q hq
    have h3 : q.1 ^ 2 = 4 := by rw [← sq_abs, hq.1]; norm_num
    have h4 : ‖q.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.2.1
    linarith

/-- One label `1`, all the others `-1`: on the event of `good_start` the average curvature is eventually below
any number larger than `2 (𝔼ⱼ aⱼ² + 5) / n`. -/
theorem lone_average {n p d : ℕ} {x : Fin n → Vec d} {y : Fin n → ℝ} {θ : ℝ → Params p d}
    {s : ℝ → Fin p → Fin n → ℝ} (h : IsGradientFlow x y θ s) (hr : NoReactivation x θ)
    (ho : OrthogonalInputs x) (hx : ∀ i, ‖x i‖ = 1) (o : Fin n) (hyo : y o = 1)
    (hy : ∀ i, i ≠ o → y i = -1) (hgap : ∀ j, 3 ≤ (θ 0 j).1 ^ 2 - ‖(θ 0 j).2‖ ^ 2) {T : ℝ} (hT : 0 ≤ T)
    (hsmall : ∀ t ∈ Icc 0 T, ∀ i, |network (θ t) (x i)| < 1 / 2)
    (hext : ∀ j i, (θ 0 j).1 * y i < 0 → ⟪(θ T j).2, x i⟫_ℝ ≤ 0) {m : ℝ}
    (hm : 2 * ((1 / p) * ∑ j, (θ 0 j).1 ^ 2 + 5) / n < m) :
    ∀ᶠ t in atTop, averageCurvature x y θ s t < m := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast o.pos
  have hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1| := fun j ↦ by
    apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
    rw [sq_abs]; linarith [hgap j]
  have hlone : ∀ v, T ≤ v → ∀ j, 0 < ⟪(θ v j).2, x o⟫_ℝ →
      0 ≤ (θ v j).1 ∧ ∀ i, i ≠ o → ⟪(θ v j).2, x i⟫_ℝ ≤ 0 := by
    intro v hv j hu
    have h1 : 0 < (θ 0 j).1 := by
      rcases lt_trichotomy (θ 0 j).1 0 with h0 | h0 | h0
      · exact absurd (hr j o T v hT hv (hext j o (by rw [hyo]; linarith))) (not_le.2 hu)
      · have := hgap j; rw [h0] at this; nlinarith [sq_nonneg ‖(θ 0 j).2‖]
      · exact h0
    refine ⟨?_, fun i hi ↦ hr j i T v hT hv (hext j i (by rw [hy i hi]; linarith))⟩
    have := h.sign_eq j (hb j) (hT.trans hv)
    rw [sign_pos h1, sign_eq_one_iff] at this
    exact this.le
  have hloss : ∀ t, residual x y (θ t) o ^ 2 / (2 * n) ≤ loss x y (θ t) := by
    intro t
    rw [loss, Fintype.card_fin, div_eq_inv_mul, one_div]
    gcongr
    exact Finset.single_le_sum (f := fun i ↦ residual x y (θ t) i ^ 2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_univ o)
  have hL0 : loss x y (θ 0) ≠ 0 := by
    have h1 := abs_lt.1 (hsmall 0 ⟨le_rfl, hT⟩ o)
    have h2 : 0 < residual x y (θ 0) o := by rw [residual, hyo]; linarith
    exact ((by positivity : 0 < residual x y (θ 0) o ^ 2 / (2 * n)).trans_le (hloss 0)).ne'
  set B := 2 * ((1 / (p : ℝ)) * ∑ j, (θ 0 j).1 ^ 2 + 5) / n
  have hB : 0 ≤ B := by positivity
  set A := Real.log (loss x y (θ 0)) - Real.log (1 / (8 * n))
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0,
    eventually_gt_atTop (A / (m - B))] with t h1 h2 h3
  have h4 := lone_residual h ho hx o hyo hb hT h1 hlone (hsmall T ⟨hT, le_rfl⟩ o).le
  rw [Fintype.card_fin] at h4
  have h5 : 1 / (8 * n) * Real.exp (-B * (t - T)) ≤ loss x y (θ t) := by
    refine le_trans ?_ (hloss t)
    calc _ = 1 / 4 * Real.exp (-B * (t - T)) / (2 * n) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h6
  rw [averageCurvature, (h.log_loss hL0 h2.le).2, one_div, inv_mul_lt_iff₀ h2]
  rw [div_lt_iff₀ (by linarith)] at h3
  have h7 : 0 ≤ B * T := by positivity
  simp only [A] at h3
  linarith

theorem exists_outside {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : μ A ≤ ENNReal.ofReal (1 / 4)) (hB : μ B ≤ ENNReal.ofReal (1 / 2)) : ∃ ω, ω ∉ A ∧ ω ∉ B := by
  by_contra hno
  push Not at hno
  have hu : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) := by
    rw [← measure_univ (μ := μ)]
    refine (measure_mono fun ω _ ↦ ?_).trans ((measure_union_le A B).trans (add_le_add hA hB))
    by_cases h : ω ∈ A
    · exact Or.inl h
    · exact Or.inr (hno ω h)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hu
  norm_num at hu

/-- **Conjecture 1 is false** when the constants may only depend on the bounds of the data and the law of the
initialization: one label can be alone with its sign. -/
theorem not_conjecture1 : ¬ Conjecture1 := by
  intro H
  obtain ⟨C, hC, c, hc, H⟩ := H 1 1 1 1 3 4 (1 / 2) one_pos one_pos le_rfl le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  set η : ℝ := min (1 * 1 ^ 2 * √3 / (6 * 1 * 1)) (1 / 4)
  have hη : 0 < η := by positivity
  obtain ⟨κ, hκ, hgood⟩ := good_start 1 η (1 + 12 * 1 * 1 ^ 2 / (1 * 1 ^ 2 * √3)) 3 4 hη (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt ((200 / c) ^ 2)
  have hn0 : (0 : ℝ) < n := (sq_nonneg _).trans_lt hn
  have hnpos : 0 < n := by exact_mod_cast hn0
  obtain ⟨p, hp⟩ := exists_nat_ge (max 1 (C * Real.log (n / (1 / 2))))
  have hp1 : (1 : ℝ) ≤ p := (le_max_left _ _).trans hp
  have hppos : 0 < p := by exact_mod_cast (zero_lt_one.trans_le hp1)
  obtain ⟨d, hd⟩ := exists_nat_ge (max (n : ℝ)
    (max (κ * extinctionDim n p (1 / 4)) (C * extinctionDim n p (1 / 2))))
  have hnd : n ≤ d := by exact_mod_cast (le_max_left _ _).trans hd
  obtain ⟨ν, hν, hgap⟩ := exists_isInitLaw_gap d (hnpos.trans_le hnd)
  have := hν.prob
  set o : Fin n := ⟨0, hnpos⟩
  set x : Fin n → Vec d := fun i ↦ EuclideanSpace.single (Fin.castLE hnd i) 1
  set y : Fin n → ℝ := fun i ↦ if i = o then 1 else -1
  have hx : ∀ i, ‖x i‖ = 1 := fun i ↦ by simp [x]
  have hyabs : ∀ i, |y i| = 1 := fun i ↦ by simp only [y]; split_ifs <;> simp
  have hD : DataBounds x y 1 1 1 1 := ⟨one_pos, one_pos, fun i ↦ (hx i).ge, fun i ↦ (hx i).le,
    fun i ↦ (hyabs i).ge, fun i ↦ (hyabs i).le⟩
  have ho : OrthogonalInputs x := fun i k hik ↦ by
    have : Fin.castLE hnd i ≠ Fin.castLE hnd k := fun e ↦ hik (Fin.castLE_injective hnd e)
    simp [x, EuclideanSpace.inner_single_left, this]
  have hdm := (le_max_right _ _).trans hd
  have b1 := hgood n p d ν x (1 / 4) hnpos hppos (by norm_num) (by norm_num) hν hgap hD.norm_le
    ((le_max_left _ _).trans hdm)
  have b2 := H n p d ν x y hnpos hppos hν hgap hD ho ((le_max_right _ _).trans hp)
    ((le_max_right _ _).trans hdm)
  -- some initialization is outside both exceptional events
  obtain ⟨θ₀, h1, h2⟩ := exists_outside b1 b2
  rw [mem_ofPred_eq, not_not] at h1 h2
  obtain ⟨g1, g2, g3, g4⟩ := h1
  obtain ⟨θ, s, hf, hr, rfl⟩ := existsFlowNoReactivation n p d x y θ₀ hppos ho
  obtain ⟨e1, e2⟩ := small_and_extinct_of_good hf hr hnpos hppos (by norm_num) hD ho g1
    (g3.trans (min_le_left _ _)) (g4.trans (min_le_right _ _))
  have hM0 : 0 ≤ maxActivation x (θ 0) :=
    (relu_nonneg _).trans (le_maxActivation x (θ 0) ⟨0, hppos⟩ o)
  have hlow := (h2 θ s hf hr rfl).2
  have hmean : (1 / (p : ℝ)) * ∑ j, (θ 0 j).1 ^ 2 ≤ 80 := by
    have a1 : (1 / (p : ℝ)) * ∑ j, (θ 0 j).1 ^ 2 ≤
        (1 / (p : ℝ)) * ∑ j, ((θ 0 j).1 ^ 2 + ‖(θ 0 j).2‖ ^ 2) := by
      gcongr with j; linarith [sq_nonneg ‖(θ 0 j).2‖]
    have a2 : Real.log (1 / (1 / 4)) ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 4) by norm_num)
      norm_num at this ⊢; linarith
    have a3 : Real.log (1 / (1 / 4)) / p ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hup := lone_average hf hr ho hx o (by simp [y]) (fun i hi ↦ by simp [y, hi]) g1
    (by positivity) e1 (fun j i ↦ (e2 j i).2) (m := c / √n) (by
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
      have a1 : 200 / c < √n := Real.lt_sqrt_of_sq_lt hn
      rw [div_lt_iff₀ hc] at a1
      have a2 : c / √(n : ℝ) = √n * c / n := by
        rw [div_eq_div_iff hs.ne' hn0.ne']
        nlinarith [Real.sq_sqrt hn0.le]
      rw [a2]
      exact div_lt_div_of_pos_right (by linarith) hn0)
  obtain ⟨t, t1, t2⟩ := (hlow.and hup).exists
  exact absurd t1 (not_le.2 t2)

end ShallowRelu
