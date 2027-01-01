import ShallowRelu.Statements

/-! # Calculus along the flow: Lemmas 1 and 2 -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

/-! ### Absolutely continuous functions -/

theorem ac_le_of_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ t, t ∈ Ioo a b → ∃ f', HasDerivAt f f' t ∧ 0 ≤ f') : f a ≤ f b := by
  rw [← sub_nonneg, ← hf.integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hab
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, (Ioo_ae_eq_Icc (μ := volume) (a := a) (b := b)).mem_iff] with t ht h2 h3
  obtain ⟨f', h4, h5⟩ := ht (h2.2 h3)
  simpa [h4.deriv] using h5

/-- Integrating factor: `f' ≥ c f` gives `f(b) ≥ f(a) e^{c(b-a)}`. -/
theorem ac_exp_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ t, t ∈ Ioo a b → ∃ f', HasDerivAt f f' t ∧ c * f t ≤ f') :
    f a * Real.exp (c * (b - a)) ≤ f b := by
  have he : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-c * t)) a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact (by fun_prop : ContDiff ℝ 1 fun t ↦ Real.exp (-c * t)).contDiffOn
  have key := ac_le_of_deriv_nonneg hab (hf.fun_mul he) (by
    filter_upwards [h] with t ht hm
    obtain ⟨f', h1, h2⟩ := ht hm
    have h3 : HasDerivAt (fun t ↦ Real.exp (-c * t)) (Real.exp (-c * t) * (-c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c)).exp
    refine ⟨_, h1.mul h3, ?_⟩
    nlinarith [Real.exp_pos (-c * t)])
  have h4 : Real.exp (c * (b - a)) = Real.exp (-c * a) * Real.exp (c * b) := by
    rw [← Real.exp_add]; ring_nf
  have h5 : Real.exp (-c * b) * Real.exp (c * b) = 1 := by
    rw [← Real.exp_add]; simp
  calc _ = f a * Real.exp (-c * a) * Real.exp (c * b) := by rw [h4]; ring
    _ ≤ f b * Real.exp (-c * b) * Real.exp (c * b) := by gcongr
    _ = f b := by rw [mul_assoc, h5, mul_one]

theorem ac_sum {κ : Type*} (S : Finset κ) {f : κ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ S, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ S, f i t) a b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

theorem ac_const (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

theorem relu_lipschitz : LipschitzWith 1 relu := by
  unfold relu; exact LipschitzWith.id.const_max 0

theorem relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_left _ _
theorem relu_of_pos {z : ℝ} (h : 0 ≤ z) : relu z = z := max_eq_right h
theorem relu_of_nonpos {z : ℝ} (h : z ≤ 0) : relu z = 0 := max_eq_left h
theorem le_relu (z : ℝ) : z ≤ relu z := le_max_right _ _
theorem relu_le_abs (z : ℝ) : relu z ≤ |z| := max_le (abs_nonneg _) (le_abs_self _)
theorem relu_continuous : Continuous relu := relu_lipschitz.continuous

/-- At almost every time where `u` vanishes, so does its derivative; hence the chain rule for
`relu ∘ u` holds with any admissible slope. -/
theorem ae_hasDerivAt_relu {u : ℝ → ℝ} {T : ℝ} (hu : AbsolutelyContinuousOnInterval u 0 T) :
    ∀ᵐ t, t ∈ Ioo 0 T → ∀ u' σ, HasDerivAt u u' t → (0 < u t → σ = 1) → (u t < 0 → σ = 0) →
      HasDerivAt (fun τ ↦ relu (u τ)) (σ * u') t ∧ (u t = 0 → u' = 0) := by
  have h1 := (relu_lipschitz.comp_absolutelyContinuousOnInterval hu).ae_differentiableAt
  have h2 := (relu_lipschitz.comp_absolutelyContinuousOnInterval hu.neg).ae_differentiableAt
  filter_upwards [h1, h2] with t h1 h2 ht u' σ hd hp hn
  have hm : t ∈ uIcc 0 T := by
    rw [uIcc_of_le (ht.1.trans ht.2).le]; exact Ioo_subset_Icc_self ht
  rcases lt_trichotomy (u t) 0 with h | h | h
  · refine ⟨?_, fun h' ↦ absurd h' h.ne⟩
    rw [hn h, zero_mul]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually_lt continuousAt_const h] with τ hτ
    exact relu_of_nonpos hτ.le
  · have e1 : HasDerivAt (relu ∘ u) 0 t := by
      have := (h1 hm).hasDerivAt
      rwa [IsLocalMin.deriv_eq_zero] at this
      exact Eventually.of_forall fun τ ↦ by simp [h, relu_of_nonpos le_rfl, relu_nonneg]
    have e2 : HasDerivAt (relu ∘ (-u)) 0 t := by
      have := (h2 hm).hasDerivAt
      rwa [IsLocalMin.deriv_eq_zero] at this
      exact Eventually.of_forall fun τ ↦ by simp [h, relu_of_nonpos le_rfl, relu_nonneg]
    have e3 : u' = 0 := by
      have e4 : u = relu ∘ u - relu ∘ (-u) := by
        ext τ
        rcases le_total (u τ) 0 with g | g
        · simp [relu_of_nonpos g, relu_of_pos (neg_nonneg.2 g)]
        · simp [relu_of_pos g, relu_of_nonpos (neg_nonpos.2 g)]
      have e5 := e1.sub e2
      rw [← e4] at e5
      simpa using hd.unique e5
    exact ⟨by rw [e3, mul_zero]; exact e1, fun _ ↦ e3⟩
  · refine ⟨?_, fun h' ↦ absurd h' h.ne'⟩
    rw [hp h, one_mul]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hd.continuousAt h] with τ hτ
    exact relu_of_pos hτ.le

/-! ### The flow -/

variable {ι : Type*} [Fintype ι] {p d : ℕ} {x : ι → Vec d} {y : ι → ℝ} {θ : ℝ → Params p d}
  {s : ℝ → Fin p → ι → ℝ}

theorem slope_mul {θ : Params p d} {s : Fin p → ι → ℝ} (h : IsReluSlope x θ s) (j : Fin p) (i : ι) :
    s j i * ⟪(θ j).2, x i⟫_ℝ = relu ⟪(θ j).2, x i⟫_ℝ := by
  obtain ⟨-, -, h1, h2⟩ := h j i
  rcases lt_trichotomy ⟪(θ j).2, x i⟫_ℝ 0 with g | g | g
  · rw [h2 g, relu_of_nonpos g.le, zero_mul]
  · rw [g, relu_of_nonpos le_rfl, mul_zero]
  · rw [h1 g, relu_of_pos g.le, one_mul]

theorem paperSlope_isReluSlope (θ : Params p d) : IsReluSlope x θ (paperSlope x θ) := by
  intro j i
  by_cases h : 0 < ⟪(θ j).2, x i⟫_ℝ
  · simp [paperSlope, h, h.le]
  · simp [paperSlope, h]

/-- `(1/p) ∑ⱼ (aⱼ'² + ‖wⱼ'‖²)`, the numerator of the curvature. -/
noncomputable def energy (x : ι → Vec d) (y : ι → ℝ) (θ : Params p d) (s : Fin p → ι → ℝ) : ℝ :=
  (1 / p) * ∑ j, ((velocity x y θ s j).1 ^ 2 + ‖(velocity x y θ s j).2‖ ^ 2)

theorem energy_nonneg (θ : Params p d) (s : Fin p → ι → ℝ) : 0 ≤ energy x y θ s := by
  unfold energy; positivity

theorem loss_nonneg (θ : Params p d) : 0 ≤ loss x y θ := by
  unfold loss; positivity

theorem inner_vel (θ : Params p d) (s : Fin p → ι → ℝ) (j : Fin p) (v : Vec d) :
    ⟪(velocity x y θ s j).2, v⟫_ℝ =
      (θ j).1 / Fintype.card ι * ∑ i, residual x y θ i * s j i * ⟪x i, v⟫_ℝ := by
  simp [velocity, inner_smul_left, sum_inner]

namespace IsGradientFlow

variable (h : IsGradientFlow x y θ s)
include h

theorem ac_fst (j : Fin p) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ (θ t j).1) 0 T :=
  LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval (h.ac j T hT)

theorem ac_inner (j : Fin p) (v : Vec d) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪(θ t j).2, v⟫_ℝ) 0 T := by
  have := ((innerSL ℝ v).lipschitzWith.comp LipschitzWith.prod_snd).comp_absolutelyContinuousOnInterval
    (h.ac j T hT)
  refine this.congr fun t _ ↦ ?_
  simp [real_inner_comm]

theorem ac_relu (j : Fin p) (v : Vec d) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ relu ⟪(θ t j).2, v⟫_ℝ) 0 T :=
  relu_lipschitz.comp_absolutelyContinuousOnInterval (h.ac_inner j v hT)

theorem ac_residual (i : ι) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ residual x y (θ t) i) 0 T := by
  unfold residual network
  exact (ac_const _ _ _).sub ((ac_sum _ fun j _ ↦ (h.ac_fst j hT).fun_mul (h.ac_relu j _ hT)).const_mul _)

theorem ac_loss {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ loss x y (θ t)) 0 T := by
  unfold loss
  simp_rw [pow_two]
  exact (ac_sum _ fun i _ ↦ (h.ac_residual i hT).fun_mul (h.ac_residual i hT)).const_mul _

theorem ode_fst : ∀ᵐ t, 0 < t → ∀ j, HasDerivAt (fun τ ↦ (θ τ j).1)
    ((1 / Fintype.card ι) * ∑ i, residual x y (θ t) i * relu ⟪(θ t j).2, x i⟫_ℝ) t := by
  filter_upwards [h.ode] with t ht h0 j
  exact (ht h0 j).fst

theorem ode_inner : ∀ᵐ t, 0 < t → ∀ j v, HasDerivAt (fun τ ↦ ⟪(θ τ j).2, v⟫_ℝ)
    ((θ t j).1 / Fintype.card ι * ∑ i, residual x y (θ t) i * s t j i * ⟪x i, v⟫_ℝ) t := by
  filter_upwards [h.ode] with t ht h0 j v
  have h3 : HasDerivAt (fun τ ↦ (θ τ j).2) (velocity x y (θ t) (s t) j).2 t := (ht h0 j).snd
  have := h3.inner ℝ (hasDerivAt_const t v)
  simpa [inner_vel] using this

theorem ode_loss : ∀ᵐ t, 0 < t →
    HasDerivAt (fun τ ↦ loss x y (θ τ)) (-energy x y (θ t) (s t)) t := by
  have hr : ∀ᵐ t, ∀ N : ℕ, ∀ j i, t ∈ Ioo (0 : ℝ) N → ∀ u' σ,
      HasDerivAt (fun τ ↦ ⟪(θ τ j).2, x i⟫_ℝ) u' t → (0 < ⟪(θ t j).2, x i⟫_ℝ → σ = 1) →
      (⟪(θ t j).2, x i⟫_ℝ < 0 → σ = 0) →
      HasDerivAt (fun τ ↦ relu ⟪(θ τ j).2, x i⟫_ℝ) (σ * u') t ∧
        (⟪(θ t j).2, x i⟫_ℝ = 0 → u' = 0) := by
    simp_rw [ae_all_iff]
    exact fun N j i ↦ ae_hasDerivAt_relu (h.ac_inner j (x i) N.cast_nonneg)
  filter_upwards [hr, h.ode, h.ode_fst, h.ode_inner] with t hr h0 h1 h2 ht
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hs := h.slope t ht.le
  have hres : ∀ i, HasDerivAt (fun τ ↦ residual x y (θ τ) i)
      (-((1 / p) * ∑ j, ((velocity x y (θ t) (s t) j).1 * relu ⟪(θ t j).2, x i⟫_ℝ +
        (θ t j).1 * (s t j i * ⟪(velocity x y (θ t) (s t) j).2, x i⟫_ℝ)))) t := by
    intro i
    unfold residual network
    refine ((HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul (1 / (p : ℝ))).const_sub (y i)
    refine (h1 ht j).mul ?_
    have := (hr N j i ⟨ht, hN⟩ _ (s t j i) (h2 ht j (x i)) (hs j i).2.2.1 (hs j i).2.2.2).1
    simpa only [inner_vel] using this
  have hL := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hres i).pow 2).const_mul
    (1 / (2 * (Fintype.card ι : ℝ)))
  refine hL.congr_deriv ?_
  set V := velocity x y (θ t) (s t) with hV
  set r := residual x y (θ t) with hr'
  have e1 : ∀ j, (V j).1 ^ 2 = (V j).1 * ((1 / Fintype.card ι) * ∑ i, r i * relu ⟪(θ t j).2, x i⟫_ℝ) :=
    fun j ↦ by rw [pow_two]; rfl
  have e2 : ∀ j, ‖(V j).2‖ ^ 2 =
      (θ t j).1 / Fintype.card ι * ∑ i, r i * s t j i * ⟪(V j).2, x i⟫_ℝ := by
    intro j
    rw [← real_inner_self_eq_norm_sq, hV, inner_vel]
    simp_rw [real_inner_comm]
    rfl
  have e3 : ∀ j, (V j).1 ^ 2 + ‖(V j).2‖ ^ 2 = 1 / Fintype.card ι * ∑ i, r i *
      ((V j).1 * relu ⟪(θ t j).2, x i⟫_ℝ + (θ t j).1 * (s t j i * ⟪(V j).2, x i⟫_ℝ)) := by
    intro j
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  unfold energy
  rw [← hV, Finset.sum_congr rfl fun j _ ↦ e3 j, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have e4 : ∀ B : ι → ℝ, ∑ i, ((2 : ℕ) : ℝ) * r i ^ (2 - 1) * -(1 / (p : ℝ) * B i) =
      -(2 / p) * ∑ i, r i * B i := by
    intro B
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by norm_num; ring
  rw [e4]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hn | hn
  · simp [hn]
  · field_simp

/-- The loss does not increase. -/
theorem loss_antitone {t₀ t : ℝ} (h0 : 0 ≤ t₀) (ht : t₀ ≤ t) :
    loss x y (θ t) ≤ loss x y (θ t₀) := by
  have hac := ((h.ac_loss (h0.trans ht)).mono (c := t₀) (d := t) (by
    rw [uIcc_of_le ht, uIcc_of_le (h0.trans ht)]; exact Icc_subset_Icc_left h0)).neg
  have := ac_le_of_deriv_nonneg ht hac (by
    filter_upwards [h.ode_loss] with τ hτ hm
    exact ⟨_, (hτ (h0.trans_lt hm.1)).neg, by simpa using energy_nonneg _ _⟩)
  simpa using this

theorem continuousOn : ContinuousOn θ (Ici 0) := by
  refine continuousOn_pi.2 fun j t ht ↦ ?_
  have := (h.ac j (t + 1) (by simp at ht; linarith)).continuousOn
  rw [uIcc_of_le (by simp at ht; linarith)] at this
  refine (this t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

end IsGradientFlow

end ShallowRelu
