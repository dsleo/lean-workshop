import ShallowRelu.Flow

/-! # Bounds on the curvature: Lemmas 1, 2 and 7 -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

variable {ι : Type*} [Fintype ι] {p d : ℕ} {x : ι → Vec d} {y : ι → ℝ}

theorem sum_residual_sq (θ : Params p d) :
    ∑ i, residual x y θ i ^ 2 = 2 * Fintype.card ι * loss x y θ := by
  unfold loss
  rcases eq_or_ne (Fintype.card ι) 0 with hn | hn
  · have := Fintype.card_eq_zero_iff.1 hn
    simp
  · field_simp

theorem residual_sq_le (θ : Params p d) (i : ι) :
    residual x y θ i ^ 2 ≤ 2 * Fintype.card ι * loss x y θ := by
  rw [← sum_residual_sq]
  exact Finset.single_le_sum (f := fun i ↦ residual x y θ i ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

/-! ### The Gram matrix -/

section Gram
variable [DecidableEq ι]

theorem interaction_nonneg (x : ι → Vec d) : 0 ≤ interaction x := norm_nonneg _

/-- `‖∑ vᵢ xᵢ‖² - ∑ vᵢ² ‖xᵢ‖²` is the quadratic form of `XᵀX - D_X`. -/
theorem norm_sq_sub_eq (x : ι → Vec d) (v : EuclideanSpace ℝ ι) :
    ‖∑ i, v i • x i‖ ^ 2 - ∑ i, v i ^ 2 * ‖x i‖ ^ 2 = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.gram ℝ x - Matrix.diagonal fun i ↦ ‖x i‖ ^ 2) v⟫_ℝ := by
  set A := Matrix.gram ℝ x - Matrix.diagonal fun i ↦ ‖x i‖ ^ 2 with hA
  have e : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ = ∑ i, v i * ∑ k, A i k * v k := by
    simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [e, ← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hA, Matrix.sub_apply, Matrix.gram_apply, sub_mul, Finset.sum_sub_distrib,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    inner_smul_left, inner_sum, inner_smul_right, RCLike.conj_to_real, mul_sub]
  congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · ring

/-- `‖∑ cᵢ xᵢ‖²` differs from `∑ cᵢ² ‖xᵢ‖²` by at most `‖XᵀX - D_X‖ ∑ cᵢ²`. -/
theorem abs_norm_sq_sub_le (x : ι → Vec d) (c : ι → ℝ) :
    |‖∑ i, c i • x i‖ ^ 2 - ∑ i, c i ^ 2 * ‖x i‖ ^ 2| ≤ interaction x * ∑ i, c i ^ 2 := by
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  have hv : ‖v‖ ^ 2 = ∑ i, c i ^ 2 := by simp [EuclideanSpace.norm_sq_eq, v]
  rw [show ‖∑ i, c i • x i‖ ^ 2 - ∑ i, c i ^ 2 * ‖x i‖ ^ 2 = _ from norm_sq_sub_eq x v, ← hv]
  calc _ ≤ ‖v‖ * ‖_‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (interaction x * ‖v‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ v
    _ = _ := by ring

/-- One off-diagonal row of the Gram matrix. -/
theorem abs_inner_sub_le (x : ι → Vec d) (c : ι → ℝ) (i : ι) :
    |⟪∑ k, c k • x k, x i⟫_ℝ - c i * ‖x i‖ ^ 2| ≤ interaction x * √(∑ i, c i ^ 2) := by
  set A := Matrix.gram ℝ x - Matrix.diagonal fun i ↦ ‖x i‖ ^ 2 with hA
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  have hv : ‖v‖ = √(∑ i, c i ^ 2) := by simp [EuclideanSpace.norm_eq, v]
  have h1 : ⟪∑ k, c k • x k, x i⟫_ℝ - c i * ‖x i‖ ^ 2 = (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) i := by
    have e : (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) i = ∑ k, A i k * c k := by
      simp [v, Matrix.mulVec, dotProduct]
    rw [e]
    simp only [hA, Matrix.sub_apply, Matrix.gram_apply, sub_mul, Finset.sum_sub_distrib,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      inner_smul_left, sum_inner, RCLike.conj_to_real]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]; ring
    · ring
  rw [h1, ← hv, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ i).trans ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v)

theorem interaction_eq_zero (hx : OrthogonalInputs x) : interaction x = 0 := by
  have : Matrix.gram ℝ x - Matrix.diagonal (fun i ↦ ‖x i‖ ^ 2) = 0 := by
    ext i k
    rcases eq_or_ne i k with rfl | h
    · simp [Matrix.gram_apply]
    · simp [Matrix.gram_apply, h, hx h]
  simp [interaction, this]

end Gram

/-! ### Lemma 7 -/

section Energy
variable [DecidableEq ι] {θ : Params p d} {s : Fin p → ι → ℝ}

theorem energy_eq (hs : IsReluSlope x θ s) : energy x y θ s = (1 / p) * ∑ j,
    ((1 / Fintype.card ι : ℝ) ^ 2 * ⟪(θ j).2, ∑ i, (residual x y θ i * s j i) • x i⟫_ℝ ^ 2 +
      (1 / Fintype.card ι : ℝ) ^ 2 * ((θ j).1 ^ 2 * ‖∑ i, (residual x y θ i * s j i) • x i‖ ^ 2)) := by
  unfold energy
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (velocity x y θ s j).1 =
      1 / Fintype.card ι * ⟪(θ j).2, ∑ i, (residual x y θ i * s j i) • x i⟫_ℝ := by
    simp only [velocity, inner_sum, inner_smul_right]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← slope_mul hs]; ring
  rw [h1]
  simp only [velocity, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem two_div_mul_loss : 2 / (Fintype.card ι : ℝ) * loss x y θ =
    (1 / Fintype.card ι : ℝ) ^ 2 * ∑ i, residual x y θ i ^ 2 := by
  rw [sum_residual_sq]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hn | hn
  · simp [hn]
  · field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem swap_sums [Fintype ι] (r : ι → ℝ) (b : Fin p → ℝ) :
    (1 / (p : ℝ)) * ∑ j, b j * ∑ i, (r i * s j i) ^ 2 =
      ∑ i, r i ^ 2 * ((1 / p) * ∑ j, b j * s j i ^ 2) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem energy_le (hs : IsReluSlope x θ s) {Cx S : ℝ} (hx : ∀ i, ‖x i‖ ≤ Cx)
    (hS : ∀ i, (1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) * s j i ^ 2 ≤ S) :
    energy x y θ s ≤ 2 / Fintype.card ι * (Cx ^ 2 + interaction x) * S * loss x y θ := by
  have hN := interaction_nonneg x
  have h1 : ∀ j, ‖∑ i, (residual x y θ i * s j i) • x i‖ ^ 2 ≤
      (Cx ^ 2 + interaction x) * ∑ i, (residual x y θ i * s j i) ^ 2 := by
    intro j
    have h2 := (abs_le.1 (abs_norm_sq_sub_le x fun i ↦ residual x y θ i * s j i)).2
    have h3 : ∑ i, (residual x y θ i * s j i) ^ 2 * ‖x i‖ ^ 2 ≤
        ∑ i, (residual x y θ i * s j i) ^ 2 * Cx ^ 2 := by
      gcongr with i; exact hx i
    rw [← Finset.sum_mul] at h3
    linarith
  rw [energy_eq hs]
  calc _ ≤ (1 / p) * ∑ j, (1 / Fintype.card ι : ℝ) ^ 2 * (Cx ^ 2 + interaction x) *
        (((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) * ∑ i, (residual x y θ i * s j i) ^ 2) := by
        gcongr with j
        have h4 := abs_le.1 (abs_real_inner_le_norm (θ j).2 (∑ i, (residual x y θ i * s j i) • x i))
        have h5 := sq_le_sq' h4.1 h4.2
        rw [mul_pow] at h5
        have h6 := mul_le_mul_of_nonneg_left (h1 j) (add_nonneg (sq_nonneg (θ j).1) (sq_nonneg ‖(θ j).2‖))
        rw [← mul_add, mul_assoc]
        gcongr
        linarith
    _ = (1 / Fintype.card ι : ℝ) ^ 2 * (Cx ^ 2 + interaction x) *
        ∑ i, residual x y θ i ^ 2 * ((1 / p) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) * s j i ^ 2) := by
        rw [← swap_sums, ← Finset.mul_sum]; ring
    _ ≤ (1 / Fintype.card ι : ℝ) ^ 2 * (Cx ^ 2 + interaction x) *
        ∑ i, residual x y θ i ^ 2 * S := by gcongr with i; exact hS i
    _ = _ := by
        rw [← Finset.sum_mul]
        linear_combination -(Cx ^ 2 + interaction x) * S * two_div_mul_loss (x := x) (y := y) (θ := θ)

theorem le_energy (hs : IsReluSlope x θ s) {cx m : ℝ} (h0 : 0 ≤ cx) (hx : ∀ i, cx ≤ ‖x i‖)
    (hm : 0 ≤ m) (hS : ∀ i, m ≤ (1 / p) * ∑ j, (θ j).1 ^ 2 * s j i ^ 2) :
    2 / Fintype.card ι * (cx ^ 2 - interaction x) * m * loss x y θ ≤ energy x y θ s := by
  rcases le_total (cx ^ 2 - interaction x) 0 with hneg | hpos
  · refine le_trans ?_ (energy_nonneg θ s)
    have := loss_nonneg (x := x) (y := y) θ
    have h2 : 0 ≤ 2 / (Fintype.card ι : ℝ) * m * loss x y θ := by positivity
    nlinarith
  have h1 : ∀ j, (cx ^ 2 - interaction x) * ∑ i, (residual x y θ i * s j i) ^ 2 ≤
      ‖∑ i, (residual x y θ i * s j i) • x i‖ ^ 2 := by
    intro j
    have h2 := (abs_le.1 (abs_norm_sq_sub_le x fun i ↦ residual x y θ i * s j i)).1
    have h3 : ∑ i, (residual x y θ i * s j i) ^ 2 * cx ^ 2 ≤
        ∑ i, (residual x y θ i * s j i) ^ 2 * ‖x i‖ ^ 2 := by
      gcongr with i; exact hx i
    rw [← Finset.sum_mul] at h3
    linarith
  rw [energy_eq hs]
  calc _ = (1 / Fintype.card ι : ℝ) ^ 2 * (cx ^ 2 - interaction x) *
        ∑ i, residual x y θ i ^ 2 * m := by
        rw [← Finset.sum_mul]
        linear_combination (cx ^ 2 - interaction x) * m * two_div_mul_loss (x := x) (y := y) (θ := θ)
    _ ≤ (1 / Fintype.card ι : ℝ) ^ 2 * (cx ^ 2 - interaction x) *
        ∑ i, residual x y θ i ^ 2 * ((1 / p) * ∑ j, (θ j).1 ^ 2 * s j i ^ 2) := by
        gcongr with i; exact hS i
    _ = (1 / p) * ∑ j, (1 / Fintype.card ι : ℝ) ^ 2 * (cx ^ 2 - interaction x) *
        ((θ j).1 ^ 2 * ∑ i, (residual x y θ i * s j i) ^ 2) := by
        rw [← swap_sums, ← Finset.mul_sum]; ring
    _ ≤ _ := by
        gcongr with j
        have h6 := mul_le_mul_of_nonneg_left (h1 j) (sq_nonneg (θ j).1)
        have h7 : 0 ≤ (1 / Fintype.card ι : ℝ) ^ 2 *
          ⟪(θ j).2, ∑ i, (residual x y θ i * s j i) • x i⟫_ℝ ^ 2 := by positivity
        have h8 : 0 ≤ (1 / Fintype.card ι : ℝ) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h6 h8]

omit [DecidableEq ι] in
theorem curvature_eq : curvature x y θ s = energy x y θ s / loss x y θ := rfl

end Energy

theorem lemma7 : Lemma7 := by
  intro n p d x y θ s cx Cx h0 hx hs hL
  have hL' : 0 < loss x y θ := (loss_nonneg θ).lt_of_ne' hL
  rw [curvature_eq]
  constructor
  · rw [div_le_iff₀ hL']
    simpa using energy_le (y := y) hs (fun i ↦ (hx i).2)
      (fun i ↦ le_ciSup (f := fun i ↦ (1 / (p : ℝ)) * ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) * s j i ^ 2)
        (Set.finite_range _).bddAbove i)
  · rw [le_div_iff₀ hL']
    have h1 : ∀ i, 0 ≤ (1 / (p : ℝ)) * ∑ j, (θ j).1 ^ 2 * s j i ^ 2 := fun i ↦ by positivity
    simpa using le_energy (y := y) hs h0 (fun i ↦ (hx i).1) (Real.iInf_nonneg h1)
      (fun i ↦ ciInf_le (f := fun i ↦ (1 / (p : ℝ)) * ∑ j, (θ j).1 ^ 2 * s j i ^ 2)
        (Set.finite_range _).bddBelow i)

/-! ### Lemma 1 -/

/-- If `|f'| ≤ C |f|` almost everywhere, then `f` keeps its sign. -/
theorem sign_const {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval f 0 T)
    (hC : ∀ᵐ t, 0 < t → ∃ a', HasDerivAt f a' t ∧ |a'| ≤ C * |f t|) {t : ℝ} (ht : 0 ≤ t) :
    SignType.sign (f t) = SignType.sign (f 0) := by
  have hac : ∀ t, 0 ≤ t → AbsolutelyContinuousOnInterval (fun t ↦ f t ^ 2) 0 t := fun t ht ↦
    ((hf t ht).fun_mul (hf t ht)).congr fun u _ ↦ by simp [pow_two]
  have hb : ∀ a' z : ℝ, |a'| ≤ C * |z| → |z * a'| ≤ C * z ^ 2 := by
    intro a' z hz
    rw [abs_mul, ← sq_abs z]
    nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg z)]
  have k1 : ∀ t, 0 ≤ t → f 0 ^ 2 * Real.exp (-(2 * C) * (t - 0)) ≤ f t ^ 2 := by
    intro t ht
    refine ac_exp_le (f := fun t ↦ f t ^ 2) ht (hac t ht) ?_
    filter_upwards [hC] with τ h1 hm
    obtain ⟨a', h2, h3⟩ := h1 hm.1
    refine ⟨_, h2.fun_pow 2, ?_⟩
    have := (abs_le.1 (hb _ _ h3)).1
    norm_num
    linarith
  have k2 : -f 0 ^ 2 * Real.exp (2 * C * (t - 0)) ≤ -f t ^ 2 := by
    refine ac_exp_le (f := fun t ↦ -f t ^ 2) ht (hac t ht).neg ?_
    filter_upwards [hC] with τ h1 hm
    obtain ⟨a', h2, h3⟩ := h1 hm.1
    refine ⟨_, (h2.fun_pow 2).fun_neg, ?_⟩
    have := (abs_le.1 (hb _ _ h3)).2
    norm_num
    linarith
  rcases eq_or_ne (f 0) 0 with hz | hz
  · have h1 : f t = 0 := by
      apply (pow_eq_zero_iff two_ne_zero).1 (le_antisymm _ (sq_nonneg _)); simpa [hz] using k2
    rw [h1, hz]
  · have hne : ∀ τ ∈ Icc 0 t, f τ ≠ 0 := by
      intro τ hτ h1
      have h2 := k1 τ hτ.1
      have h3 : 0 < f 0 ^ 2 * Real.exp (-(2 * C) * (τ - 0)) := by positivity
      rw [h1] at h2
      norm_num at h2 h3
      linarith
    have hc : ContinuousOn f (Icc 0 t) := by
      have := (hf t ht).continuousOn; rwa [uIcc_of_le ht] at this
    have h1 := hne t ⟨ht, le_rfl⟩
    rcases hz.lt_or_gt with hz | hz <;> rcases h1.lt_or_gt with h1 | h1
    · rw [sign_neg hz, sign_neg h1]
    · obtain ⟨τ, h3, h4⟩ := intermediate_value_Icc ht hc ⟨hz.le, h1.le⟩
      exact absurd h4 (hne τ h3)
    · obtain ⟨τ, h3, h4⟩ := intermediate_value_Icc' ht hc ⟨h1.le, hz.le⟩
      exact absurd h4 (hne τ h3)
    · rw [sign_pos hz, sign_pos h1]

section Balance
variable {θ : ℝ → Params p d} {s : ℝ → Fin p → ι → ℝ}

namespace IsGradientFlow
variable (h : IsGradientFlow x y θ s)
include h

theorem balance (j : Fin p) {t : ℝ} (ht : 0 ≤ t) :
    (θ t j).1 ^ 2 - ‖(θ t j).2‖ ^ 2 = (θ 0 j).1 ^ 2 - ‖(θ 0 j).2‖ ^ 2 := by
  have hl : LipschitzWith 1 fun q : ℝ × Vec d ↦ ‖q.2‖ :=
    LipschitzWith.of_dist_le_mul fun q r ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact (abs_norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).ge.trans (le_max_right _ _))
  have hn : AbsolutelyContinuousOnInterval (fun t ↦ ‖(θ t j).2‖) 0 t :=
    hl.comp_absolutelyContinuousOnInterval (h.ac j t ht)
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ (θ t j).1 ^ 2 - ‖(θ t j).2‖ ^ 2) 0 t :=
by
    have h1 : AbsolutelyContinuousOnInterval (fun t ↦ (θ t j).1 ^ 2) 0 t := by
      simpa only [pow_two] using (h.ac_fst j ht).fun_mul (h.ac_fst j ht)
    have h2 : AbsolutelyContinuousOnInterval (fun t ↦ ‖(θ t j).2‖ ^ 2) 0 t := by
      simpa only [pow_two] using hn.fun_mul hn
    exact h1.sub h2
  have hd : ∀ᵐ τ, τ ∈ uIcc 0 t →
      HasDerivAt (fun t ↦ (θ t j).1 ^ 2 - ‖(θ t j).2‖ ^ 2) 0 τ := by
    filter_upwards [h.ode, h.ode_fst, Measure.ae_ne volume (0 : ℝ)] with τ h1 h2 hne hm
    rw [uIcc_of_le ht] at hm
    have h0 : 0 < τ := hm.1.lt_of_ne' hne
    have h3 : HasDerivAt (fun τ ↦ (θ τ j).2) (velocity x y (θ τ) (s τ) j).2 τ := (h1 h0 j).snd
    have h4 := (h2 h0 j).fun_pow 2
    have h5 : HasDerivAt (fun τ ↦ ‖(θ τ j).2‖ ^ 2) _ τ := h3.norm_sq
    refine (h4.fun_sub h5).congr_deriv ?_
    rw [real_inner_comm, inner_vel]
    have h6 : ∀ i, residual x y (θ τ) i * s τ j i * ⟪x i, (θ τ j).2⟫_ℝ =
        residual x y (θ τ) i * relu ⟪(θ τ j).2, x i⟫_ℝ := fun i ↦ by
      rw [← slope_mul (h.slope τ h0.le), real_inner_comm]; ring
    simp_rw [h6]
    norm_num
    ring
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hd
  exact (hC t (by simp)).trans (hC 0 (by simp)).symm

theorem norm_le_abs (j : Fin p) (h0 : ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|) {t : ℝ} (ht : 0 ≤ t) :
    ‖(θ t j).2‖ ≤ |(θ t j).1| := by
  apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
  have := h.balance j ht
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  rw [sq_abs] at *
  linarith

theorem exists_deriv_bound (j : Fin p) (h0 : ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|) : ∃ C, ∀ᵐ t, 0 < t →
    ∃ a', HasDerivAt (fun τ ↦ (θ τ j).1) a' t ∧ |a'| ≤ C * |(θ t j).1| := by
  refine ⟨(1 / Fintype.card ι) * ∑ i, √(2 * Fintype.card ι * loss x y (θ 0)) * ‖x i‖, ?_⟩
  filter_upwards [h.ode_fst] with t h1 ht
  refine ⟨_, h1 ht j, ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc, Finset.sum_mul]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_assoc]
  gcongr
  · apply Real.abs_le_sqrt
    refine (residual_sq_le _ i).trans ?_
    gcongr
    exact h.loss_antitone le_rfl ht.le
  · rw [abs_of_nonneg (relu_nonneg _), mul_comm]
    exact (relu_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (by
      gcongr; exact h.norm_le_abs j h0 ht.le))

theorem sign_eq (j : Fin p) (h0 : ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|) {t : ℝ} (ht : 0 ≤ t) :
    SignType.sign (θ t j).1 = SignType.sign (θ 0 j).1 := by
  obtain ⟨C, hC⟩ := h.exists_deriv_bound j h0
  exact sign_const (f := fun t ↦ (θ t j).1) (fun T hT ↦ h.ac_fst j hT) hC ht

/-! ### Lemma 2 -/

theorem exists_energy_le (T : ℝ) :
    ∃ K, ∀ t ∈ Icc 0 T, energy x y (θ t) (s t) ≤ K * loss x y (θ t) := by
  classical
  have hc : ContinuousOn (fun t ↦ (1 / (p : ℝ)) * ∑ j, ((θ t j).1 ^ 2 + ‖(θ t j).2‖ ^ 2))
      (Icc 0 T) := by
    have h1 := h.continuousOn.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici (0 : ℝ))
    have h2 := continuousOn_pi.1 h1
    have h3 : ∀ j, ContinuousOn (fun t ↦ (θ t j).1 ^ 2 + ‖(θ t j).2‖ ^ 2) (Icc 0 T) :=
      fun j ↦ ((h2 j).fst.pow 2).add ((h2 j).snd.norm.pow 2)
    have h4 := continuousOn_finsetSum Finset.univ fun j _ ↦ h3 j
    exact continuousOn_const.mul h4
  obtain ⟨S, hS⟩ := isCompact_Icc.bddAbove_image hc
  obtain ⟨Cx, hCx⟩ := (Set.finite_range fun i ↦ ‖x i‖).bddAbove
  refine ⟨_, fun t ht ↦ energy_le (y := y) (h.slope t ht.1) (Cx := Cx) (S := S)
    (fun i ↦ hCx ⟨i, rfl⟩) fun i ↦ le_trans ?_ (hS ⟨t, ht, rfl⟩)⟩
  dsimp only
  gcongr with j
  obtain ⟨h1, h2, -⟩ := h.slope t ht.1 j i
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h1 h2)

theorem loss_pos (h0 : loss x y (θ 0) ≠ 0) {t : ℝ} (ht : 0 ≤ t) : 0 < loss x y (θ t) := by
  obtain ⟨K, hK⟩ := h.exists_energy_le t
  have h1 := ac_exp_le (c := -K) ht (h.ac_loss ht) (by
    filter_upwards [h.ode_loss] with τ h1 hm
    exact ⟨_, h1 hm.1, by linarith [hK τ (Ioo_subset_Icc_self hm)]⟩)
  exact h1.trans_lt' (mul_pos ((loss_nonneg _).lt_of_ne' h0) (Real.exp_pos _))

theorem ode_loss' (h0 : loss x y (θ 0) ≠ 0) : ∀ᵐ t, 0 < t → HasDerivAt (fun τ ↦ loss x y (θ τ))
    (-(curvature x y (θ t) (s t) * loss x y (θ t))) t := by
  filter_upwards [h.ode_loss] with t h1 ht
  rw [curvature_eq, div_mul_cancel₀ _ (h.loss_pos h0 ht.le).ne']
  exact h1 ht

theorem ac_log_loss (h0 : loss x y (θ 0) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.log (loss x y (θ t))) 0 t := by
  have hL := h.loss_pos h0 ht
  have hlip : LipschitzOnWith (Real.toNNReal (1 / loss x y (θ t))) Real.log (Ici (loss x y (θ t))) := by
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun z hz ↦ (Real.differentiableAt_log
      (hL.trans_le hz).ne')) _ (convex_Ici _)
    intro z hz
    rw [Real.deriv_log, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hL.trans_le hz)), Real.coe_toNNReal _ (by positivity), one_div]
    exact inv_anti₀ hL hz
  refine hlip.comp_absolutelyContinuousOnInterval ?_ (h.ac_loss ht)
  intro τ hτ
  rw [uIcc_of_le ht] at hτ
  exact h.loss_antitone hτ.1 hτ.2

theorem log_loss (h0 : loss x y (θ 0) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u ↦ curvature x y (θ u) (s u)) volume 0 t ∧
    ∫ u in (0 : ℝ)..t, curvature x y (θ u) (s u) =
      Real.log (loss x y (θ 0)) - Real.log (loss x y (θ t)) := by
  have hac := h.ac_log_loss h0 ht
  have e : ∀ᵐ u, u ∈ uIoc 0 t →
      -deriv (fun t ↦ Real.log (loss x y (θ t))) u = curvature x y (θ u) (s u) := by
    filter_upwards [h.ode_loss' h0] with u h1 hu
    rw [uIoc_of_le ht] at hu
    have hp := h.loss_pos h0 hu.1.le
    rw [((h1 hu.1).log hp.ne').deriv]
    field_simp
  constructor
  · exact hac.intervalIntegrable_deriv.neg.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 e)
  · rw [← intervalIntegral.integral_congr_ae e, intervalIntegral.integral_neg,
      hac.integral_deriv_eq_sub]
    ring

end IsGradientFlow
end Balance

theorem lemma1 : Lemma1 := fun _ _ _ _ _ _ _ h j _ ht ↦
  ⟨h.balance j ht, fun h0 ↦ ⟨h.sign_eq j h0 ht, h.norm_le_abs j h0 ht⟩⟩

theorem lemma2 : Lemma2 := by
  intro n p d x y θ s hp h h0
  refine ⟨h.ode_loss' h0, fun t ht ↦ ?_⟩
  have h1 := (h.log_loss h0 ht).2
  have h2 : averageCurvature x y θ s t * t =
      Real.log (loss x y (θ 0)) - Real.log (loss x y (θ t)) := by
    rcases ht.eq_or_lt with rfl | ht'
    · simp
    · rw [averageCurvature, h1]; field_simp
  rw [h2, neg_sub, Real.exp_sub, Real.exp_log (h.loss_pos h0 ht), Real.exp_log (h.loss_pos h0 le_rfl)]
  have := (h.loss_pos h0 le_rfl).ne'
  field_simp

end ShallowRelu
