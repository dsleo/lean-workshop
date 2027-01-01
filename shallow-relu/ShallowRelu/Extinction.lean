import ShallowRelu.Data

/-! # Orthogonal inputs: the extinction phase, deterministic part -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

/-- Continuity argument for finitely many functions: if `f ≤ c` on `[0, τ]` implies `f τ < c`, then
`f ≤ c` on `[0, T]`. -/
theorem bootstrap {κ : Type*} [Finite κ] {f : κ → ℝ → ℝ} {c T : ℝ}
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 T))
    (h : ∀ τ ∈ Icc 0 T, (∀ t ∈ Ico 0 τ, ∀ i, f i t ≤ c) → ∀ i, f i τ < c) :
    ∀ t ∈ Icc 0 T, ∀ i, f i t < c := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht, i, hi⟩ := hno
  set S : Set ℝ := ⋃ i, Icc 0 T ∩ f i ⁻¹' Ici c
  have hS : IsClosed S := isClosed_iUnion_of_finite fun i ↦
    (hf i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset hS
    (iUnion_subset fun i ↦ inter_subset_left)
  obtain ⟨τ, hτ, hmin⟩ := hc.exists_isLeast ⟨t, mem_iUnion.2 ⟨i, ht, hi⟩⟩
  obtain ⟨k, hk, hk2⟩ := mem_iUnion.1 hτ
  refine absurd (h τ hk (fun u hu l ↦ ?_) k) (not_lt.2 hk2)
  by_contra hlt
  exact absurd (hmin (mem_iUnion.2 ⟨l, ⟨hu.1, hu.2.le.trans hk.2⟩, (not_le.1 hlt).le⟩))
    (not_le.2 hu.2)

variable {ι : Type*} [Fintype ι] {p d : ℕ} {x : ι → Vec d} {y : ι → ℝ} {cx Cx cy Cy : ℝ}

theorem bessel (ho : OrthogonalInputs x) (hx : ∀ i, ‖x i‖ ≤ Cx) (w : Vec d) :
    ∑ i, ⟪w, x i⟫_ℝ ^ 2 ≤ Cx ^ 2 * ‖w‖ ^ 2 := by
  classical
  set S := ∑ i, ⟪w, x i⟫_ℝ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have h1 := abs_norm_sq_sub_le x fun i ↦ ⟪w, x i⟫_ℝ
  rw [interaction_eq_zero ho, zero_mul] at h1
  have h2 := sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  have h3 : ∑ i, ⟪w, x i⟫_ℝ ^ 2 * ‖x i‖ ^ 2 ≤ Cx ^ 2 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2) (sq_nonneg _)
  have h4 : S = ⟪w, ∑ i, ⟪w, x i⟫_ℝ • x i⟫_ℝ := by
    rw [inner_sum, hS]; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, pow_two]
  have h5 : S ^ 2 ≤ ‖w‖ ^ 2 * (Cx ^ 2 * S) := by
    calc S ^ 2 ≤ (‖w‖ * ‖∑ i, ⟪w, x i⟫_ℝ • x i‖) ^ 2 := by
          gcongr; conv_lhs => rw [h4]
          exact real_inner_le_norm _ _
      _ ≤ _ := by rw [mul_pow, h2]; gcongr
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

theorem sum_relu_le (ho : OrthogonalInputs x) (hCx : 0 ≤ Cx) (hx : ∀ i, ‖x i‖ ≤ Cx) (w : Vec d) :
    ∑ i, relu ⟪w, x i⟫_ℝ ≤ √(Fintype.card ι) * (Cx * ‖w‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_univ]
  gcongr
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (bessel ho hx w)
  rw [← sq_abs ⟪w, x i⟫_ℝ]
  exact pow_le_pow_left₀ (relu_nonneg _) (relu_le_abs _) 2

section Dynamics
variable {θ : ℝ → Params p d} {s : ℝ → Fin p → ι → ℝ}

namespace IsGradientFlow
variable (h : IsGradientFlow x y θ s) (ho : OrthogonalInputs x)
include h ho

theorem ode_orth : ∀ᵐ t, 0 < t → ∀ j i, HasDerivAt (fun τ ↦ ⟪(θ τ j).2, x i⟫_ℝ)
    ((θ t j).1 / Fintype.card ι * (residual x y (θ t) i * s t j i * ‖x i‖ ^ 2)) t := by
  classical
  filter_upwards [h.ode_inner] with t h1 ht j i
  refine (h1 ht j (x i)).congr_deriv ?_
  rw [Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
  · intro k _ hk; rw [ho hk, mul_zero]
  · simp

theorem ode_relu {T : ℝ} (hT : 0 ≤ T) : ∀ᵐ t, t ∈ Ioo 0 T → ∀ j i,
    HasDerivAt (fun τ ↦ relu ⟪(θ τ j).2, x i⟫_ℝ) ((θ t j).1 / Fintype.card ι *
      (residual x y (θ t) i * ‖x i‖ ^ 2) * paperSlope x (θ t) j i) t := by
  have h1 : ∀ j i, ∀ᵐ t, t ∈ Ioo 0 T → ∀ u' σ, HasDerivAt (fun τ ↦ ⟪(θ τ j).2, x i⟫_ℝ) u' t →
      (0 < ⟪(θ t j).2, x i⟫_ℝ → σ = 1) → (⟪(θ t j).2, x i⟫_ℝ < 0 → σ = 0) →
      HasDerivAt (fun τ ↦ relu ⟪(θ τ j).2, x i⟫_ℝ) (σ * u') t ∧ (⟪(θ t j).2, x i⟫_ℝ = 0 → u' = 0) :=
    fun j i ↦ ae_hasDerivAt_relu (h.ac_inner j (x i) hT)
  filter_upwards [h.ode_orth ho, ae_all_iff.2 fun j ↦ ae_all_iff.2 (h1 j)] with t h2 h3 ht j i
  have hσ := paperSlope_isReluSlope (x := x) (θ t) j i
  refine (h3 j i ht _ _ (h2 ht.1 j i) hσ.2.2.1 hσ.2.2.2).1.congr_deriv ?_
  by_cases hu : 0 < ⟪(θ t j).2, x i⟫_ℝ
  · rw [(h.slope t ht.1.le j i).2.2.1 hu]; ring
  · simp [paperSlope, hu]

/-- Second layer weights grow at most like `exp(R C_x t / √n)`, if residuals are at most `R`. -/
theorem fst_sq_le (hCx : 0 ≤ Cx) (hx : ∀ i, ‖x i‖ ≤ Cx) (j : Fin p)
    (h0 : ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|) {R T : ℝ} (hT : 0 ≤ T)
    (hR : ∀ t ∈ Ico 0 T, ∀ i, |residual x y (θ t) i| ≤ R) :
    (θ T j).1 ^ 2 ≤ (θ 0 j).1 ^ 2 * Real.exp (2 * (R * Cx / √(Fintype.card ι)) * T) := by
  rcases isEmpty_or_nonempty ι with he | he
  · have hd : ∀ᵐ t, t ∈ Ioo 0 T → ∃ f', HasDerivAt (fun τ ↦ -(θ τ j).1 ^ 2) f' t ∧ 0 ≤ f' := by
      filter_upwards [h.ode_fst] with t h1 ht
      exact ⟨_, ((h1 ht.1 j).fun_pow 2).fun_neg, by simp⟩
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ -(θ t j).1 ^ 2) 0 T := by
      simpa only [pow_two] using ((h.ac_fst j hT).fun_mul (h.ac_fst j hT)).fun_neg
    have := ac_le_of_deriv_nonneg hT hac hd
    simp only [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, div_zero, mul_zero, zero_mul,
      Real.exp_zero, mul_one]
    linarith
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ -(θ t j).1 ^ 2) 0 T := by
    simpa only [pow_two] using ((h.ac_fst j hT).fun_mul (h.ac_fst j hT)).fun_neg
  have h1 := ac_exp_le (f := fun t ↦ -(θ t j).1 ^ 2) (c := 2 * (R * Cx / √(Fintype.card ι))) hT
    hac (by
      filter_upwards [h.ode_fst] with t h1 ht
      refine ⟨_, ((h1 ht.1 j).fun_pow 2).fun_neg, ?_⟩
      set a := (θ t j).1
      set S := ∑ i, residual x y (θ t) i * relu ⟪(θ t j).2, x i⟫_ℝ
      have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR t ⟨ht.1.le, ht.2⟩ (Classical.arbitrary ι))
      have h2 : |S| ≤ R * (√(Fintype.card ι) * (Cx * |a|)) := by
        calc |S| ≤ ∑ i, R * relu ⟪(θ t j).2, x i⟫_ℝ := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
              exact mul_le_mul_of_nonneg_right (hR t ⟨ht.1.le, ht.2⟩ i) (relu_nonneg _)
          _ ≤ R * (√(Fintype.card ι) * (Cx * ‖(θ t j).2‖)) := by
              rw [← Finset.mul_sum]; gcongr; exact sum_relu_le ho hCx hx _
          _ ≤ _ := by gcongr; exact h.norm_le_abs j h0 ht.1.le
      have h3 : a * S ≤ R * √(Fintype.card ι) * Cx * a ^ 2 := by
        calc a * S ≤ |a| * |S| := (le_abs_self _).trans (abs_mul _ _).le
          _ ≤ |a| * (R * (√(Fintype.card ι) * (Cx * |a|))) := by gcongr
          _ = R * √(Fintype.card ι) * Cx * |a| ^ 2 := by ring
          _ = _ := by rw [sq_abs]
      have h4 : R * Cx / √(Fintype.card ι) = R * √(Fintype.card ι) * Cx / Fintype.card ι := by
        rw [div_eq_div_iff (by positivity) hn.ne']
        calc R * Cx * Fintype.card ι
            = R * Cx * (√(Fintype.card ι) * √(Fintype.card ι)) := by rw [Real.mul_self_sqrt hn.le]
          _ = _ := by ring
      have h5 : ((2 : ℕ) : ℝ) * a ^ (2 - 1) * (1 / Fintype.card ι * S) = 2 * (a * S / Fintype.card ι)
        := by norm_num; ring
      rw [h5, h4]
      have h6 : a * S / Fintype.card ι ≤ R * √(Fintype.card ι) * Cx * a ^ 2 / Fintype.card ι := by
        gcongr
      have h7 : R * √(Fintype.card ι) * Cx * a ^ 2 / Fintype.card ι =
        R * √(Fintype.card ι) * Cx / Fintype.card ι * a ^ 2 := by ring
      linarith)
  rw [sub_zero] at h1
  linarith

/-- `aⱼ² - ∑ᵢ ⟨wⱼ, xᵢ⟩₊² / ‖xᵢ‖²` is conserved. -/
theorem sq_sub_sum_relu (hx : ∀ i, x i ≠ 0) (j : Fin p) {T : ℝ} (hT : 0 ≤ T) :
    (θ T j).1 ^ 2 - ∑ i, relu ⟪(θ T j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2 =
      (θ 0 j).1 ^ 2 - ∑ i, relu ⟪(θ 0 j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2 := by
  have a1 : ∀ i ∈ Finset.univ, AbsolutelyContinuousOnInterval
      (fun t ↦ relu ⟪(θ t j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2) 0 T := by
    intro i _
    simp only [pow_two, div_eq_inv_mul]
    exact ((h.ac_relu j (x i) hT).fun_mul (h.ac_relu j (x i) hT)).const_mul _
  have a2 : AbsolutelyContinuousOnInterval (fun t ↦ (θ t j).1 ^ 2) 0 T := by
    simpa only [pow_two] using (h.ac_fst j hT).fun_mul (h.ac_fst j hT)
  have hac : AbsolutelyContinuousOnInterval
      (fun t ↦ (θ t j).1 ^ 2 - ∑ i, relu ⟪(θ t j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2) 0 T :=
    a2.sub (ac_sum Finset.univ a1)
  have hd : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt
      (fun t ↦ (θ t j).1 ^ 2 - ∑ i, relu ⟪(θ t j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2) 0 t := by
    filter_upwards [h.ode_fst, h.ode_relu ho hT, Measure.ae_ne volume (0 : ℝ),
      Measure.ae_ne volume T] with t h1 h2 h0 h0' hm
    rw [uIcc_of_le hT] at hm
    have ht : t ∈ Ioo 0 T := ⟨hm.1.lt_of_ne' h0, hm.2.lt_of_ne h0'⟩
    have b1 : ∀ i ∈ Finset.univ, HasDerivAt (fun τ ↦ relu ⟪(θ τ j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2) _ t :=
      fun i _ ↦ ((h2 ht j i).fun_pow 2).div_const _
    refine (((h1 ht.1 j).fun_pow 2).fun_sub (HasDerivAt.fun_sum b1)).congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hxi := norm_ne_zero_iff.2 (hx i)
    have e : relu ⟪(θ t j).2, x i⟫_ℝ * paperSlope x (θ t) j i = relu ⟪(θ t j).2, x i⟫_ℝ := by
      unfold paperSlope
      split_ifs with hu
      · rw [mul_one]
      · rw [relu_of_nonpos (not_lt.1 hu), zero_mul]
    calc _ = 2 * (θ t j).1 / Fintype.card ι * residual x y (θ t) i * (relu ⟪(θ t j).2, x i⟫_ℝ -
          relu ⟪(θ t j).2, x i⟫_ℝ * paperSlope x (θ t) j i) := by
          field_simp; norm_num; ring
      _ = 0 := by rw [e]; ring
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hd
  exact (hC T (by simp)).trans (hC 0 (by simp)).symm

/-- `‖w‖²` grows by at most the energy of the activations. -/
theorem norm_sq_le (hx : ∀ i, x i ≠ 0) (j : Fin p) {T : ℝ} (hT : 0 ≤ T) :
    ‖(θ T j).2‖ ^ 2 ≤ ‖(θ 0 j).2‖ ^ 2 + ∑ i, relu ⟪(θ T j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2 := by
  have h1 := h.sq_sub_sum_relu ho hx j hT
  have h2 := h.balance j hT
  have h3 : 0 ≤ ∑ i, relu ⟪(θ 0 j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2 := by positivity
  linarith

/-- During the extinction phase the network stays small. -/
theorem network_small (hd : DataBounds x y cx Cx cy Cy) (hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|)
    {M T : ℝ} (hM : ∀ j i, relu ⟪(θ 0 j).2, x i⟫_ℝ ≤ M) (hT : 0 ≤ T)
    (h1 : 3 * Cy * Cx / √(Fintype.card ι) * T ≤ 1)
    (h2 : (1 / p) * ∑ j, 2 * |(θ 0 j).1| *
      (M + 3 * Cy * Cx ^ 2 / Fintype.card ι * T * |(θ 0 j).1|) < cy / 2) :
    ∀ t ∈ Icc 0 T, ∀ i, |network (θ t) (x i)| < cy / 2 := by
  have hnet : ∀ i t, network (θ t) (x i) = y i - residual x y (θ t) i := fun i t ↦ by
    rw [residual]; ring
  refine bootstrap (f := fun i t ↦ |network (θ t) (x i)|) (fun i ↦ ?_) fun τ hτ hsmall i ↦ ?_
  · simp_rw [hnet]
    have := (h.ac_residual i hT).continuousOn
    rw [uIcc_of_le hT] at this
    exact (continuousOn_const.sub this).abs
  have hCy : 0 < Cy := hd.cy_pos.trans_le ((hd.le_abs i).trans (hd.abs_le i))
  have hcy := (hd.le_abs i).trans (hd.abs_le i)
  have hCx : 0 < Cx := hd.cx_pos.trans_le ((hd.le_norm i).trans (hd.norm_le i))
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hR : ∀ t ∈ Ico 0 τ, ∀ k, |residual x y (θ t) k| ≤ 3 / 2 * Cy := by
    intro t ht k
    have h3 := hsmall t ht k
    rw [residual]
    exact (abs_sub _ _).trans (by linarith [hd.abs_le k])
  have ha : ∀ j, ∀ t ∈ Icc 0 τ, |(θ t j).1| ≤ 2 * |(θ 0 j).1| := by
    intro j t ht
    have h4 := h.fst_sq_le ho hCx.le hd.norm_le j (hb j) ht.1
      (fun u hu ↦ hR u ⟨hu.1, hu.2.trans_le ht.2⟩)
    have h5 : Real.exp (2 * (3 / 2 * Cy * Cx / √(Fintype.card ι)) * t) ≤ 4 := by
      calc _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.2
            refine le_trans ?_ h1
            calc _ = 3 * Cy * Cx / √(Fintype.card ι) * t := by ring
              _ ≤ _ := by gcongr; exact ht.2.trans hτ.2
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [sq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (θ 0 j).1]
  have hu : ∀ j, relu ⟪(θ τ j).2, x i⟫_ℝ ≤
      M + 3 * Cy * Cx ^ 2 / Fintype.card ι * T * |(θ 0 j).1| := by
    intro j
    set b := 3 * Cy * Cx ^ 2 / Fintype.card ι * |(θ 0 j).1|
    have a1 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ b * t) 0 τ :=
      (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ b * t).contDiffOn.absolutelyContinuousOnInterval
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ b * t - relu ⟪(θ t j).2, x i⟫_ℝ) 0 τ :=
      a1.sub (h.ac_relu j (x i) hτ.1)
    have h4 := ac_le_of_deriv_nonneg hτ.1 hac (by
      filter_upwards [h.ode_relu ho hτ.1] with t h2 ht
      have b2 : HasDerivAt (fun t : ℝ ↦ b * t) (b * 1) t := (hasDerivAt_id t).const_mul _
      refine ⟨_, b2.fun_sub (h2 ht j i), ?_⟩
      rw [mul_one, sub_nonneg]
      refine (le_abs_self _).trans ?_
      have hσ := paperSlope_isReluSlope (x := x) (θ t) j i
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hn, abs_of_nonneg hσ.1,
        abs_of_nonneg (sq_nonneg ‖x i‖)]
      calc _ ≤ 2 * |(θ 0 j).1| / Fintype.card ι * (3 / 2 * Cy * Cx ^ 2) * 1 := by
            gcongr
            · exact hσ.1
            · exact ha j t ⟨ht.1.le, ht.2.le⟩
            · exact hR t ⟨ht.1.le, ht.2⟩ i
            · exact hd.norm_le i
            · exact hσ.2.1
        _ = b := by simp only [b]; ring)
    simp only [mul_zero, zero_sub] at h4
    have h5 : b * τ ≤ 3 * Cy * Cx ^ 2 / Fintype.card ι * T * |(θ 0 j).1| := by
      calc b * τ = 3 * Cy * Cx ^ 2 / Fintype.card ι * τ * |(θ 0 j).1| := by simp only [b]; ring
        _ ≤ _ := by gcongr; exact hτ.2
    linarith [hM j i]
  refine lt_of_le_of_lt ?_ h2
  rw [network, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
  have := relu_nonneg ⟪(θ τ j).2, x i⟫_ℝ
  gcongr
  · exact ha j τ ⟨hτ.1, le_rfl⟩
  · exact hu j

/-- **Lemma 8**, deterministic part. -/
theorem extinction (hr : NoReactivation x θ) (hd : DataBounds x y cx Cx cy Cy) {δ M T : ℝ}
    (hδ : 0 < δ) (hΔ : ∀ j, δ ^ 2 ≤ (θ 0 j).1 ^ 2 - ‖(θ 0 j).2‖ ^ 2) (hT : 0 ≤ T)
    (hM : ∀ j i, relu ⟪(θ 0 j).2, x i⟫_ℝ ≤ M)
    (hMT : M ≤ δ * cy * cx ^ 2 / (2 * Fintype.card ι) * T)
    (hs : ∀ t ∈ Icc 0 T, ∀ i, |network (θ t) (x i)| < cy / 2) (j : Fin p) (i : ι) :
    (0 < (θ 0 j).1 * y i → relu ⟪(θ 0 j).2, x i⟫_ℝ ≤ relu ⟪(θ T j).2, x i⟫_ℝ) ∧
    ((θ 0 j).1 * y i < 0 → ⟪(θ T j).2, x i⟫_ℝ ≤ 0) := by
  have hb : ‖(θ 0 j).2‖ ≤ |(θ 0 j).1| := by
    apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
    rw [sq_abs]; nlinarith [hΔ j]
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hsign : ∀ t, 0 ≤ t → SignType.sign ((θ t j).1 * y i) = SignType.sign ((θ 0 j).1 * y i) :=
    fun t ht ↦ by rw [sign_mul, sign_mul, h.sign_eq j hb ht]
  -- the residual keeps the sign of the label, and half of its size
  have hres : ∀ t ∈ Icc 0 T, cy / 2 * |y i| ≤ residual x y (θ t) i * y i := by
    intro t ht
    have h1 := hs t ht i
    have h2 : network (θ t) (x i) * y i ≤ cy / 2 * |y i| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr
    have h3 : cy * |y i| ≤ |y i| * |y i| := by gcongr; exact hd.le_abs i
    rw [abs_mul_abs_self] at h3
    rw [residual, sub_mul]
    linarith
  have hcy := hd.cy_pos
  have hyi : 0 < |y i| := hcy.trans_le (hd.le_abs i)
  constructor
  · intro hpos
    refine ac_le_of_deriv_nonneg (f := fun t ↦ relu ⟪(θ t j).2, x i⟫_ℝ) hT
      (h.ac_relu j (x i) hT) ?_
    filter_upwards [h.ode_relu ho hT] with t h1 ht
    refine ⟨_, h1 ht j i, mul_nonneg ?_ (paperSlope_isReluSlope (x := x) (θ t) j i).1⟩
    have h2 : 0 < (θ t j).1 * y i := sign_eq_one_iff.1 ((hsign t ht.1.le).trans (sign_pos hpos))
    have h3 := (by positivity : 0 < cy / 2 * |y i|).trans_le (hres t ⟨ht.1.le, ht.2.le⟩)
    have h4 : 0 ≤ (θ t j).1 * residual x y (θ t) i := by
      have : 0 < ((θ t j).1 * residual x y (θ t) i) * y i ^ 2 := by nlinarith [mul_pos h2 h3]
      by_contra hlt
      nlinarith [mul_nonneg (neg_nonneg.2 (not_le.1 hlt).le) (sq_nonneg (y i))]
    calc 0 ≤ (θ t j).1 * residual x y (θ t) i * ‖x i‖ ^ 2 / Fintype.card ι := by positivity
      _ = _ := by ring
  · intro hneg
    by_contra hpos
    rw [not_le] at hpos
    have halive : ∀ t ∈ Icc 0 T, 0 < ⟪(θ t j).2, x i⟫_ℝ := by
      intro t ht
      by_contra hle
      exact absurd (hr j i t T ht.1 ht.2 (not_lt.1 hle)) (not_le.2 hpos)
    set b := δ * cy * cx ^ 2 / (2 * Fintype.card ι)
    have a1 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ -(b * t)) 0 T :=
      (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ -(b * t)).contDiffOn.absolutelyContinuousOnInterval
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ -(b * t) - relu ⟪(θ t j).2, x i⟫_ℝ) 0 T :=
      a1.sub (h.ac_relu j (x i) hT)
    have h4 := ac_le_of_deriv_nonneg hT hac (by
      filter_upwards [h.ode_relu ho hT] with t h2 ht
      have b2 : HasDerivAt (fun t : ℝ ↦ -(b * t)) (-(b * 1)) t :=
        ((hasDerivAt_id t).const_mul _).fun_neg
      refine ⟨_, b2.fun_sub (h2 ht j i), ?_⟩
      have h1 : paperSlope x (θ t) j i = 1 := by
        simp [paperSlope, halive t ⟨ht.1.le, ht.2.le⟩]
      have h2 : (θ t j).1 * y i < 0 := sign_eq_neg_one_iff.1 ((hsign t ht.1.le).trans (sign_neg hneg))
      have h3 := hres t ⟨ht.1.le, ht.2.le⟩
      have h5 : δ ≤ |(θ t j).1| := by
        apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
        rw [sq_abs]
        have := h.balance j ht.1.le
        nlinarith [hΔ j, sq_nonneg ‖(θ t j).2‖]
      have h6 : (θ t j).1 * residual x y (θ t) i ≤ -(δ * (cy / 2)) := by
        have e1 : ((θ t j).1 * y i) * (residual x y (θ t) i * y i) =
            (θ t j).1 * residual x y (θ t) i * |y i| ^ 2 := by rw [sq_abs]; ring
        have e2 : (θ t j).1 * y i = -(|(θ t j).1| * |y i|) := by
          rw [← abs_mul, abs_of_neg h2, neg_neg]
        have e3 : (δ * |y i|) * (cy / 2 * |y i|) ≤
            (|(θ t j).1| * |y i|) * (residual x y (θ t) i * y i) := by gcongr
        have e4 : (θ t j).1 * residual x y (θ t) i * |y i| ^ 2 ≤ -(δ * (cy / 2)) * |y i| ^ 2 := by
          rw [← e1, e2]; linarith
        exact le_of_mul_le_mul_right e4 (by positivity)
      have h7 : cx ^ 2 ≤ ‖x i‖ ^ 2 := pow_le_pow_left₀ hd.cx_pos.le (hd.le_norm i) 2
      have h8 : (θ t j).1 * residual x y (θ t) i * ‖x i‖ ^ 2 ≤ -(δ * (cy / 2)) * cx ^ 2 := by
        have : 0 < δ * (cy / 2) := by have := hd.cy_pos; positivity
        nlinarith
      rw [h1, mul_one, mul_one, sub_nonneg]
      calc _ = (θ t j).1 * residual x y (θ t) i * ‖x i‖ ^ 2 / Fintype.card ι := by ring
        _ ≤ -(δ * (cy / 2)) * cx ^ 2 / Fintype.card ι := by gcongr
        _ = _ := by simp only [b]; field_simp)
    simp only [mul_zero, neg_zero, zero_sub] at h4
    rw [relu_of_pos hpos.le] at h4
    linarith [hM j i]

/-- **Proposition 1**, deterministic part: once the wrong neurons are extinct. -/
theorem curvature_le_of_extinct [Nonempty ι] (hp : 0 < p) (hd : DataBounds x y cx Cx cy Cy)
    (hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|) {t H : ℝ} (ht : 0 ≤ t)
    (hext : ∀ j i, (θ 0 j).1 * y i < 0 → ⟪(θ t j).2, x i⟫_ℝ ≤ 0)
    (hH : ∀ i, |network (θ t) (x i)| ≤ H) (hL : loss x y (θ t) ≠ 0) :
    curvature x y (θ t) (s t) ≤ 2 / Fintype.card ι * Cx ^ 2 *
      ((1 / p) * ∑ j, ((θ 0 j).1 ^ 2 + ‖(θ 0 j).2‖ ^ 2) +
        2 * (√(Fintype.card ι * p) * H / cx)) := by
  classical
  have hcx := hd.cx_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH (Classical.arbitrary ι))
  have hx0 : ∀ i, x i ≠ 0 := fun i hi ↦ by
    have := hd.le_norm i; rw [hi, norm_zero] at this; linarith
  set W : Fin p → ℝ := fun j ↦ ∑ i, relu ⟪(θ t j).2, x i⟫_ℝ ^ 2 / ‖x i‖ ^ 2
  set b : Fin p → ι → ℝ := fun j i ↦ |(θ t j).1| * relu ⟪(θ t j).2, x i⟫_ℝ
  have hb0 : ∀ j i, 0 ≤ b j i := fun j i ↦ mul_nonneg (abs_nonneg _) (relu_nonneg _)
  have hW0 : ∀ j, 0 ≤ W j := fun j ↦ by positivity
  -- all contributions to the output `i` have the sign of `yᵢ`
  have hsum : ∀ i, ∑ j, b j i ≤ p * H := by
    intro i
    have hyi : 0 < |y i| := hd.cy_pos.trans_le (hd.le_abs i)
    have h1 : ∀ j, b j i * |y i| = (θ t j).1 * relu ⟪(θ t j).2, x i⟫_ℝ * y i := by
      intro j
      by_cases hu : ⟪(θ t j).2, x i⟫_ℝ ≤ 0
      · simp [b, relu_of_nonpos hu]
      · have h2 : 0 ≤ (θ 0 j).1 * y i := by
          by_contra hneg; exact hu (hext j i (not_le.1 hneg))
        have h3 : 0 ≤ (θ t j).1 * y i := by
          rw [← sign_nonneg_iff, sign_mul, h.sign_eq j (hb j) ht, ← sign_mul, sign_nonneg_iff]
          exact h2
        calc b j i * |y i| = |(θ t j).1 * y i| * relu ⟪(θ t j).2, x i⟫_ℝ := by
              rw [abs_mul]; simp only [b]; ring
          _ = _ := by rw [abs_of_nonneg h3]; ring
    have h4 : (∑ j, b j i) * |y i| = p * (network (θ t) (x i) * y i) := by
      rw [Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ h1 j, ← Finset.sum_mul, network]
      field_simp
    have h5 : network (θ t) (x i) * y i ≤ H * |y i| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr; exact hH i
    refine le_of_mul_le_mul_right ?_ hyi
    rw [h4, mul_assoc]; gcongr
  have hWb : ∀ j, W j ^ 2 ≤ (∑ i, b j i ^ 2) / cx ^ 2 := by
    intro j
    have h1 : W j ≤ (θ t j).1 ^ 2 := by
      have h2 := h.norm_le_abs j (hb j) ht
      have h3 : W j ≤ ‖(θ t j).2‖ ^ 2 := by
        have ho' : OrthogonalInputs fun i ↦ ‖x i‖⁻¹ • x i := fun i k hik ↦ by
          simp [inner_smul_left, inner_smul_right, ho hik]
        have h4 := bessel ho' (Cx := 1) (fun i ↦ by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx0 i))])
          (θ t j).2
        rw [one_pow, one_mul] at h4
        refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) h4
        rw [inner_smul_right, mul_pow, inv_pow, ← div_eq_inv_mul]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs ⟪(θ t j).2, x i⟫_ℝ]
        exact pow_le_pow_left₀ (relu_nonneg _) (relu_le_abs _) 2
      calc W j ≤ ‖(θ t j).2‖ ^ 2 := h3
        _ ≤ |(θ t j).1| ^ 2 := by gcongr
        _ = _ := sq_abs _
    calc W j ^ 2 = W j * W j := pow_two _
      _ ≤ (θ t j).1 ^ 2 * W j := by gcongr
      _ ≤ (θ t j).1 ^ 2 * ∑ i, relu ⟪(θ t j).2, x i⟫_ℝ ^ 2 / cx ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ hcx.le (hd.le_norm i) 2)
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [b]; rw [mul_pow, sq_abs]; ring
  have hWsum : (1 / p) * ∑ j, W j ≤ √(Fintype.card ι * p) * H / cx := by
    have h1 : (∑ j, W j) ^ 2 ≤ (p * (√(Fintype.card ι * p) * H / cx)) ^ 2 := by
      calc (∑ j, W j) ^ 2 ≤ p * ∑ j, W j ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := W)
        _ ≤ p * ∑ j, (∑ i, b j i ^ 2) / cx ^ 2 := by gcongr with j; exact hWb j
        _ = p * (∑ i, ∑ j, b j i ^ 2) / cx ^ 2 := by
            rw [← Finset.sum_div, Finset.sum_comm]; ring
        _ ≤ p * (∑ _i : ι, (p * H) ^ 2) / cx ^ 2 := by
            gcongr with i
            refine (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hb0 j i).trans ?_
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hb0 j i) (hsum i) 2
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow (p : ℝ) (_ / _), div_pow,
              mul_pow (√_), Real.sq_sqrt (by positivity)]
            ring
    have h2 := (abs_le_of_sq_le_sq' h1 (by positivity)).2
    rw [one_div, inv_mul_le_iff₀ hp']; exact h2
  have hL' : 0 < loss x y (θ t) := (loss_nonneg _).lt_of_ne' hL
  rw [curvature_eq, div_le_iff₀ hL']
  have hslope := h.slope t ht
  have := energy_le (y := y) hslope hd.norm_le (S := (1 / p) * ∑ j, ((θ 0 j).1 ^ 2 +
    ‖(θ 0 j).2‖ ^ 2) + 2 * (√(Fintype.card ι * p) * H / cx)) (fun i ↦ by
      calc (1 / (p : ℝ)) * ∑ j, ((θ t j).1 ^ 2 + ‖(θ t j).2‖ ^ 2) * s t j i ^ 2
          ≤ (1 / p) * ∑ j, (((θ 0 j).1 ^ 2 + ‖(θ 0 j).2‖ ^ 2) + 2 * W j) := by
            gcongr with j
            have h1 : s t j i ^ 2 ≤ 1 := pow_le_one₀ (hslope j i).1 (hslope j i).2.1
            have h2 := h.balance j ht
            have h3 : ‖(θ t j).2‖ ^ 2 ≤ ‖(θ 0 j).2‖ ^ 2 + W j := h.norm_sq_le ho hx0 j ht
            calc _ ≤ ((θ t j).1 ^ 2 + ‖(θ t j).2‖ ^ 2) * 1 := by gcongr
              _ ≤ _ := by linarith
        _ = (1 / p) * ∑ j, ((θ 0 j).1 ^ 2 + ‖(θ 0 j).2‖ ^ 2) + 2 * ((1 / p) * ∑ j, W j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ ≤ _ := by gcongr)
  rwa [interaction_eq_zero ho, add_zero] at this

end IsGradientFlow
end Dynamics
end ShallowRelu
