import ShallowRelu.Curvature

/-! # Theorem 1 for a good initialization -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

/-- A function that cannot decrease while it is positive stays above its (positive) initial value. -/
theorem ac_ge_of_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (h0 : 0 < f a)
    (h : ∀ᵐ t, t ∈ Ioo a b → 0 < f t → ∃ f', HasDerivAt f f' t ∧ 0 ≤ f') : f a ≤ f b := by
  have hc : ContinuousOn f (Icc a b) := by have := hf.continuousOn; rwa [uIcc_of_le hab] at this
  have key : ∀ t ∈ Icc a b, (∀ τ ∈ Ioo a t, 0 < f τ) → f a ≤ f t := by
    intro t ht hpos
    refine ac_le_of_deriv_nonneg ht.1 (hf.mono ?_) ?_
    · rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    · filter_upwards [h] with τ h1 h2
      exact h1 ⟨h2.1, h2.2.trans_le ht.2⟩ (hpos τ h2)
  by_contra hlt
  have hne : ∃ t ∈ Icc a b, f t ≤ 0 := by
    by_contra hno
    push Not at hno
    exact hlt (key b ⟨hab, le_rfl⟩ fun τ hτ ↦ hno τ (Ioo_subset_Icc_self hτ))
  have hcl : IsCompact (Icc a b ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨t, ht1, ht2⟩ := hne
  have hm := hcl.sInf_mem ⟨t, ht1, ht2⟩
  set z := sInf (Icc a b ∩ f ⁻¹' Iic 0)
  have h2 := key z hm.1 fun τ hτ ↦ by
    by_contra hle
    exact absurd (csInf_le hcl.bddBelow ⟨⟨hτ.1.le, hτ.2.le.trans hm.1.2⟩, not_lt.1 hle⟩)
      (not_le.2 hτ.2)
  exact absurd (h2.trans hm.2) (not_le.2 h0)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p d : ℕ} {x : ι → Vec d} {y : ι → ℝ}
  {cx Cx cy Cy : ℝ}

theorem interaction_le (hd : DataBounds x y cx Cx cy Cy) (hl : LowCorrelation x cx cy Cy)
    (i : ι) : interaction x ≤ 2 / 5 * cx ^ 2 := by
  have hcx := hd.cx_pos
  have hcy := hd.cy_pos
  have hy : cy ≤ Cy := (hd.le_abs i).trans (hd.abs_le i)
  rcases Nat.lt_or_ge 1 (Fintype.card ι) with hn | hn
  · have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    have h1 : (5 / 4 : ℝ) ≤ √(Fintype.card ι) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    calc interaction x ≤ cx ^ 2 / (2 * √(Fintype.card ι)) * (cy / Cy) := hl.le
      _ ≤ cx ^ 2 / (2 * (5 / 4)) * 1 := by
          have h2 : cy / Cy ≤ 1 := (div_le_one (hcy.trans_le hy)).2 hy
          have h3 : 0 ≤ cy / Cy := div_nonneg hcy.le (hcy.trans_le hy).le
          gcongr
      _ = _ := by ring
  · have := Fintype.card_le_one_iff_subsingleton.1 hn
    rw [interaction_eq_zero fun a b hab ↦ absurd (Subsingleton.elim a b) hab]
    positivity

/-- The pointwise lower bound (8): it only needs `|aⱼ| ≥ ‖wⱼ‖`. -/
theorem curvature_ge (hd : DataBounds x y cx Cx cy Cy) (hl : LowCorrelation x cx cy Cy)
    [Nonempty ι] {θ : Params p d} (hθ : ∀ j, ‖(θ j).2‖ ≤ |(θ j).1|) {σ : Fin p → ι → ℝ}
    (hσ : IsReluSlope x θ σ) (hL : loss x y θ ≠ 0) :
    6 / 5 * (cx ^ 2 / Cx) * cy / Fintype.card ι * ⨅ i, |1 - residual x y θ i / y i| ≤
      curvature x y θ σ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcx := hd.cx_pos
  have hcy := hd.cy_pos
  have hCx : 0 < Cx := hcx.trans_le ((hd.le_norm i₀).trans (hd.norm_le i₀))
  have hL' : 0 < loss x y θ := (loss_nonneg θ).lt_of_ne' hL
  set M := ⨅ i, |1 - residual x y θ i / y i|
  have hM : 0 ≤ M := Real.iInf_nonneg fun i ↦ abs_nonneg _
  have key : ∀ i, cy / Cx * M ≤ (1 / p) * ∑ j, (θ j).1 ^ 2 * σ j i ^ 2 := by
    intro i
    have hy : y i ≠ 0 := by intro h; have := hd.le_abs i; rw [h, abs_zero] at this; linarith
    have h1 : cy * M ≤ |y i - residual x y θ i| := by
      calc cy * M ≤ |y i| * |1 - residual x y θ i / y i| := by
            gcongr
            · exact hd.le_abs i
            · exact ciInf_le (Set.finite_range _).bddBelow i
        _ = _ := by rw [← abs_mul]; congr 1; field_simp
    have h2 : |y i - residual x y θ i| ≤ (1 / p) * ∑ j, Cx * ((θ j).1 ^ 2 * σ j i ^ 2) := by
      have : y i - residual x y θ i = (1 / p) * ∑ j, (θ j).1 * relu ⟪(θ j).2, x i⟫_ℝ := by
        simp [residual, network]
      rw [this, abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
      rcases le_or_gt ⟪(θ j).2, x i⟫_ℝ 0 with h | h
      · rw [relu_of_nonpos h, mul_zero]; positivity
      · rw [(hσ j i).2.2.1 h, relu_of_pos h.le, ← sq_abs (θ j).1]
        calc |(θ j).1| * ⟪(θ j).2, x i⟫_ℝ ≤ |(θ j).1| * (|(θ j).1| * Cx) := by
              gcongr
              exact (real_inner_le_norm _ _).trans (by
                gcongr
                · exact hθ j
                · exact hd.norm_le i)
          _ = _ := by ring
    rw [← Finset.mul_sum] at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hCx]
    linarith
  have h3 := le_energy (y := y) hσ hcx.le hd.le_norm (by positivity) key
  have h4 := interaction_le hd hl i₀
  rw [curvature_eq, le_div_iff₀ hL']
  refine le_trans ?_ h3
  have h5 : 0 ≤ 2 / (Fintype.card ι : ℝ) * (cy / Cx * M) * loss x y θ := by positivity
  have h6 : 3 / 5 * cx ^ 2 ≤ cx ^ 2 - interaction x := by linarith
  calc _ = 3 / 5 * cx ^ 2 * (2 / (Fintype.card ι : ℝ) * (cy / Cx * M) * loss x y θ) := by
        field_simp; ring
    _ ≤ (cx ^ 2 - interaction x) * (2 / (Fintype.card ι : ℝ) * (cy / Cx * M) * loss x y θ) := by
        gcongr
    _ = _ := by ring

section Dynamics
variable {θ : ℝ → Params p d} {s : ℝ → Fin p → ι → ℝ} (h : IsGradientFlow x y θ s)
include h

/-- The mean of `aⱼ²` grows at most linearly. -/
theorem mean_sq_le (hy : ∀ i, |y i| ≤ Cy) {t : ℝ} (ht : 0 ≤ t) :
    (1 / p) * ∑ j, (θ t j).1 ^ 2 ≤ (1 / p) * ∑ j, (θ 0 j).1 ^ 2 + Cy ^ 2 * t := by
  have a1 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Cy ^ 2 * t) 0 t :=
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ Cy ^ 2 * t).contDiffOn.absolutelyContinuousOnInterval
  have a2 : ∀ j ∈ Finset.univ, AbsolutelyContinuousOnInterval (fun t ↦ (θ t j).1 ^ 2) 0 t := by
    intro j _
    simpa only [pow_two] using (h.ac_fst j ht).fun_mul (h.ac_fst j ht)
  have a3 : AbsolutelyContinuousOnInterval (fun t ↦ (1 / (p : ℝ)) * ∑ j, (θ t j).1 ^ 2) 0 t :=
    (ac_sum Finset.univ a2).const_mul _
  have hac : AbsolutelyContinuousOnInterval
      (fun t ↦ Cy ^ 2 * t - (1 / p) * ∑ j, (θ t j).1 ^ 2) 0 t := a1.sub a3
  have := ac_le_of_deriv_nonneg ht hac (by
    filter_upwards [h.ode_fst] with τ h1 hτ
    have b1 : ∀ j ∈ Finset.univ, HasDerivAt (fun τ ↦ (θ τ j).1 ^ 2) (((2 : ℕ) : ℝ) *
        (θ τ j).1 ^ (2 - 1) * (1 / Fintype.card ι *
          ∑ i, residual x y (θ τ) i * relu ⟪(θ τ j).2, x i⟫_ℝ)) τ :=
      fun j _ ↦ (h1 hτ.1 j).fun_pow 2
    have h2 := (HasDerivAt.fun_sum b1).const_mul (1 / (p : ℝ))
    have b2 : HasDerivAt (fun t : ℝ ↦ Cy ^ 2 * t) (Cy ^ 2 * 1) τ := (hasDerivAt_id τ).const_mul _
    refine ⟨_, b2.fun_sub h2, ?_⟩
    have e : 1 / (p : ℝ) * ∑ j, ((2 : ℕ) : ℝ) * (θ τ j).1 ^ (2 - 1) * (1 / Fintype.card ι *
        ∑ i, residual x y (θ τ) i * relu ⟪(θ τ j).2, x i⟫_ℝ) =
        2 / Fintype.card ι * ∑ i, residual x y (θ τ) i * (y i - residual x y (θ τ) i) := by
      have e1 : ∀ i, y i - residual x y (θ τ) i =
          (1 / p) * ∑ j, (θ τ j).1 * relu ⟪(θ τ j).2, x i⟫_ℝ := fun i ↦ by simp [residual, network]
      simp_rw [e1, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by norm_num; ring
    rw [e]
    have h3 : ∑ i, residual x y (θ τ) i * (y i - residual x y (θ τ) i) ≤ ∑ _i : ι, Cy ^ 2 / 4 := by
      gcongr with i
      have := sq_le_sq' (abs_le.1 (hy i)).1 (abs_le.1 (hy i)).2
      nlinarith [sq_nonneg (residual x y (θ τ) i - y i / 2)]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h3
    have h4 : 2 / (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (Cy ^ 2 / 4)) ≤ Cy ^ 2 / 2 := by
      rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hn | hn
      · rw [hn]; norm_num; positivity
      · apply le_of_eq; field_simp; norm_num; ring
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / (Fintype.card ι : ℝ))
    nlinarith [sq_nonneg Cy])
  simp only [mul_zero, zero_sub] at this
  linarith

/-- Item (ii) of the paper's proof, with a quantitative level `v`: some correctly initialized neuron
stays active on example `i`. -/
theorem exists_active (h0 : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|) (i : ι) (hyi : y i ≠ 0) {η v T : ℝ}
    (hη : interaction x * √(2 * Fintype.card ι * loss x y (θ 0)) ≤ (1 - η) * |y i| * ‖x i‖ ^ 2)
    (hv : 0 < v) (hT : 0 ≤ T) (hinit : ∃ j, 0 < (θ 0 j).1 * y i ∧ v ≤ ⟪(θ 0 j).2, x i⟫_ℝ)
    (hA : ∀ t ∈ Icc 0 T, (1 / p) * (∑ j, |(θ t j).1|) * v ≤ η * |y i|) :
    ∃ j, 0 < (θ 0 j).1 * y i ∧ v ≤ ⟪(θ T j).2, x i⟫_ℝ := by
  by_contra hno
  push Not at hno
  have hsign : ∀ j t, 0 ≤ t → SignType.sign ((θ t j).1 * y i) = SignType.sign ((θ 0 j).1 * y i) := by
    intro j t ht; rw [sign_mul, sign_mul, h.sign_eq j (h0 j) ht]
  have hcont : ∀ j, ContinuousOn (fun t ↦ ⟪(θ t j).2, x i⟫_ℝ) (Icc 0 T) := fun j ↦ by
    have := (h.ac_inner j (x i) hT).continuousOn; rwa [uIcc_of_le hT] at this
  set S : Set ℝ := ⋃ j ∈ {j | 0 < (θ 0 j).1 * y i}, Icc 0 T ∩ (fun t ↦ ⟪(θ t j).2, x i⟫_ℝ) ⁻¹' Ici v
  have hS : IsCompact S := (Set.toFinite _).isCompact_biUnion fun j _ ↦
    isCompact_Icc.of_isClosed_subset ((hcont j).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) inter_subset_left
  have hne : S.Nonempty := by
    obtain ⟨j, h1, h2⟩ := hinit
    exact ⟨0, mem_biUnion (x := j) h1 ⟨⟨le_rfl, hT⟩, h2⟩⟩
  have hm := hS.sSup_mem hne
  set t₀ := sSup S
  obtain ⟨j, hj, hj1, hj2⟩ := mem_iUnion₂.1 hm
  have hj : 0 < (θ 0 j).1 * y i := hj
  have hj2 : v ≤ ⟪(θ t₀ j).2, x i⟫_ℝ := hj2
  have hlater : ∀ t ∈ Ioc t₀ T, ∀ k, 0 < (θ 0 k).1 * y i → ⟪(θ t k).2, x i⟫_ℝ < v := by
    intro t ht k hk
    by_contra hge
    exact absurd (le_csSup hS.bddAbove (mem_biUnion (x := k) hk
      ⟨⟨hj1.1.trans ht.1.le, ht.2⟩, not_lt.1 hge⟩)) (not_le.2 ht.1)
  have hac := (h.ac_inner j (x i) hT).mono (c := t₀) (d := T) (by
    rw [uIcc_of_le hT, uIcc_of_le hj1.2]; exact Icc_subset_Icc_left hj1.1)
  refine absurd (ac_ge_of_pos hj1.2 hac (hv.trans_le hj2) ?_) (not_le.2 ((hno j hj).trans_le hj2))
  filter_upwards [h.ode_inner] with t h1 ht hpos
  have ht0 : 0 < t := hj1.1.trans_lt ht.1
  refine ⟨_, h1 ht0 j (x i), ?_⟩
  set r := residual x y (θ t)
  -- the network output on `xᵢ` is a small multiple of `yᵢ`
  have hout : y i * (y i - r i) ≤ η * y i ^ 2 := by
    have e : y i - r i = (1 / p) * ∑ k, (θ t k).1 * relu ⟪(θ t k).2, x i⟫_ℝ := by
      simp [r, residual, network]
    have h2 : ∑ k, (θ t k).1 * y i * relu ⟪(θ t k).2, x i⟫_ℝ ≤ ∑ k, |(θ t k).1| * |y i| * v := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rcases le_or_gt ((θ t k).1 * y i) 0 with hk | hk
      · exact (mul_nonpos_of_nonpos_of_nonneg hk (relu_nonneg _)).trans (by positivity)
      · rw [← abs_mul, abs_of_pos hk]
        gcongr
        have h3 : 0 < (θ 0 k).1 * y i := by
          rw [← sign_eq_one_iff, ← hsign k t ht0.le, sign_eq_one_iff]; exact hk
        exact max_le hv.le (hlater t (Ioo_subset_Ioc_self ht) k h3).le
    have h3 := hA t ⟨ht0.le, ht.2.le⟩
    calc _ = (1 / p) * ∑ k, (θ t k).1 * y i * relu ⟪(θ t k).2, x i⟫_ℝ := by
          rw [e, mul_left_comm, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (1 / p) * ∑ k, |(θ t k).1| * |y i| * v := by gcongr
      _ = |y i| * ((1 / p) * (∑ k, |(θ t k).1|) * v) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ |y i| * (η * |y i|) := by gcongr
      _ = _ := by rw [← sq_abs (y i)]; ring
  have hs := h.slope t ht0.le
  have hG := abs_inner_sub_le x (fun k ↦ r k * s t j k) i
  have hB : √(∑ k, (r k * s t j k) ^ 2) ≤ √(2 * Fintype.card ι * loss x y (θ 0)) := by
    apply Real.sqrt_le_sqrt
    calc _ ≤ ∑ k, r k ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hs j k).1 (hs j k).2.1)
      _ = _ := sum_residual_sq _
      _ ≤ _ := by gcongr; exact h.loss_antitone le_rfl ht0.le
  set G := ⟪∑ k, (r k * s t j k) • x k, x i⟫_ℝ
  have hG' : ∑ k, r k * s t j k * ⟪x k, x i⟫_ℝ = G := by simp [G, sum_inner, inner_smul_left]
  rw [hG']
  simp only [(hs j i).2.2.1 hpos, mul_one] at hG
  have hG2 : |G - r i * ‖x i‖ ^ 2| ≤ (1 - η) * |y i| * ‖x i‖ ^ 2 :=
    hG.trans ((mul_le_mul_of_nonneg_left hB (interaction_nonneg x)).trans hη)
  have hyG : 0 ≤ y i * G := by
    have h5 : |y i * (G - r i * ‖x i‖ ^ 2)| ≤ |y i| * ((1 - η) * |y i| * ‖x i‖ ^ 2) := by
      rw [abs_mul]; gcongr
    have h6 := (abs_le.1 h5).1
    have h7 : |y i| * ((1 - η) * |y i| * ‖x i‖ ^ 2) = (1 - η) * y i ^ 2 * ‖x i‖ ^ 2 := by
      rw [← sq_abs (y i)]; ring
    rw [h7] at h6
    nlinarith [mul_le_mul_of_nonneg_right hout (sq_nonneg ‖x i‖)]
  have hay : 0 < (θ t j).1 * y i := by
    rw [← sign_eq_one_iff, hsign j t ht0.le, sign_eq_one_iff]; exact hj
  have h8 : 0 ≤ (θ t j).1 * G := by
    have h9 : 0 ≤ (θ t j).1 * G * y i ^ 2 := by nlinarith [mul_nonneg hay.le hyG]
    exact nonneg_of_mul_nonneg_left h9 (by positivity)
  rw [div_mul_eq_mul_div]
  positivity

end Dynamics

/-- **Theorem 1**, deterministic part. -/
theorem converges_of_good [Nonempty ι] (hp : 0 < p) (hd : DataBounds x y cx Cx cy Cy)
    (hl : LowCorrelation x cx cy Cy) {θ₀ : Params p d} (h0 : ∀ j, ‖(θ₀ j).2‖ ≤ |(θ₀ j).1|)
    (hgood : WellInitialized x y θ₀) (hL0 : loss x y θ₀ ≤ 2 * Cy ^ 2) :
    ConvergesAtRate x y (6 / 5 * (cx ^ 2 / Cx) * cy) θ₀ := by
  rintro θ s h rfl
  obtain ⟨i₀⟩ := id ‹Nonempty ι›
  have hcx := hd.cx_pos
  have hcy := hd.cy_pos
  have hCx : 0 < Cx := hcx.trans_le ((hd.le_norm i₀).trans (hd.norm_le i₀))
  have hCy : 0 < Cy := hcy.trans_le ((hd.le_abs i₀).trans (hd.abs_le i₀))
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hyne : ∀ i, y i ≠ 0 := fun i hi ↦ by
    have := hd.le_abs i; rw [hi, abs_zero] at this; linarith
  have hnorm : ∀ t, 0 ≤ t → ∀ j, ‖(θ t j).2‖ ≤ |(θ t j).1| := fun t ht j ↦ h.norm_le_abs j (h0 j) ht
  have hrate : ∀ t, 0 ≤ t → loss x y (θ t) ≠ 0 → ∀ σ, IsReluSlope x (θ t) σ →
      6 / 5 * (cx ^ 2 / Cx) * cy / Fintype.card ι * ⨅ i, |1 - residual x y (θ t) i / y i| ≤
        curvature x y (θ t) σ := fun t ht hL σ hσ ↦ curvature_ge hd hl (hnorm t ht) hσ hL
  -- the margin left by Assumption 2
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η, 0 < η ∧ η < 1 ∧
      interaction x * √(2 * Fintype.card ι * loss x y (θ 0)) ≤ (1 - η) * cy * cx ^ 2 := by
    have h1 : √(2 * Fintype.card ι * loss x y (θ 0)) ≤ 2 * √(Fintype.card ι) * Cy := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hn.le]
      nlinarith
    have h2 : interaction x * (2 * √(Fintype.card ι) * Cy) < cy * cx ^ 2 := by
      have := mul_lt_mul_of_pos_right hl (by positivity : 0 < 2 * √(Fintype.card ι : ℝ) * Cy)
      refine this.trans_eq ?_
      field_simp
    have h3 := (mul_le_mul_of_nonneg_left h1 (interaction_nonneg x)).trans_lt h2
    have h4 : 0 ≤ interaction x * √(2 * Fintype.card ι * loss x y (θ 0)) :=
      mul_nonneg (interaction_nonneg x) (Real.sqrt_nonneg _)
    set B := interaction x * √(2 * Fintype.card ι * loss x y (θ 0))
    have h5 : 0 < cy * cx ^ 2 := by positivity
    have h6 : B / (cy * cx ^ 2) < 1 := (div_lt_one h5).2 h3
    have h7 : 0 ≤ B / (cy * cx ^ 2) := by positivity
    refine ⟨(1 - B / (cy * cx ^ 2)) / 2, by linarith, by linarith, ?_⟩
    have h8 : B = B / (cy * cx ^ 2) * (cy * cx ^ 2) := by field_simp
    nlinarith
  -- the loss tends to zero
  have hlim : Tendsto (fun t ↦ loss x y (θ t)) atTop (𝓝 0) := by
    rcases eq_or_ne (loss x y (θ 0)) 0 with hz | hz
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact le_antisymm (loss_nonneg _) (hz ▸ h.loss_antitone le_rfl ht)
    choose J hJ1 hJ2 using hgood
    obtain ⟨v₀, hv₀, hv₀'⟩ : ∃ v₀ > 0, ∀ i, v₀ ≤ ⟪(θ 0 (J i)).2, x i⟫_ℝ := by
      obtain ⟨i, hi⟩ := Finite.exists_min fun i ↦ ⟪(θ 0 (J i)).2, x i⟫_ℝ
      exact ⟨_, hJ1 i, hi⟩
    set α := 1 + (1 / p) * ∑ j, (θ 0 j).1 ^ 2 with hα
    have hα1 : 1 ≤ α := by
      have : 0 ≤ (1 / (p : ℝ)) * ∑ j, (θ 0 j).1 ^ 2 := by positivity
      linarith
    set β := Cy ^ 2
    have hβ : 0 < β := by positivity
    set c := min v₀ (η * cy)
    have hc : 0 < c := lt_min hv₀ (by positivity)
    have hact : ∀ T, 0 ≤ T → ∀ i, ∃ j, c / √(α + β * T) ≤ ⟪(θ T j).2, x i⟫_ℝ := by
      intro T hT i
      have hq : 1 ≤ α + β * T := by nlinarith [mul_nonneg hβ.le hT]
      have hq1 : 1 ≤ √(α + β * T) := Real.one_le_sqrt.2 hq
      obtain ⟨j, -, hj⟩ := exists_active h h0 i (hyne i) (η := η) (v := c / √(α + β * T)) (T := T)
        (hη.trans (by
          have : 0 < 1 - η := by linarith
          gcongr
          · exact hd.le_abs i
          · exact hd.le_norm i))
        (by positivity) hT
        ⟨J i, hJ2 i, ((div_le_self hc.le hq1).trans (min_le_left _ _)).trans (hv₀' i)⟩ (by
          intro t ht
          have h1 := mean_sq_le h hd.abs_le ht.1
          have h2 : ((1 / p) * ∑ j, |(θ t j).1|) ^ 2 ≤ (1 / p) * ∑ j, (θ t j).1 ^ 2 := by
            have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ |(θ t j).1|)
            simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at this
            rw [mul_pow]
            calc _ ≤ (1 / (p : ℝ)) ^ 2 * (p * ∑ j, (θ t j).1 ^ 2) := by gcongr
              _ = _ := by field_simp
          have h3 : (1 / p) * ∑ j, |(θ t j).1| ≤ √(α + β * T) := by
            apply Real.le_sqrt_of_sq_le
            have := mul_le_mul_of_nonneg_left ht.2 hβ.le
            linarith
          calc _ ≤ √(α + β * T) * (c / √(α + β * T)) := by gcongr
            _ = c := by field_simp
            _ ≤ η * cy := min_le_right _ _
            _ ≤ _ := by gcongr; exact hd.le_abs i)
      exact ⟨j, hj⟩
    set κ := 2 / Fintype.card ι * (3 / 5 * cx ^ 2) * ((1 / p) * (c / Cx) ^ 2) with hκ
    have hκ0 : 0 < κ := by positivity
    have hμ : ∀ t, 0 ≤ t → κ / (α + β * t) ≤ curvature x y (θ t) (s t) := by
      intro t ht
      have hq : 0 < α + β * t := by nlinarith [mul_nonneg hβ.le ht]
      have hLt := h.loss_pos hz ht
      have h1 := le_energy (y := y) (h.slope t ht) hcx.le hd.le_norm
        (m := (1 / p) * ((c / Cx) ^ 2 / (α + β * t))) (by positivity) (by
          intro i
          obtain ⟨j, hj⟩ := hact t ht i
          have hpos : 0 < ⟪(θ t j).2, x i⟫_ℝ := lt_of_lt_of_le (by positivity) hj
          gcongr
          refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ (θ t j).1 ^ 2 * s t j i ^ 2)
            (fun k _ ↦ by positivity) (Finset.mem_univ j))
          rw [(h.slope t ht j i).2.2.1 hpos, one_pow, mul_one, ← sq_abs (θ t j).1]
          have h2 : c / √(α + β * t) / Cx ≤ |(θ t j).1| := by
            rw [div_le_iff₀ hCx]
            refine hj.trans ((real_inner_le_norm _ _).trans ?_)
            gcongr
            · exact hnorm t ht j
            · exact hd.norm_le i
          calc _ = (c / √(α + β * t) / Cx) ^ 2 := by
                rw [div_pow, div_pow, div_pow, Real.sq_sqrt hq.le]; field_simp
            _ ≤ _ := by gcongr)
      rw [curvature_eq, le_div_iff₀ hLt]
      refine le_trans ?_ h1
      have h4 := interaction_le hd hl i₀
      have h5 : 3 / 5 * cx ^ 2 ≤ cx ^ 2 - interaction x := by linarith
      calc _ = 2 / (Fintype.card ι : ℝ) * (3 / 5 * cx ^ 2) *
            ((1 / p) * ((c / Cx) ^ 2 / (α + β * t))) * loss x y (θ t) := by rw [hκ]; field_simp
        _ ≤ _ := by gcongr
    -- integrate
    have hint : ∀ t, 0 ≤ t → loss x y (θ t) ≤
        loss x y (θ 0) * Real.exp (-(κ / β * (Real.log (α + β * t) - Real.log α))) := by
      intro t ht
      have hd1 : ∀ τ ∈ uIcc 0 t, HasDerivAt (fun τ ↦ κ / β * Real.log (α + β * τ))
          (κ / (α + β * τ)) τ := by
        intro τ hτ
        rw [uIcc_of_le ht] at hτ
        have hq : 0 < α + β * τ := by nlinarith [mul_nonneg hβ.le hτ.1]
        have := ((((hasDerivAt_id τ).const_mul β).const_add α).log hq.ne').const_mul (κ / β)
        refine this.congr_deriv ?_
        simp only [mul_one, id_eq]
        field_simp
      have hii : IntervalIntegrable (fun τ ↦ κ / (α + β * τ)) volume 0 t := by
        apply ContinuousOn.intervalIntegrable
        intro τ hτ
        rw [uIcc_of_le ht] at hτ
        have hq : α + β * τ ≠ 0 := by nlinarith [mul_nonneg hβ.le hτ.1]
        have h1 : ContinuousAt (fun τ : ℝ ↦ α + β * τ) τ := by fun_prop
        exact (continuousAt_const.div h1 hq).continuousWithinAt
      have h1 := intervalIntegral.integral_mono_on ht hii (h.log_loss hz ht).1
        fun u hu ↦ hμ u hu.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hii, (h.log_loss hz ht).2] at h1
      rw [← Real.log_le_log_iff (h.loss_pos hz ht) (mul_pos (h.loss_pos hz le_rfl) (Real.exp_pos _)),
        Real.log_mul (h.loss_pos hz le_rfl).ne' (Real.exp_pos _).ne', Real.log_exp]
      simp only [mul_zero, add_zero] at h1
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun t ↦ loss_nonneg _)
      ((eventually_ge_atTop 0).mono hint)
    have h1 : Tendsto (fun t ↦ κ / β * (Real.log (α + β * t) - Real.log α)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) (tendsto_atTop_add_const_right _ _
        (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _
          (tendsto_id.const_mul_atTop hβ))))
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (loss x y (θ 0))
    simpa using h2
  refine ⟨hlim, fun hz c hc ↦ ?_, hrate⟩
  -- the average curvature
  obtain ⟨c₁, hc1, hc2⟩ := exists_between hc
  set C := 6 / 5 * (cx ^ 2 / Cx) * cy
  have hC : 0 < C := by positivity
  have hres : ∀ i, Tendsto (fun t ↦ residual x y (θ t) i) atTop (𝓝 0) := by
    intro i
    have h1 : Tendsto (fun t ↦ √(2 * Fintype.card ι * loss x y (θ t))) atTop (𝓝 0) := by
      have := (hlim.const_mul (2 * (Fintype.card ι : ℝ))).sqrt
      simpa using this
    exact squeeze_zero_norm (fun t ↦ Real.abs_le_sqrt (residual_sq_le _ i)) h1
  have hev : ∀ᶠ t in atTop, c₁ ≤ curvature x y (θ t) (s t) := by
    have h1 : ∀ i, ∀ᶠ t in atTop, c₁ / (C / Fintype.card ι) < |1 - residual x y (θ t) i / y i| := by
      intro i
      have h2 : Tendsto (fun t ↦ |1 - residual x y (θ t) i / y i|) atTop (𝓝 1) := by
        have := (((hres i).div_const (y i)).const_sub 1).abs
        simpa using this
      exact h2.eventually_const_lt ((div_lt_one (by positivity)).2 hc2)
    filter_upwards [eventually_all.2 h1, eventually_ge_atTop 0] with t h2 ht
    refine le_trans ?_ (hrate t ht (h.loss_pos hz ht).ne' _ (h.slope t ht))
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact le_ciInf fun i ↦ (h2 i).le
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 0))
  have ht1 : 0 ≤ t₁ := (ht₁ t₁ le_rfl).2
  have hlb : Tendsto (fun t : ℝ ↦ c₁ * (1 - t₁ / t)) atTop (𝓝 c₁) := by
    have := ((tendsto_const_nhds (x := t₁)).div_atTop tendsto_id).const_sub 1 |>.const_mul c₁
    simpa using this
  filter_upwards [hlb.eventually_const_lt hc1, eventually_ge_atTop t₁, eventually_gt_atTop 0]
    with t h1 h2 h3
  refine h1.le.trans ?_
  have i1 := (h.log_loss hz ht1).1
  have i2 := (h.log_loss hz h3.le).1
  have i3 := i1.symm.trans i2
  have h4 : 0 ≤ ∫ u in (0 : ℝ)..t₁, curvature x y (θ u) (s u) :=
    intervalIntegral.integral_nonneg ht1 fun u hu ↦ div_nonneg (energy_nonneg _ _) (loss_nonneg _)
  have h5 : c₁ * (t - t₁) ≤ ∫ u in t₁..t, curvature x y (θ u) (s u) := by
    have := intervalIntegral.integral_mono_on h2 intervalIntegrable_const i3
      fun u hu ↦ (ht₁ u hu.1).1
    simpa [mul_comm] using this
  rw [averageCurvature, ← intervalIntegral.integral_add_adjacent_intervals i1 i3, mul_add]
  calc _ = 1 / t * (c₁ * (t - t₁)) := by field_simp
    _ ≤ 1 / t * ∫ u in t₁..t, curvature x y (θ u) (s u) := by gcongr
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

end ShallowRelu
