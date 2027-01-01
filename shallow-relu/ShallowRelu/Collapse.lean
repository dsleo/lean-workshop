import ShallowRelu.Extinction

/-! # Proposition 3: collapse of the second layer -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

section Flip
variable {ι : Type*} [Fintype ι] {p d : ℕ} {x : ι → Vec d} {y : ι → ℝ}

/-- Change the signs of all outputs. -/
def flip (θ : Params p d) : Params p d := fun j ↦ (-(θ j).1, (θ j).2)

theorem residual_flip (θ : Params p d) (i : ι) :
    residual x (fun i ↦ -y i) (flip θ) i = -residual x y θ i := by
  simp [residual, network, flip]; ring

theorem loss_flip (θ : Params p d) : loss x (fun i ↦ -y i) (flip θ) = loss x y θ := by
  simp [loss, residual_flip]

theorem velocity_flip (θ : Params p d) (s : Fin p → ι → ℝ) (j : Fin p) :
    velocity x (fun i ↦ -y i) (flip θ) s j =
      (-(velocity x y θ s j).1, (velocity x y θ s j).2) := by
  ext1
  · simp only [velocity, residual_flip]
    simp [flip]
  · simp only [velocity, residual_flip]
    simp only [flip, neg_mul, neg_smul, Finset.sum_neg_distrib, smul_neg, neg_div, neg_neg]

theorem IsGradientFlow.flip {θ : ℝ → Params p d} {s : ℝ → Fin p → ι → ℝ}
    (h : IsGradientFlow x y θ s) :
    IsGradientFlow x (fun i ↦ -y i) (fun t ↦ ShallowRelu.flip (θ t)) s := by
  refine ⟨fun j T hT ↦ ?_, h.slope, ?_⟩
  · have hl : LipschitzWith 1 fun q : ℝ × Vec d ↦ (-q.1, q.2) :=
      (LipschitzWith.prod_fst.neg.prodMk LipschitzWith.prod_snd).weaken (by simp)
    exact hl.comp_absolutelyContinuousOnInterval (h.ac j T hT)
  · filter_upwards [h.ode] with t h1 ht j
    rw [velocity_flip]
    have e1 : HasDerivAt (fun τ ↦ (θ τ j).1) (velocity x y (θ t) (s t) j).1 t := (h1 ht j).fst
    have e2 : HasDerivAt (fun τ ↦ (θ τ j).2) (velocity x y (θ t) (s t) j).2 t := (h1 ht j).snd
    exact HasDerivAt.prodMk e1.fun_neg e2

end Flip

/-- The two inputs of Proposition 3. -/
noncomputable abbrev basisInput (i : Fin 2) : Vec 2 := EuclideanSpace.single i 1

theorem basisInput_norm (i : Fin 2) : ‖basisInput i‖ = 1 := by simp

theorem basisInput_orth : OrthogonalInputs basisInput := fun i k h ↦ by
  simp [EuclideanSpace.inner_single_left, h]

set_option maxHeartbeats 4000000 in
theorem collapse_core (w₀ : Fin 2 → Vec 2) {m M lam : ℝ} (hm : 0 < m)
    (hw : ∀ j i, m ≤ w₀ j i ∧ w₀ j i ≤ M) (hl : 0 < lam) (hlm : lam < m / M) :
    ∃ δ > 0, ∃ Y > 0, ∀ (y : Fin 2 → ℝ) (θ : ℝ → Params 2 2) (s : ℝ → Fin 2 → Fin 2 → ℝ),
      y 1 = -(lam * y 0) → Y ≤ y 0 → IsGradientFlow basisInput y θ s →
      NoReactivation basisInput θ → (∀ j, (θ 0 j).2 = w₀ j ∧ |(θ 0 j).1| ≤ δ) →
      ∃ T, 0 ≤ T ∧ ∀ j, ⟪(θ T j).2, basisInput 1⟫_ℝ ≤ 0 := by
  have hmM : m ≤ M := (hw 0 0).1.trans (hw 0 0).2
  have hM : 0 < M := hm.trans_le hmM
  have hl1 : lam < 1 := hlm.trans_le ((div_le_one hM).2 hmM)
  set γ := m - lam * M
  have hγ : 0 < γ := by rw [lt_div_iff₀ hM] at hlm; simp only [γ]; linarith
  have hγm : γ ≤ m := by have : 0 < lam * M := by positivity
                         simp only [γ]; linarith
  set c := γ / 4
  have hc : 0 < c := by positivity
  set ζ := γ / 8
  have hζ : 0 < ζ := by positivity
  set η := min (γ / (8 * M)) (lam / 2)
  have hη : 0 < η := by positivity
  have hη1 : η * M ≤ γ / 8 := by
    calc η * M ≤ γ / (8 * M) * M := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  have hη2 : η ≤ lam / 2 := min_le_right _ _
  set K := 1 + 8 * (M + 1) / (lam * c)
  have hK : 0 < K := by positivity
  have hK2 : M + 1 ≤ lam * c * K ^ 2 / 8 := by
    have h1 : K ≤ K ^ 2 := le_self_pow₀ (by simp only [K]; linarith [(by positivity :
      0 < 8 * (M + 1) / (lam * c))]) two_ne_zero
    have h2 : 8 * (M + 1) ≤ lam * c * K := by
      have : lam * c * K = lam * c + 8 * (M + 1) := by simp only [K]; field_simp
      have : 0 < lam * c := by positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam * c)]
  set B := (1 + 2 * M ^ 2) * Real.exp (4 * K)
  have hB : 0 < B := by positivity
  set δ := min 1 (min ζ 1 / (2 * K))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδK : δ * K ≤ min ζ 1 / 2 := by
    calc δ * K ≤ min ζ 1 / (2 * K) * K := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hδK1 : δ * K < ζ := by linarith [min_le_left ζ 1]
  have hδK2 : 2 * (δ * K) ≤ 1 := by linarith [min_le_right ζ 1]
  refine ⟨δ, hδ, B / η, by positivity, fun y θ s hy1 hY h hr h0 ↦ ?_⟩
  set z := y 0
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hY
  have hBz : B ≤ η * z := by rw [div_le_iff₀ hη] at hY; linarith
  set u : Fin 2 → Fin 2 → ℝ → ℝ := fun j i t ↦ ⟪(θ t j).2, basisInput i⟫_ℝ
  have hu0 : ∀ j i, m ≤ u j i 0 ∧ u j i 0 ≤ M := by
    intro j i
    simp only [u, (h0 j).1]
    simpa [EuclideanSpace.inner_single_right] using hw j i
  have hT0 : 0 ≤ K / z := by positivity
  have hres : ∀ t i, residual basisInput y (θ t) i = y i - network (θ t) (basisInput i) :=
    fun _ _ ↦ rfl
  -- consequences of the region
  have hregion : ∀ τ ∈ Icc 0 (K / z), (∀ t ∈ Ico 0 τ, (∀ i, |network (θ t) (basisInput i)| ≤ η * z) ∧
      ∀ j, m - ζ ≤ u j 0 t ∧ u j 1 t ≤ M + ζ) → ∀ j, ∀ t ∈ Icc 0 τ, -δ + c * z * t ≤ (θ t j).1 := by
    intro τ hτ hreg j t ht
    have a1 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ c * z * t) 0 t :=
      (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ c * z * t).contDiffOn.absolutelyContinuousOnInterval
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ (θ t j).1 - c * z * t) 0 t :=
      (h.ac_fst j ht.1).sub a1
    have h1 := ac_le_of_deriv_nonneg ht.1 hac (by
      filter_upwards [h.ode_fst] with v h1 hv
      have b2 : HasDerivAt (fun t : ℝ ↦ c * z * t) (c * z * 1) v := (hasDerivAt_id v).const_mul _
      refine ⟨_, (h1 hv.1 j).fun_sub b2, ?_⟩
      obtain ⟨g1, g2⟩ := hreg v ⟨hv.1.le, hv.2.trans_le ht.2⟩
      have k0 := abs_le.1 (g1 0)
      have k1 := abs_le.1 (g1 1)
      rw [Fin.sum_univ_two, hres, hres, hy1, Fintype.card_fin]
      have r0 : m - ζ ≤ relu (u j 0 v) := (g2 j).1.trans (le_relu _)
      have r1 : relu (u j 1 v) ≤ M + ζ := max_le (by positivity) (g2 j).2
      have r1' := relu_nonneg (u j 1 v)
      have hmζ : 0 < m - ζ := by simp only [ζ]; linarith
      have hη3 : η ≤ 1 / 2 := by linarith
      have e0 : (1 - η) * z * (m - ζ) ≤ (z - network (θ v) (basisInput 0)) * relu (u j 0 v) := by
        have : (1 - η) * z ≤ z - network (θ v) (basisInput 0) := by linarith
        have h5 : 0 ≤ (1 - η) * z := mul_nonneg (by linarith) hz.le
        gcongr
        exact h5.trans this
      have e1 : -((lam + η) * z * (M + ζ)) ≤
          (-(lam * z) - network (θ v) (basisInput 1)) * relu (u j 1 v) := by
        have h5 : lam * z + network (θ v) (basisInput 1) ≤ (lam + η) * z := by linarith
        have h6 : (lam * z + network (θ v) (basisInput 1)) * relu (u j 1 v) ≤
            (lam + η) * z * (M + ζ) :=
          (mul_le_mul_of_nonneg_right h5 r1').trans (by gcongr)
        linarith
      have e2 : 2 * (c * z) ≤ (1 - η) * z * (m - ζ) - (lam + η) * z * (M + ζ) := by
        have : 2 * c ≤ (1 - η) * (m - ζ) - (lam + η) * (M + ζ) := by
          have : η * m ≤ η * M := by gcongr
          simp only [c, ζ, γ] at *
          nlinarith
        nlinarith
      simp only [u] at e0 e1
      push_cast
      linarith)
    simp only [mul_zero, sub_zero] at h1
    have := (abs_le.1 (h0 j).2).1
    linarith
  -- growth of the parameters
  have hgrow : ∀ τ ∈ Icc 0 (K / z), (∀ t ∈ Ico 0 τ, ∀ i, |network (θ t) (basisInput i)| ≤ η * z) →
      ∀ j, (θ τ j).1 ^ 2 + ‖(θ τ j).2‖ ^ 2 ≤ B := by
    intro τ hτ hreg j
    set e := (θ 0 j).1 ^ 2 - ‖(θ 0 j).2‖ ^ 2
    have hbal : ∀ t, 0 ≤ t → 2 * (θ t j).1 ^ 2 - e = (θ t j).1 ^ 2 + ‖(θ t j).2‖ ^ 2 := fun t ht ↦ by
      have := h.balance j ht; simp only [e]; linarith
    have a1 : AbsolutelyContinuousOnInterval (fun t ↦ -(2 * (θ t j).1 ^ 2)) 0 τ := by
      simpa only [pow_two] using (((h.ac_fst j hτ.1).fun_mul (h.ac_fst j hτ.1)).const_mul 2).fun_neg
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ -(2 * (θ t j).1 ^ 2) + e) 0 τ :=
      a1.add (ac_const _ _ _)
    have h1 := ac_exp_le (f := fun t ↦ -(2 * (θ t j).1 ^ 2) + e) (c := 4 * z) hτ.1 hac (by
      filter_upwards [h.ode_fst] with v h1 hv
      refine ⟨_, ((((h1 hv.1 j).fun_pow 2).const_mul 2).fun_neg.add_const e), ?_⟩
      have hR : ∀ i, |residual basisInput y (θ v) i| ≤ 2 * z := by
        intro i
        have g1 := abs_le.1 (hreg v ⟨hv.1.le, hv.2⟩ i)
        have : η * z ≤ z / 2 := by nlinarith
        have : 0 < lam * z := by positivity
        have : lam * z ≤ z := by nlinarith
        rw [hres, abs_le]
        fin_cases i
        · simp only [Fin.zero_eta] at g1 ⊢; constructor <;> linarith
        · simp only [Fin.mk_one, hy1] at g1 ⊢; constructor <;> linarith
      have hre : ∀ i, relu ⟪(θ v j).2, basisInput i⟫_ℝ ≤ ‖(θ v j).2‖ := fun i ↦
        (relu_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (by rw [basisInput_norm, mul_one]))
      set S := ∑ i, residual basisInput y (θ v) i * relu ⟪(θ v j).2, basisInput i⟫_ℝ
      have hS : |S| ≤ 4 * z * ‖(θ v j).2‖ := by
        calc |S| ≤ ∑ _i : Fin 2, 2 * z * ‖(θ v j).2‖ := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
              exact mul_le_mul (hR i) (hre i) (relu_nonneg _) (by positivity)
          _ = _ := by rw [Fin.sum_univ_two]; ring
      have hb := hbal v hv.1.le
      have h3 : (θ v j).1 * S ≤ 2 * z * ((θ v j).1 ^ 2 + ‖(θ v j).2‖ ^ 2) := by
        calc _ ≤ |(θ v j).1| * |S| := (le_abs_self _).trans (abs_mul _ _).le
          _ ≤ |(θ v j).1| * (4 * z * ‖(θ v j).2‖) := by gcongr
          _ ≤ _ := by
              have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq |(θ v j).1| ‖(θ v j).2‖) hz.le
              rw [sq_abs] at this
              linarith
      rw [Fintype.card_fin]
      norm_num
      nlinarith)
    rw [sub_zero] at h1
    have h2 := hbal τ hτ.1
    have h3 : 2 * (θ 0 j).1 ^ 2 - e ≤ 1 + 2 * M ^ 2 := by
      rw [hbal 0 le_rfl, (h0 j).1]
      have e1 : (θ 0 j).1 ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ((h0 j).2.trans hδ1)
      have e2 : ‖w₀ j‖ ^ 2 ≤ 2 * M ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have : ∀ i, ‖w₀ j i‖ ^ 2 ≤ M ^ 2 := fun i ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          exact pow_le_pow_left₀ (hm.le.trans (hw j i).1) (hw j i).2 2
        linarith [this 0, this 1]
      linarith
    have h4 : Real.exp (4 * z * τ) ≤ Real.exp (4 * K) := by
      apply Real.exp_le_exp.2
      have := hτ.2; rw [le_div_iff₀ hz] at this; linarith
    rw [← h2]
    have h5 : 0 ≤ 2 * (θ 0 j).1 ^ 2 - e := by rw [hbal 0 le_rfl]; positivity
    calc 2 * (θ τ j).1 ^ 2 - e ≤ (2 * (θ 0 j).1 ^ 2 - e) * Real.exp (4 * z * τ) := by linarith
      _ ≤ (1 + 2 * M ^ 2) * Real.exp (4 * K) := mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)
  -- the region is never left before `K / z`
  have hall : ∀ t ∈ Icc 0 (K / z), (∀ i, |network (θ t) (basisInput i)| ≤ η * z) ∧
      ∀ j, m - ζ ≤ u j 0 t ∧ u j 1 t ≤ M + ζ := by
    set f : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → ℝ → ℝ := Sum.elim
      (fun i t ↦ |network (θ t) (basisInput i)| / (η * z))
      (Sum.elim (fun j t ↦ (m - u j 0 t) / ζ) (fun j t ↦ (u j 1 t - M) / ζ))
    have hf : ∀ t, (∀ q, f q t ≤ 1) → (∀ i, |network (θ t) (basisInput i)| ≤ η * z) ∧
        ∀ j, m - ζ ≤ u j 0 t ∧ u j 1 t ≤ M + ζ := by
      intro t hq
      refine ⟨fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
      · have := hq (.inl i); simp only [f, Sum.elim_inl] at this
        rwa [div_le_one (by positivity)] at this
      · have := hq (.inr (.inl j)); simp only [f, Sum.elim_inl, Sum.elim_inr] at this
        rw [div_le_one hζ] at this; linarith
      · have := hq (.inr (.inr j)); simp only [f, Sum.elim_inr] at this
        rw [div_le_one hζ] at this; linarith
    have cu : ∀ j i, ContinuousOn (u j i) (Icc 0 (K / z)) := fun j i ↦ by
      have := (h.ac_inner j (basisInput i) hT0).continuousOn
      rwa [uIcc_of_le hT0] at this
    have cn : ∀ i, ContinuousOn (fun t ↦ network (θ t) (basisInput i)) (Icc 0 (K / z)) := fun i ↦ by
      have := (h.ac_residual i hT0).continuousOn
      rw [uIcc_of_le hT0] at this
      have h2 := (continuousOn_const (c := y i)).sub this
      refine h2.congr fun t _ ↦ ?_
      simp [hres]
    have key := bootstrap (f := f) (c := 1) (T := K / z) (by
      rintro (i | j | j)
      · exact (cn i).abs.div_const _
      · exact (continuousOn_const.sub (cu j 0)).div_const _
      · exact ((cu j 1).sub continuousOn_const).div_const _) (by
      intro τ hτ hq
      have hreg := fun t ht ↦ hf t (hq t ht)
      have ha := hregion τ hτ hreg
      have hg := hgrow τ hτ fun t ht ↦ (hreg t ht).1
      have hτK : z * τ ≤ K := by have := hτ.2; rw [le_div_iff₀ hz] at this; linarith
      have hode := h.ode_orth basisInput_orth
      rintro (i | j | j)
      · simp only [f, Sum.elim_inl]
        rw [div_lt_one (by positivity)]
        refine lt_of_lt_of_le ?_ hBz
        rw [network, abs_mul, Fin.sum_univ_two]
        have h2 : ∀ j, |(θ τ j).1 * relu ⟪(θ τ j).2, basisInput i⟫_ℝ| ≤ B / 2 := by
          intro j
          rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
          have h3 : relu ⟪(θ τ j).2, basisInput i⟫_ℝ ≤ ‖(θ τ j).2‖ :=
            (relu_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
              (by rw [basisInput_norm, mul_one]))
          have h4 := two_mul_le_add_sq |(θ τ j).1| ‖(θ τ j).2‖
          rw [sq_abs] at h4
          have h5 : |(θ τ j).1| * relu ⟪(θ τ j).2, basisInput i⟫_ℝ ≤
            |(θ τ j).1| * ‖(θ τ j).2‖ := by gcongr
          linarith [hg j]
        have h3 := abs_add_le ((θ τ 0).1 * relu ⟪(θ τ 0).2, basisInput i⟫_ℝ)
          ((θ τ 1).1 * relu ⟪(θ τ 1).2, basisInput i⟫_ℝ)
        have h4 : |1 / ((2 : ℕ) : ℝ)| = 1 / 2 := by norm_num
        rw [h4]
        linarith [h2 0, h2 1]
      · simp only [f, Sum.elim_inl, Sum.elim_inr]
        rw [div_lt_one hζ]
        have a1 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ δ * z * t) 0 τ :=
          (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ δ * z * t).contDiffOn.absolutelyContinuousOnInterval
        have hac : AbsolutelyContinuousOnInterval (fun t ↦ u j 0 t + δ * z * t) 0 τ :=
          (h.ac_inner j (basisInput 0) hτ.1).add a1
        have h1 := ac_le_of_deriv_nonneg hτ.1 hac (by
          filter_upwards [hode] with v h1 hv
          have b2 : HasDerivAt (fun t : ℝ ↦ δ * z * t) (δ * z * 1) v := (hasDerivAt_id v).const_mul _
          refine ⟨_, (h1 hv.1 j 0).fun_add b2, ?_⟩
          have g1 := abs_le.1 ((hreg v ⟨hv.1.le, hv.2⟩).1 0)
          have g2 := ha j v ⟨hv.1.le, hv.2.le⟩
          obtain ⟨s0, s1, -⟩ := h.slope v hv.1.le j 0
          have hηz : η * z ≤ z := by nlinarith
          have g3 : 0 ≤ c * z * v := by have := hv.1; positivity
          rw [hres, basisInput_norm, Fintype.card_fin]
          set r := y 0 - network (θ v) (basisInput 0) with hrdef
          have r0 : 0 ≤ r := by linarith
          have r1 : r ≤ 2 * z := by linarith
          have h3 : 0 ≤ r * s v j 0 := mul_nonneg r0 s0
          have h4 : r * s v j 0 ≤ 2 * z := by nlinarith
          have h5 : -(δ * (2 * z)) ≤ (θ v j).1 * (r * s v j 0) := by
            have : -δ * (r * s v j 0) ≤ (θ v j).1 * (r * s v j 0) := by gcongr; linarith
            have : δ * (r * s v j 0) ≤ δ * (2 * z) := by gcongr
            linarith
          push_cast; norm_num
          linarith)
        simp only [mul_zero, add_zero] at h1
        have h2 : δ * z * τ ≤ δ * K := by rw [mul_assoc]; gcongr
        linarith [(hu0 j 0).1]
      · simp only [f, Sum.elim_inr]
        rw [div_lt_one hζ]
        have a1 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ δ * z * t) 0 τ :=
          (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ δ * z * t).contDiffOn.absolutelyContinuousOnInterval
        have hac : AbsolutelyContinuousOnInterval (fun t ↦ δ * z * t - u j 1 t) 0 τ :=
          a1.sub (h.ac_inner j (basisInput 1) hτ.1)
        have h1 := ac_le_of_deriv_nonneg hτ.1 hac (by
          filter_upwards [hode] with v h1 hv
          have b2 : HasDerivAt (fun t : ℝ ↦ δ * z * t) (δ * z * 1) v := (hasDerivAt_id v).const_mul _
          refine ⟨_, b2.fun_sub (h1 hv.1 j 1), ?_⟩
          have g1 := abs_le.1 ((hreg v ⟨hv.1.le, hv.2⟩).1 1)
          have g2 := ha j v ⟨hv.1.le, hv.2.le⟩
          obtain ⟨s0, s1, -⟩ := h.slope v hv.1.le j 1
          have hηz : η * z ≤ lam * z / 2 := by nlinarith
          have hlz : lam * z ≤ z := by nlinarith
          have hlz0 : 0 < lam * z := by positivity
          have g3 : 0 ≤ c * z * v := by have := hv.1; positivity
          rw [hres, basisInput_norm, Fintype.card_fin, hy1]
          set r := -(lam * z) - network (θ v) (basisInput 1) with hrdef
          have r0 : 0 ≤ -r := by linarith
          have r1 : -r ≤ 2 * z := by linarith
          have h3 : 0 ≤ -r * s v j 1 := mul_nonneg r0 s0
          have h4 : -r * s v j 1 ≤ 2 * z := by nlinarith
          have h5 : -(δ * (2 * z)) ≤ (θ v j).1 * (-r * s v j 1) := by
            have : -δ * (-r * s v j 1) ≤ (θ v j).1 * (-r * s v j 1) := by gcongr; linarith
            have : δ * (-r * s v j 1) ≤ δ * (2 * z) := by gcongr
            linarith
          push_cast; norm_num
          linarith)
        simp only [mul_zero, zero_sub] at h1
        have h2 : δ * z * τ ≤ δ * K := by rw [mul_assoc]; gcongr
        linarith [(hu0 j 1).2])
    exact fun t ht ↦ hf t fun q ↦ (key t ht q).le
  -- extinction
  refine ⟨K / z, hT0, fun j ↦ ?_⟩
  by_contra hpos
  rw [not_le] at hpos
  have halive : ∀ t ∈ Icc 0 (K / z), 0 < u j 1 t := by
    intro t ht
    by_contra hle
    exact absurd (hr j 1 t (K / z) ht.1 ht.2 (not_lt.1 hle)) (not_le.2 hpos)
  have ha := hregion (K / z) ⟨hT0, le_rfl⟩ (fun t ht ↦ hall t ⟨ht.1, ht.2.le⟩) j
  set g : ℝ → ℝ := fun t ↦ 2 * δ * z * t - lam * c * z ^ 2 / 8 * t ^ 2
  have a1 : AbsolutelyContinuousOnInterval g 0 (K / z) :=
    (by simp only [g]; fun_prop : ContDiff ℝ 1 g).contDiffOn.absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ g t - u j 1 t) 0 (K / z) :=
    a1.sub (h.ac_inner j (basisInput 1) hT0)
  have h1 := ac_le_of_deriv_nonneg hT0 hac (by
    filter_upwards [h.ode_orth basisInput_orth] with v h1 hv
    have b2 : HasDerivAt g (2 * δ * z * 1 - lam * c * z ^ 2 / 8 * (((2 : ℕ) : ℝ) * v ^ (2 - 1) * 1)) v :=
      ((hasDerivAt_id v).const_mul _).fun_sub (((hasDerivAt_id v).fun_pow 2).const_mul _)
    refine ⟨_, b2.fun_sub (h1 hv.1 j 1), ?_⟩
    have hvI : v ∈ Icc 0 (K / z) := ⟨hv.1.le, hv.2.le⟩
    have g1 := abs_le.1 ((hall v hvI).1 1)
    have g2 := ha v hvI
    have hs1 := (h.slope v hv.1.le j 1).2.2.1 (halive v hvI)
    have hηz : η * z ≤ lam * z / 2 := by nlinarith
    have hlz : lam * z ≤ z := by nlinarith
    have hlz0 : 0 < lam * z := by positivity
    have hv0 := hv.1
    rw [hres, basisInput_norm, Fintype.card_fin, hy1, hs1]
    set r := -(lam * z) - network (θ v) (basisInput 1) with hrdef
    have r0 : lam * z / 2 ≤ -r := by linarith
    have r1 : -r ≤ 2 * z := by linarith
    -- `a (-r) ≥ (λ z / 2) (a + δ) - 2 δ z`
    have h5 : lam * z / 2 * ((θ v j).1 + δ) - 2 * δ * z ≤ (θ v j).1 * -r := by
      have e1 : 0 ≤ (θ v j).1 + δ := by
        have : 0 ≤ c * z * v := by positivity
        linarith
      have e2 : lam * z / 2 * ((θ v j).1 + δ) ≤ -r * ((θ v j).1 + δ) := by gcongr
      have e3 : δ * -r ≤ δ * (2 * z) := by gcongr
      linarith
    have h6 : lam * z / 2 * (c * z * v) ≤ lam * z / 2 * ((θ v j).1 + δ) := by gcongr; linarith
    have hδz : 0 < δ * z := by positivity
    push_cast; norm_num
    nlinarith)
  have e1 : g (K / z) = 2 * (δ * K) - lam * c * K ^ 2 / 8 := by simp only [g]; field_simp
  have e2 : g 0 = 0 := by simp [g]
  simp only [e1, e2] at h1
  have := (hu0 j 1).2
  have := halive (K / z) ⟨hT0, le_rfl⟩
  linarith

theorem proposition3 : Proposition3 := by
  intro w₀ m M lam hm hw hl hlm
  obtain ⟨δ, hδ, Y, hY, hcore⟩ := collapse_core w₀ hm hw hl hlm
  refine ⟨δ, hδ, Y, hY, fun y θ s hy hlam hYy h hr h0 ↦ ?_⟩
  have hdead : ∃ T, 0 ≤ T ∧ ∀ j, ⟪(θ T j).2, basisInput 1⟫_ℝ ≤ 0 := by
    have hy0 : y 0 ≠ 0 := fun h0 ↦ by simp [h0] at hy
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · have hy1 : 0 < y 1 := by nlinarith
      rw [abs_div, abs_of_neg hneg, abs_of_pos hy1, div_eq_iff (by linarith)] at hlam
      exact hcore (fun i ↦ -y i) (fun t ↦ flip (θ t)) s (by rw [hlam])
        (by rwa [abs_of_neg hneg] at hYy) h.flip hr
        (fun j ↦ ⟨(h0 j).1, by simpa [flip] using (h0 j).2⟩)
    · have hy1 : y 1 < 0 := by nlinarith
      rw [abs_div, abs_of_pos hpos, abs_of_neg hy1, div_eq_iff (by linarith)] at hlam
      exact hcore y θ s (by linarith) (by rwa [abs_of_pos hpos] at hYy) h hr h0
  obtain ⟨T, hT, hd⟩ := hdead
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 : residual basisInput y (θ t) 1 = y 1 := by
    have : ∀ j, relu ⟪(θ t j).2, basisInput 1⟫_ℝ = 0 := fun j ↦
      relu_of_nonpos (hr j 1 T t hT ht (hd j))
    simp [residual, network, this]
  rw [loss, Fin.sum_univ_two, h1, Fintype.card_fin]
  have := sq_nonneg (residual basisInput y (θ t) 0)
  push_cast
  linarith

end ShallowRelu
