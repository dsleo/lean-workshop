import ShallowRelu.ClassRate
import ShallowRelu.Typical

/-! # From the network to the flow of a class, at the end of the extinction phase -/

open MeasureTheory Filter Topology Set
open scoped Classical InnerProductSpace

namespace ShallowRelu
variable {n p d : ℕ} {x : Fin n → Vec d} {y : Fin n → ℝ} {θ : ℝ → Params p d} {s : ℝ → Fin p → Fin n → ℝ}

/-- The examples with labels of sign `σ`. -/
noncomputable def cls (y : Fin n → ℝ) (σ : ℝ) : Finset (Fin n) := {i | 0 < σ * y i}

/-- The examples of sign `σ` on which a neuron `q` of the same sign is active. -/
noncomputable def act (x : Fin n → Vec d) (y : Fin n → ℝ) (σ : ℝ) (q : ℝ × Vec d) : Finset (Fin n) :=
  {i | 0 < σ * y i ∧ 0 < σ * q.1 ∧ 0 < ⟪q.2, x i⟫_ℝ}

namespace IsGradientFlow
variable (h : IsGradientFlow x y θ s)
include h

theorem classFlow (hr : NoReactivation x θ) (ho : OrthogonalInputs x) (hx : ∀ i, ‖x i‖ = 1) (hn : 0 < n)
    (hp : 0 < p) (hy : ∀ i, y i ≠ 0) (ha : ∀ j, (θ 0 j).1 ≠ 0) (hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|)
    {T : ℝ} (hT : 0 ≤ T) (hext : ∀ j i, (θ 0 j).1 * y i < 0 → ⟪(θ T j).2, x i⟫_ℝ ≤ 0)
    {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ClassFlow n p (cls y σ) (fun j ↦ act x y σ (θ 0 j)) (fun i ↦ σ * y i) (fun j t ↦ σ * (θ t j).1)
      (fun j i t ↦ relu ⟪(θ t j).2, x i⟫_ℝ) (fun i t ↦ σ * residual x y (θ t) i) T := by
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the other pairs are inactive
  have zero : ∀ j i t, T ≤ t → (0 < σ * y i ∨ 0 < σ * (θ 0 j).1) → i ∉ act x y σ (θ 0 j) →
      relu ⟪(θ t j).2, x i⟫_ℝ = 0 := by
    intro j i t ht hor hi
    apply relu_of_nonpos
    by_cases h1 : 0 < ⟪(θ 0 j).2, x i⟫_ℝ
    · refine hr j i T t hT ht (hext j i ?_)
      have h2 : ¬ (0 < σ * y i ∧ 0 < σ * (θ 0 j).1) := fun h2 ↦ hi (by simp [act, h2.1, h2.2, h1])
      have e : (θ 0 j).1 * y i = (σ * y i) * (σ * (θ 0 j).1) := by
        linear_combination (-(θ 0 j).1 * y i) * hσ
      rw [e]
      rcases hor with h3 | h3
      · exact mul_neg_of_pos_of_neg h3 ((not_lt.1 fun h4 ↦ h2 ⟨h3, h4⟩).lt_of_ne (mul_ne_zero hσ0 (ha j)))
      · exact mul_neg_of_neg_of_pos ((not_lt.1 fun h4 ↦ h2 ⟨h4, h3⟩).lt_of_ne (mul_ne_zero hσ0 (hy i))) h3
    · exact hr j i 0 t le_rfl (hT.trans ht) (not_lt.1 h1)
  have pos : ∀ t, 0 ≤ t → ∀ j, 0 < σ * (θ 0 j).1 → 0 < σ * (θ t j).1 := by
    intro t ht j h1
    have h2 := h.sign_eq j (hb j) ht
    have h3 : SignType.sign (σ * (θ t j).1) = SignType.sign (σ * (θ 0 j).1) := by
      rw [sign_mul, sign_mul, h2]
    rw [sign_pos h1] at h3
    exact sign_eq_one_iff.1 h3
  have sgnj : ∀ j, (act x y σ (θ 0 j)).Nonempty → 0 < σ * (θ 0 j).1 := by
    rintro j ⟨i, hi⟩
    simp only [act, Finset.mem_filter] at hi
    exact hi.2.2.1
  refine ⟨hn', by exact_mod_cast hp, hT, ?_, fun j i hi ↦ ?_, fun i hi ↦ ?_, fun t ht i hi ↦ ?_,
    fun j T hT ↦ (h.ac_fst j hT).const_mul σ, fun j i T hT ↦ h.ac_relu j (x i) hT,
    fun i T hT ↦ (h.ac_residual i hT).const_mul σ, ?_, ?_,
    fun t ht j hj ↦ pos t (hT.trans ht) j (sgnj j hj), fun t _ j i ↦ relu_nonneg _, fun t ht j hj ↦ ?_⟩
  · have := Finset.card_le_univ (cls y σ)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  · simp only [act, Finset.mem_filter] at hi
    simp [cls, hi.2.1]
  · simpa [cls] using hi
  · have hi' : 0 < σ * y i := by simpa [cls] using hi
    rw [residual, network, Finset.sum_filter, mul_sub]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1
    · ring
    · rw [zero j i t ht (Or.inl hi') h1]; ring
  · filter_upwards [h.ode_fst] with t h1 ht j hj
    refine ((h1 (hT.trans_lt ht) j).const_mul σ).congr_deriv ?_
    rw [Fintype.card_fin, mul_left_comm, Finset.mul_sum]
    congr 1
    symm
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).trans
      (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [zero j i t ht.le (Or.inr (sgnj j hj)) hi, mul_zero]
  · have h1 : ∀ᵐ t, ∀ N : ℕ, t ∈ Ioo (0 : ℝ) N → _ := ae_all_iff.2 fun N ↦ h.ode_relu ho N.cast_nonneg
    filter_upwards [h1] with t h1 ht j i _
    obtain ⟨N, hN⟩ := exists_nat_gt t
    refine (h1 N ⟨hT.trans_lt ht, hN⟩ j i).congr_deriv ?_
    have e : (0 < relu ⟪(θ t j).2, x i⟫_ℝ) = (0 < ⟪(θ t j).2, x i⟫_ℝ) := by simp [relu]
    simp only [e, paperSlope, Fintype.card_fin, hx i]
    linear_combination (-(θ t j).1 / n * residual x y (θ t) i *
      (if 0 < ⟪(θ t j).2, x i⟫_ℝ then 1 else 0)) * hσ
  · have h1 := bessel ho (Cx := 1) (fun i ↦ (hx i).le) (θ t j).2
    have h2 := h.norm_le_abs j (hb j) (hT.trans ht)
    calc _ ≤ ∑ i, relu ⟪(θ t j).2, x i⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ i, ⟪(θ t j).2, x i⟫_ℝ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs ⟪(θ t j).2, x i⟫_ℝ]
          exact pow_le_pow_left₀ (relu_nonneg _) (relu_le_abs _) 2
      _ ≤ ‖(θ t j).2‖ ^ 2 := by simpa using h1
      _ ≤ |(θ t j).1| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = _ := by rw [sq_abs, mul_pow, hσ, one_mul]

/-- During the extinction phase the weights hardly move. -/
theorem weights_at (ho : OrthogonalInputs x) (hx : ∀ i, ‖x i‖ = 1) (hn : 0 < n)
    (hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1|) {T R M : ℝ} (hT : 0 ≤ T) (hR0 : 0 ≤ R)
    (hR : ∀ t ∈ Icc 0 T, ∀ i, |residual x y (θ t) i| ≤ R) (hM : ∀ j i, relu ⟪(θ 0 j).2, x i⟫_ℝ ≤ M)
    (h1 : 2 * R / √n * T ≤ 1) (j : Fin p) :
    (∀ i, relu ⟪(θ T j).2, x i⟫_ℝ ≤ M + 2 * |(θ 0 j).1| / n * R * T) ∧
      |(θ T j).1 - (θ 0 j).1| ≤ R * (M + 2 * |(θ 0 j).1| / n * R * T) * T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : ∀ t ∈ Icc 0 T, |(θ t j).1| ≤ 2 * |(θ 0 j).1| := by
    intro t ht
    have h4 := h.fst_sq_le ho zero_le_one (fun i ↦ (hx i).le) j (hb j) ht.1
      (fun u hu ↦ hR u ⟨hu.1, hu.2.le.trans ht.2⟩)
    rw [Fintype.card_fin] at h4
    have h5 : Real.exp (2 * (R * 1 / √n) * t) ≤ 4 := by
      calc _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.2
            refine le_trans ?_ h1
            calc _ = 2 * R / √n * t := by ring
              _ ≤ _ := by gcongr; exact ht.2
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [sq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (θ 0 j).1]
  set v := 2 * |(θ 0 j).1| / n * R
  have hv : 0 ≤ v := by positivity
  have lin : ∀ (c τ : ℝ), AbsolutelyContinuousOnInterval (fun t : ℝ ↦ c * t) 0 τ := fun c τ ↦
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ c * t).contDiffOn.absolutelyContinuousOnInterval
  have dlin : ∀ c t : ℝ, HasDerivAt (fun t : ℝ ↦ c * t) (c * 1) t := fun c t ↦ (hasDerivAt_id t).const_mul c
  have hu : ∀ τ ∈ Icc 0 T, ∀ i, relu ⟪(θ τ j).2, x i⟫_ℝ ≤ M + v * T := by
    intro τ hτ i
    have h4 := ac_le_of_deriv_nonneg hτ.1 ((lin v τ).sub (h.ac_relu j (x i) hτ.1)) (by
      filter_upwards [h.ode_relu ho hτ.1] with t h2 ht
      have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hτ.2⟩
      refine ⟨_, (dlin v t).fun_sub (h2 ht j i), ?_⟩
      rw [mul_one, sub_nonneg]
      refine (le_abs_self _).trans ?_
      have hσ := paperSlope_isReluSlope (x := x) (θ t) j i
      rw [hx i, one_pow, mul_one, Fintype.card_fin, abs_mul, abs_mul, abs_div, abs_of_pos hn',
        abs_of_nonneg hσ.1]
      calc _ ≤ 2 * |(θ 0 j).1| / n * R * 1 := by
            gcongr
            · exact hσ.1
            · exact ha t ht'
            · exact hR t ht' i
            · exact hσ.2.1
        _ = v := mul_one _)
    simp only [Pi.sub_apply, mul_zero, zero_sub] at h4
    have h5 : v * τ ≤ v * T := by gcongr; exact hτ.2
    linarith [hM j i]
  refine ⟨hu T ⟨hT, le_rfl⟩, ?_⟩
  set c := R * (M + v * T)
  have hd : ∀ᵐ t, t ∈ Ioo 0 T → ∃ a', HasDerivAt (fun τ ↦ (θ τ j).1) a' t ∧ |a'| ≤ c := by
    filter_upwards [h.ode_fst] with t h2 ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    refine ⟨_, h2 ht.1 j, ?_⟩
    rw [Fintype.card_fin, abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ)), one_div,
      inv_mul_le_iff₀ hn']
    calc _ ≤ ∑ _i : Fin n, c := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
            exact mul_le_mul (hR t ht' i) (hu t ht' i) (relu_nonneg _) hR0)
      _ = _ := by simp
  have k1 := ac_le_of_deriv_nonneg hT ((lin c T).sub (h.ac_fst j hT)) (by
    filter_upwards [hd] with t h2 ht
    obtain ⟨a', h3, h4⟩ := h2 ht
    exact ⟨_, (dlin c t).fun_sub h3, by linarith [le_abs_self a']⟩)
  have k2 := ac_le_of_deriv_nonneg hT ((lin c T).add (h.ac_fst j hT)) (by
    filter_upwards [hd] with t h2 ht
    obtain ⟨a', h3, h4⟩ := h2 ht
    exact ⟨_, (dlin c t).fun_add h3, by linarith [neg_abs_le a']⟩)
  simp only [Pi.add_apply, Pi.sub_apply, mul_zero] at k1 k2
  rw [abs_le]
  constructor <;> linarith

end IsGradientFlow
end ShallowRelu
