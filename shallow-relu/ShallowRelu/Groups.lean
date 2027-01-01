import ShallowRelu.Extinction
import ShallowRelu.Riccati

/-! # Group initialization: explicit dynamics and Proposition 2 -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

variable {p k d : ℕ} {x : Fin p × Fin k → Vec d} {y : Fin p × Fin k → ℝ} {sgn : Fin p → ℝ}
  {θ : ℝ → Params p d} {s : ℝ → Fin p → Fin p × Fin k → ℝ}

theorem GroupInit.orthogonal {θ₀ : Params p d} (hg : GroupInit x y sgn θ₀) : OrthogonalInputs x :=
  fun _ _ h ↦ hg.orthonormal.2 h

theorem GroupInit.norm_eq {θ₀ : Params p d} (hg : GroupInit x y sgn θ₀) (i : Fin p × Fin k) :
    ‖x i‖ = 1 := hg.orthonormal.1 i

/-- `√k ‖Dⱼ‖`. -/
noncomputable def groupNorm (y : Fin p × Fin k → ℝ) (j : Fin p) : ℝ := √(∑ i, y (j, i) ^ 2)

theorem groupNorm_eq (hk : 0 < k) (j : Fin p) : groupNorm y j = √k * groupSize y j := by
  rw [groupNorm, groupSize, ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp

section Dynamics
variable (h : IsGradientFlow x y θ s) (hr : NoReactivation x θ) (hg : GroupInit x y sgn (θ 0))
include h hr hg

theorem relu_other {j q : Fin p} (hq : q ≠ j) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    relu ⟪(θ t j).2, x (q, i)⟫_ℝ = 0 :=
  relu_of_nonpos (hr j (q, i) 0 t le_rfl ht (hg.other j q i hq))

theorem sum_relu_eq (f : Fin p × Fin k → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) (j : Fin p) {t : ℝ}
    (ht : 0 ≤ t) : ∑ i, f i (relu ⟪(θ t j).2, x i⟫_ℝ) =
      ∑ i, f (j, i) (relu ⟪(θ t j).2, x (j, i)⟫_ℝ) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · intro q _ hq
    exact Finset.sum_eq_zero fun i _ ↦ by rw [relu_other h hr hg hq i ht, hf]
  · simp

theorem network_group (j : Fin p) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    network (θ t) (x (j, i)) = (θ t j).1 * relu ⟪(θ t j).2, x (j, i)⟫_ℝ / p := by
  rw [network, Finset.sum_eq_single j]
  · ring
  · intro q _ hq; rw [relu_other h hr hg hq.symm i ht, mul_zero]
  · simp

/-- `aⱼ² = ‖wⱼ‖₊²` at all times. -/
theorem fst_sq_eq (j : Fin p) {t : ℝ} (ht : 0 ≤ t) :
    (θ t j).1 ^ 2 = ∑ i, relu ⟪(θ t j).2, x (j, i)⟫_ℝ ^ 2 := by
  have h1 := h.sq_sub_sum_relu hg.orthogonal
    (fun i ↦ norm_ne_zero_iff.1 (by rw [hg.norm_eq]; exact one_ne_zero)) j ht
  simp only [hg.norm_eq, one_pow, div_one] at h1
  have h2 : (θ 0 j).1 ^ 2 = ∑ i, relu ⟪(θ 0 j).2, x i⟫_ℝ ^ 2 := by
    have h3 : sgn j ^ 2 = 1 := by rcases hg.sign j with h4 | h4 <;> rw [h4] <;> norm_num
    rw [hg.amplitude, mul_pow, h3, one_mul, normPlus, Real.sq_sqrt (by positivity)]
  rw [h2, sub_self, sub_eq_zero] at h1
  rw [h1]
  exact sum_relu_eq h hr hg (fun _ z ↦ z ^ 2) (by simp) j ht

theorem ode_fst_group (j : Fin p) : ∀ᵐ t, 0 < t → HasDerivAt (fun τ ↦ (θ τ j).1)
    (1 / (p * k : ℕ) * ∑ i, residual x y (θ t) (j, i) * relu ⟪(θ t j).2, x (j, i)⟫_ℝ) t := by
  filter_upwards [h.ode_fst] with t h1 ht
  refine (h1 ht j).congr_deriv ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    sum_relu_eq h hr hg (fun i z ↦ residual x y (θ t) i * z) (by simp) j ht.le]

/-- The sign of `aⱼ` is constant. -/
theorem sgn_mul_pos (hk : 0 < k) (j : Fin p) {t : ℝ} (ht : 0 ≤ t) : 0 < sgn j * (θ t j).1 := by
  have hv : ∀ t, 0 ≤ t → ∀ i, |relu ⟪(θ t j).2, x (j, i)⟫_ℝ| ≤ |(θ t j).1| := by
    intro t ht i
    rw [← sq_le_sq, fst_sq_eq h hr hg j ht]
    exact Finset.single_le_sum (f := fun i ↦ relu ⟪(θ t j).2, x (j, i)⟫_ℝ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i)
  set R := √(2 * Fintype.card (Fin p × Fin k) * loss x y (θ 0))
  have h1 := sign_const (f := fun t ↦ (θ t j).1) (C := 1 / (p * k : ℕ) * ∑ _i : Fin k, R)
    (fun T hT ↦ h.ac_fst j hT) (by
      filter_upwards [ode_fst_group h hr hg j] with t h1 ht
      refine ⟨_, h1 ht, ?_⟩
      rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc, Finset.sum_mul]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul ?_ (hv t ht.le i) (abs_nonneg _) (Real.sqrt_nonneg _)
      apply Real.abs_le_sqrt
      refine (residual_sq_le _ _).trans ?_
      gcongr
      exact h.loss_antitone le_rfl ht.le) ht
  have h2 : 0 < normPlus x (θ 0 j).2 := by
    apply Real.sqrt_pos.2
    have h3 := hg.own j ⟨0, hk⟩
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun i ↦ relu ⟪(θ 0 j).2, x i⟫_ℝ ^ 2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_univ (j, ⟨0, hk⟩)))
    rw [relu_of_pos h3.le]; positivity
  have h3 : sgn j * (θ 0 j).1 = normPlus x (θ 0 j).2 := by
    rw [hg.amplitude, ← mul_assoc]
    rcases hg.sign j with h4 | h4 <;> rw [h4] <;> ring
  rw [← sign_eq_one_iff, sign_mul, h1, ← sign_mul, h3, sign_eq_one_iff]
  exact h2

/-- Own examples stay active. -/
theorem own_pos (hk : 0 < k) (j : Fin p) (i : Fin k) {T : ℝ} (hT : 0 ≤ T) :
    0 < relu ⟪(θ T j).2, x (j, i)⟫_ℝ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h.ac_fst j hT).continuousOn.mono (by rw [uIcc_of_le hT]))
  have h1 := ac_exp_le (f := fun t ↦ relu ⟪(θ t j).2, x (j, i)⟫_ℝ)
    (c := -(1 / (p * k : ℕ) * (B ^ 2 / p))) hT (h.ac_relu j _ hT) (by
      filter_upwards [h.ode_relu hg.orthogonal hT] with t h1 ht
      refine ⟨_, h1 ht j (j, i), ?_⟩
      set v := relu ⟪(θ t j).2, x (j, i)⟫_ℝ
      set a := (θ t j).1
      have hv : 0 ≤ v := relu_nonneg _
      have hσ := paperSlope_isReluSlope (x := x) (θ t) j (j, i)
      set σ := paperSlope x (θ t) j (j, i)
      have ha : a ^ 2 ≤ B ^ 2 := by
        have := hB t ⟨ht.1.le, ht.2.le⟩
        rw [Real.norm_eq_abs] at this
        exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
      have hay : 0 ≤ a * y (j, i) := by
        have h2 := sgn_mul_pos h hr hg hk j ht.1.le
        have h3 := hg.label j i
        rcases hg.sign j with h4 | h4 <;> rw [h4] at h2 h3 <;> nlinarith
      rw [residual, network_group h hr hg j i ht.1.le, hg.norm_eq, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      have h5 : a ^ 2 / p * v * σ ≤ B ^ 2 / p * v := by
        calc _ ≤ a ^ 2 / p * v * 1 := by gcongr; exact hσ.2.1
          _ ≤ _ := by rw [mul_one]; gcongr
      have h6 : 0 ≤ a * y (j, i) * σ := mul_nonneg hay hσ.1
      calc -(1 / ((p * k : ℕ) : ℝ) * (B ^ 2 / p)) * v = 1 / ((p * k : ℕ) : ℝ) * (-(B ^ 2 / p * v)) := by
            ring
        _ ≤ 1 / ((p * k : ℕ) : ℝ) * (a * y (j, i) * σ - a ^ 2 / p * v * σ) := by gcongr; linarith
        _ = _ := by ring)
  refine lt_of_lt_of_le ?_ h1
  rw [relu_of_pos (hg.own j i).le]
  exact mul_pos (hg.own j i) (Real.exp_pos _)

/-- **Explicit solution** for the group initialization, with `ρ = p √k ‖Dⱼ‖` the limit of `aⱼ²`. -/
theorem group_solution (hp : 0 < p) (hk : 0 < k) (j : Fin p) : ∃ S₀ T₀ : ℝ,
    0 < S₀ ∧ 0 ≤ T₀ ∧ T₀ ≤ S₀ ∧ (S₀ + T₀) / 2 = normPlus x (θ 0 j).2 ∧ ∀ t, 0 ≤ t →
      (θ t j).1 ^ 2 = p * groupNorm y j * (ricNum S₀ T₀ (2 * (groupNorm y j / (p * k : ℕ)) * t) /
        ricDen (p * groupNorm y j) S₀ T₀ (2 * (groupNorm y j / (p * k : ℕ)) * t)) ∧
      groupLoss x y (θ t) j = groupSize y j ^ 2 / 2 *
        (1 - 2 * ((S₀ ^ 2 * Real.exp (2 * (groupNorm y j / (p * k : ℕ)) * t) -
            T₀ ^ 2 * Real.exp (-(2 * (groupNorm y j / (p * k : ℕ)) * t))) /
          ricDen (p * groupNorm y j) S₀ T₀ (2 * (groupNorm y j / (p * k : ℕ)) * t)) +
          (ricNum S₀ T₀ (2 * (groupNorm y j / (p * k : ℕ)) * t) /
            ricDen (p * groupNorm y j) S₀ T₀ (2 * (groupNorm y j / (p * k : ℕ)) * t)) ^ 2) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < (p * k : ℕ) := by exact_mod_cast Nat.mul_pos hp hk
  set D := groupNorm y j with hD
  have hy : ∀ i, y (j, i) ≠ 0 := fun i hi ↦ by
    have := hg.label j i; rw [hi, mul_zero] at this; exact lt_irrefl _ this
  have hD0 : 0 < D := by
    apply Real.sqrt_pos.2
    exact Finset.sum_pos (fun i _ ↦ by have := hy i; positivity) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hD2 : D ^ 2 = ∑ i, y (j, i) ^ 2 := Real.sq_sqrt (by positivity)
  have hs2 : sgn j * sgn j = 1 := by rcases hg.sign j with h4 | h4 <;> rw [h4] <;> norm_num
  set v : ℝ → Fin k → ℝ := fun t i ↦ relu ⟪(θ t j).2, x (j, i)⟫_ℝ
  set A : ℝ → ℝ := fun t ↦ sgn j * (θ t j).1
  set q : ℝ → ℝ := fun t ↦ sgn j / D * ∑ i, y (j, i) * v t i
  have hA2 : ∀ t, 0 ≤ t → A t ^ 2 = ∑ i, v t i ^ 2 := fun t ht ↦ by
    rw [← fst_sq_eq h hr hg j ht]; simp only [A]; rw [mul_pow, pow_two (sgn j), hs2, one_mul]
  have hA0 : ∀ t, 0 ≤ t → 0 < A t := fun t ht ↦ sgn_mul_pos h hr hg hk j ht
  have hq0 : ∀ t, 0 ≤ t → 0 ≤ q t := by
    intro t ht
    have : q t = 1 / D * ∑ i, sgn j * y (j, i) * v t i := by
      simp only [q]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hg.label j i).le (relu_nonneg _))
  have hqA : ∀ t, 0 ≤ t → q t ≤ A t := by
    intro t ht
    apply le_of_sq_le_sq _ (hA0 t ht).le
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ y (j, i)) (v t)
    rw [← hD2, ← hA2 t ht] at h1
    calc q t ^ 2 = (∑ i, y (j, i) * v t i) ^ 2 / D ^ 2 := by
          simp only [q]; rw [mul_pow, div_pow, pow_two (sgn j), hs2]; ring
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
  have hsum : ∀ t, ∑ i, y (j, i) * v t i = sgn j * D * q t := by
    intro t; simp only [q]
    calc _ = (sgn j * sgn j) * ∑ i, y (j, i) * v t i := by rw [hs2, one_mul]
      _ = _ := by field_simp
  have ha : ∀ t, (θ t j).1 = sgn j * A t := fun t ↦ by
    simp only [A]; rw [← mul_assoc, hs2, one_mul]
  refine ⟨A 0 + q 0, A 0 - q 0, by linarith [hA0 0 le_rfl, hq0 0 le_rfl], by linarith [hqA 0 le_rfl],
    by linarith [hq0 0 le_rfl], ?_, fun t ht ↦ ?_⟩
  · simp only [A]; rw [hg.amplitude, ← mul_assoc, hs2]; ring
  have acA : AbsolutelyContinuousOnInterval A 0 t := (h.ac_fst j ht).const_mul _
  have acv : ∀ i ∈ Finset.univ, AbsolutelyContinuousOnInterval (fun t ↦ y (j, i) * v t i) 0 t :=
    fun i _ ↦ (h.ac_relu j (x (j, i)) ht).const_mul _
  have acq : AbsolutelyContinuousOnInterval q 0 t := (ac_sum Finset.univ acv).const_mul _
  have acS : AbsolutelyContinuousOnInterval (fun t ↦ A t + q t) 0 t := acA.add acq
  have acT : AbsolutelyContinuousOnInterval (fun t ↦ A t - q t) 0 t := acA.sub acq
  have key := closed_form (S := fun t ↦ A t + q t) (T := fun t ↦ A t - q t)
    (g := D / (p * k : ℕ)) (m := (p * k : ℕ) * p) (by positivity) (by positivity) ht acS acT
    (by linarith [hA0 0 le_rfl, hq0 0 le_rfl]) (by
      filter_upwards [ode_fst_group h hr hg j, h.ode_relu hg.orthogonal ht] with τ h1 h2 hτ
      have dA : HasDerivAt A (1 / (p * k : ℕ) * (D * q τ - A τ ^ 3 / p)) τ := by
        refine ((h1 hτ.1).const_mul (sgn j)).congr_deriv ?_
        have e1 : ∑ i, residual x y (θ τ) (j, i) * relu ⟪(θ τ j).2, x (j, i)⟫_ℝ =
            ∑ i, y (j, i) * v τ i - (θ τ j).1 / p * ∑ i, v τ i ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [residual, network_group h hr hg j i hτ.1.le]; ring
        rw [e1, hsum, ← hA2 τ hτ.1.le, ha]
        calc _ = (sgn j * sgn j) * (1 / (p * k : ℕ) * (D * q τ - A τ ^ 3 / p)) := by ring
          _ = _ := by rw [hs2, one_mul]
      have dq : HasDerivAt q (1 / (p * k : ℕ) * (D * A τ - A τ ^ 2 * q τ / p)) τ := by
        have b1 : ∀ i ∈ Finset.univ, HasDerivAt (fun τ ↦ y (j, i) * v τ i) (y (j, i) *
            ((θ τ j).1 / (p * k : ℕ) * (y (j, i) - (θ τ j).1 * v τ i / p))) τ := by
          intro i _
          refine ((h2 hτ j (j, i)).const_mul (y (j, i))).congr_deriv ?_
          have hσ : paperSlope x (θ τ) j (j, i) = 1 := by
            have := own_pos h hr hg hk j i hτ.1.le
            have : 0 < ⟪(θ τ j).2, x (j, i)⟫_ℝ := by
              by_contra hle; rw [relu_of_nonpos (not_lt.1 hle)] at this; exact lt_irrefl _ this
            simp [paperSlope, this]
          rw [hσ, hg.norm_eq, residual, network_group h hr hg j i hτ.1.le, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
          ring
        refine ((HasDerivAt.fun_sum b1).const_mul (sgn j / D)).congr_deriv ?_
        have e1 : ∑ i, y (j, i) * ((θ τ j).1 / (p * k : ℕ) * (y (j, i) - (θ τ j).1 * v τ i / p)) =
            (θ τ j).1 / (p * k : ℕ) * (D ^ 2 - (θ τ j).1 / p * ∑ i, y (j, i) * v τ i) := by
          rw [hD2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [e1, hsum, ha]
        calc _ = (sgn j * sgn j) * (1 / (p * k : ℕ) *
              (D * A τ - (sgn j * sgn j) * (A τ ^ 2 * q τ) / p)) := by field_simp
          _ = _ := by rw [hs2, one_mul, one_mul]
      constructor
      · refine (dA.fun_add dq).congr_deriv ?_
        field_simp; ring
      · refine (dA.fun_sub dq).congr_deriv ?_
        field_simp; ring)
  have e0 : D / (p * k : ℕ) * ((p * k : ℕ) * p) = p * D := by field_simp
  rw [e0] at key
  have hx0 : 0 ≤ 2 * (D / (p * k : ℕ)) * t := by positivity
  have hden : 0 < ricDen (p * D) (A 0 + q 0) (A 0 - q 0) (2 * (D / (p * k : ℕ)) * t) :=
    lt_of_lt_of_le (by positivity) (four_mul_le_ricDen (by linarith [hA0 0 le_rfl, hq0 0 le_rfl])
      (by linarith [hqA 0 le_rfl]) hx0)
  obtain ⟨g1, g2⟩ := sq_eq_of_closed (by linarith [hA0 0 le_rfl, hq0 0 le_rfl]) hden key.1 key.2
  have f1 : (A t + q t + (A t - q t)) / 2 = A t := by ring
  have f2 : (A t + q t - (A t - q t)) / 2 = q t := by ring
  rw [f1] at g1 g2
  rw [f2] at g2
  constructor
  · rw [ha, mul_pow, pow_two (sgn j), hs2, one_mul, g1]
  set P := ((A 0 + q 0) ^ 2 * Real.exp (2 * (D / (p * k : ℕ)) * t) -
    (A 0 - q 0) ^ 2 * Real.exp (-(2 * (D / (p * k : ℕ)) * t))) /
      ricDen (p * D) (A 0 + q 0) (A 0 - q 0) (2 * (D / (p * k : ℕ)) * t)
  set Q := ricNum (A 0 + q 0) (A 0 - q 0) (2 * (D / (p * k : ℕ)) * t) /
      ricDen (p * D) (A 0 + q 0) (A 0 - q 0) (2 * (D / (p * k : ℕ)) * t)
  have hDk : groupSize y j ^ 2 = D ^ 2 / k := by
    rw [hD, groupNorm_eq hk, mul_pow, Real.sq_sqrt hk'.le]; field_simp
  rw [hDk, groupLoss]
  have e2 : ∑ i, residual x y (θ t) (j, i) ^ 2 =
      D ^ 2 - 2 * ((θ t j).1 / p) * ∑ i, y (j, i) * v t i + ((θ t j).1 / p) ^ 2 * ∑ i, v t i ^ 2 := by
    rw [hD2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [residual, network_group h hr hg j i ht]; ring
  rw [e2, hsum, ← hA2 t ht, ha]
  have e3 : D ^ 2 - 2 * (sgn j * A t / p) * (sgn j * D * q t) + (sgn j * A t / p) ^ 2 * A t ^ 2 =
      D ^ 2 - (sgn j * sgn j) * (2 * D / p * (A t * q t)) +
        (sgn j * sgn j) * (A t ^ 2 * A t ^ 2 / p ^ 2) := by ring
  rw [e3, hs2, g1, g2]
  field_simp

end Dynamics
end ShallowRelu
