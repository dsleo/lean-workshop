import ShallowRelu.Groups

/-! # Proposition 2 -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

variable {p k d : ℕ} {x : Fin p × Fin k → Vec d} {y : Fin p × Fin k → ℝ} {sgn : Fin p → ℝ}
  {θ : ℝ → Params p d} {s : ℝ → Fin p → Fin p × Fin k → ℝ}

theorem norm_sum_sq_orthonormal {ι : Type*} [Fintype ι] {x : ι → Vec d} (hx : Orthonormal ℝ x)
    (c : ι → ℝ) : ‖∑ i, c i • x i‖ ^ 2 = ∑ i, c i ^ 2 := by
  classical
  have h1 := abs_norm_sq_sub_le x c
  rw [interaction_eq_zero fun _ _ h ↦ hx.2 h, zero_mul] at h1
  have h2 := sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  simpa [hx.1] using h2

/-- The contribution of neuron `j` to the energy is comparable to `aⱼ²` times the loss of its group. -/
theorem velocity_group (h : IsGradientFlow x y θ s) (hr : NoReactivation x θ)
    (hg : GroupInit x y sgn (θ 0)) (hk : 0 < k) (j : Fin p) {t : ℝ} (ht : 0 ≤ t) :
    (θ t j).1 ^ 2 / (p * k : ℕ) ^ 2 * ∑ i, residual x y (θ t) (j, i) ^ 2 ≤
      (velocity x y (θ t) (paperSlope x (θ t)) j).1 ^ 2 +
        ‖(velocity x y (θ t) (paperSlope x (θ t)) j).2‖ ^ 2 ∧
    (velocity x y (θ t) (paperSlope x (θ t)) j).1 ^ 2 +
        ‖(velocity x y (θ t) (paperSlope x (θ t)) j).2‖ ^ 2 ≤
      2 * ((θ t j).1 ^ 2 / (p * k : ℕ) ^ 2 * ∑ i, residual x y (θ t) (j, i) ^ 2) := by
  set r := residual x y (θ t)
  have hcard : (Fintype.card (Fin p × Fin k) : ℝ) = (p * k : ℕ) := by simp
  have h1 : (velocity x y (θ t) (paperSlope x (θ t)) j).1 ^ 2 =
      1 / (p * k : ℕ) ^ 2 * (∑ i, r (j, i) * relu ⟪(θ t j).2, x (j, i)⟫_ℝ) ^ 2 := by
    simp only [velocity]
    rw [hcard, sum_relu_eq h hr hg (fun i z ↦ r i * z) (by simp) j ht]
    ring
  have h2 : ‖(velocity x y (θ t) (paperSlope x (θ t)) j).2‖ ^ 2 =
      (θ t j).1 ^ 2 / (p * k : ℕ) ^ 2 * ∑ i, r (j, i) ^ 2 := by
    simp only [velocity]
    rw [hcard, norm_smul, mul_pow, norm_sum_sq_orthonormal hg.orthonormal, Real.norm_eq_abs, sq_abs,
      div_pow, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h3 := own_pos h hr hg hk j i ht
      have : 0 < ⟪(θ t j).2, x (j, i)⟫_ℝ := by
        by_contra hle; rw [relu_of_nonpos (not_lt.1 hle)] at h3; exact lt_irrefl _ h3
      simp [paperSlope, this, r]
    · intro q _ hq
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : ¬ 0 < ⟪(θ t j).2, x (q, i)⟫_ℝ :=
        not_lt.2 (hr j (q, i) 0 t le_rfl ht (hg.other j q i hq))
      simp [paperSlope, this]
    · simp
  have h3 : 1 / ((p * k : ℕ) : ℝ) ^ 2 * (∑ i, r (j, i) * relu ⟪(θ t j).2, x (j, i)⟫_ℝ) ^ 2 ≤
      (θ t j).1 ^ 2 / (p * k : ℕ) ^ 2 * ∑ i, r (j, i) ^ 2 := by
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ r (j, i))
      (fun i ↦ relu ⟪(θ t j).2, x (j, i)⟫_ℝ)
    rw [← fst_sq_eq h hr hg j ht] at h4
    calc _ ≤ 1 / ((p * k : ℕ) : ℝ) ^ 2 * ((∑ i, r (j, i) ^ 2) * (θ t j).1 ^ 2) := by gcongr
      _ = _ := by ring
  rw [h1, h2]
  constructor
  · have : 0 ≤ 1 / ((p * k : ℕ) : ℝ) ^ 2 * (∑ i, r (j, i) * relu ⟪(θ t j).2, x (j, i)⟫_ℝ) ^ 2 := by
      positivity
    linarith
  · linarith

theorem proposition2 : Proposition2 := by
  intro p k d x y sgn θ s α cy Cy hp hk _ _ hkα hcy hy h hr hg hnorm t ht htime hL
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < (p * k : ℕ) := by exact_mod_cast Nat.mul_pos hp hk
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hCy : 0 < Cy := by
    have := hy (⟨0, hp⟩, ⟨0, hk⟩); linarith
  have hsk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk'.le
  have hsk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk'
  -- `n^α = p √k`
  set N := ((p * k : ℕ) : ℝ) ^ α
  have hN : N = p * √k := by
    have h1 : √(k : ℝ) = ((p * k : ℕ) : ℝ) ^ (1 - α) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [hkα]
      rw [← Real.rpow_mul hn'.le]; congr 1; ring
    have h2 : N * √k = p * √k * √k := by
      rw [mul_assoc, ← pow_two, hsk]
      conv_lhs => rw [h1]
      rw [← Real.rpow_add hn']; simp
    exact mul_right_cancel₀ hsk0.ne' h2
  have hN0 : 0 < N := by rw [hN]; positivity
  have hn : ((p * k : ℕ) : ℝ) = N * √k := by rw [hN, mul_assoc, ← pow_two, hsk]; push_cast; ring
  -- size of the groups
  have hD : ∀ j, cy * √k ≤ groupNorm y j ∧ groupNorm y j ≤ Cy * √k := by
    intro j
    constructor
    · apply Real.le_sqrt_of_sq_le
      rw [mul_pow, hsk]
      calc cy ^ 2 * k = ∑ _i : Fin k, cy ^ 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (y (j, i))]; exact pow_le_pow_left₀ hcy.le (hy _).1 2
    · apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, hsk]
      calc _ ≤ ∑ _i : Fin k, Cy ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (y (j, i))]; exact pow_le_pow_left₀ (abs_nonneg _) (hy _).2 2
        _ = _ := by simp [mul_comm]
  -- bounds on `aⱼ²`
  have ha : ∀ j, cy * N * (normPlus x (θ 0 j).2 ^ 2 / (2 + normPlus x (θ 0 j).2 ^ 2)) ≤
      (θ t j).1 ^ 2 ∧ (θ t j).1 ^ 2 ≤ Cy * N := by
    intro j
    obtain ⟨S₀, T₀, hS, hT, hTS, hST, hsol⟩ := group_solution h hr hg hp hk j
    obtain ⟨h1, -⟩ := hsol t ht
    set D := groupNorm y j
    set z := 2 * (D / (p * k : ℕ)) * t with hz
    have hD0 : 0 < D := lt_of_lt_of_le (by positivity) (hD j).1
    have hz0 : 0 ≤ z := by positivity
    have hρ1 : cy * N ≤ p * D := by
      rw [hN]; calc _ = p * (cy * √k) := by ring
        _ ≤ _ := by gcongr; exact (hD j).1
    have hρ2 : p * D ≤ Cy * N := by
      rw [hN]; calc _ ≤ p * (Cy * √k) := by gcongr; exact (hD j).2
        _ = _ := by ring
    have hden : 0 < ricDen (p * D) S₀ T₀ z :=
      lt_of_lt_of_le (by positivity) (four_mul_le_ricDen hS.le hT hz0)
    have hR : ((S₀ + T₀) / 2) ^ 2 ≤ p * D := by rw [hST]; exact (hnorm j).trans hρ1
    have hE : p * D ≤ Real.exp (z / 2) := by
      refine hρ2.trans ?_
      rw [← Real.exp_log (by positivity : 0 < Cy * N)]
      apply Real.exp_le_exp.2
      have h2 : cy / N ≤ D / (p * k : ℕ) := by
        rw [hn, div_le_div_iff₀ hN0 (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (hD j).1 hN0.le]
      calc Real.log (Cy * N) = cy / N * (N / cy * Real.log (Cy * N)) := by field_simp
        _ ≤ cy / N * t := by gcongr
        _ ≤ D / (p * k : ℕ) * t := by gcongr
        _ = z / 2 := by rw [hz]; ring
    rw [h1]
    constructor
    · have h3 := le_ricNum hT hTS hz0 rfl hR hE
      rw [hST] at h3
      have h4 : normPlus x (θ 0 j).2 ^ 2 / (2 + normPlus x (θ 0 j).2 ^ 2) ≤
          ricNum S₀ T₀ z / ricDen (p * D) S₀ T₀ z := by
        rw [div_le_div_iff₀ (by positivity) hden]; linarith
      exact mul_le_mul hρ1 h4 (by positivity) (by positivity)
    · have h3 := (div_le_one hden).2 (ricNum_le hS.le hT hz0 hR)
      calc _ ≤ p * D * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; exact hρ2
  set I := ⨅ j, normPlus x (θ 0 j).2 ^ 2 / (2 + normPlus x (θ 0 j).2 ^ 2)
  have hI : ∀ j, I ≤ normPlus x (θ 0 j).2 ^ 2 / (2 + normPlus x (θ 0 j).2 ^ 2) := fun j ↦
    ciInf_le (Set.finite_range _).bddBelow j
  have hL' : 0 < loss x y (θ t) := (loss_nonneg _).lt_of_ne' hL
  have hsum : ∑ j, ∑ i, residual x y (θ t) (j, i) ^ 2 = 2 * (p * k : ℕ) * loss x y (θ t) := by
    rw [← Fintype.sum_prod_type (f := fun i ↦ residual x y (θ t) i ^ 2), sum_residual_sq]; simp
  have hN2 : N / (p * (p * k : ℕ)) = 1 / N := by
    rw [hn, div_eq_div_iff (by positivity) (by positivity), hN]; ring
  rw [curvature, le_div_iff₀ hL', div_le_iff₀ hL']
  constructor
  · calc 2 * cy * I / N * loss x y (θ t)
        = (1 / p) * (cy * N * I / (p * k : ℕ) ^ 2 * (2 * (p * k : ℕ) * loss x y (θ t))) := by
          calc _ = 2 * cy * I * (1 / N) * loss x y (θ t) := by ring
            _ = _ := by rw [← hN2]; field_simp
      _ = (1 / p) * ∑ j, cy * N * I / (p * k : ℕ) ^ 2 * ∑ i, residual x y (θ t) (j, i) ^ 2 := by
          rw [← hsum, Finset.mul_sum]
      _ ≤ _ := by
          gcongr with j
          refine le_trans ?_ (velocity_group h hr hg hk j ht).1
          gcongr
          refine le_trans ?_ (ha j).1
          gcongr
          exact hI j
  · calc _ ≤ (1 / (p : ℝ)) * ∑ j, 2 * (Cy * N / (p * k : ℕ) ^ 2 *
          ∑ i, residual x y (θ t) (j, i) ^ 2) := by
          gcongr with j
          refine (velocity_group h hr hg hk j ht).2.trans ?_
          gcongr
          exact (ha j).2
      _ = (1 / p) * (2 * (Cy * N / (p * k : ℕ) ^ 2 * (2 * (p * k : ℕ) * loss x y (θ t)))) := by
          rw [← hsum]; simp only [Finset.mul_sum]
      _ = 4 * Cy * (N / (p * (p * k : ℕ))) * loss x y (θ t) := by field_simp; norm_num
      _ = _ := by rw [hN2]; ring

end ShallowRelu
