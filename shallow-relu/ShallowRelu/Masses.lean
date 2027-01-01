import ShallowRelu.Together

/-! # The growth hypotheses follow from two concentration estimates -/

open Set
open scoped Classical

namespace ShallowRelu
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem mass_bounds {N P : ℝ} {A : κ → Finset ι} {z : ι → ℝ} {a : κ → ℝ} {i : ι} {bad : κ → Prop}
    {W m η δ τ c L Λ : ℝ} (hN : 0 < N) (hP : 0 < P) (hW : 0 < W) (hm : 0 < m) (hη : 0 < η) (hη1 : η ≤ 1 / 20)
    (hc : 0 < c) (hδη : δ ≤ η) (hδ0 : 0 ≤ δ) (hδ : δ * Λ ≤ η) (hL : 0 ≤ L) (hLΛ : W * L ≤ Λ)
    (hr : ∀ j, i ∈ A j → c / N ≤ rate N z (A j) ∧ rate N z (A j) ≤ W)
    (hgood : ∀ j, i ∈ A j → ¬ bad j → (1 - δ) * W ≤ 2 * rate N z (A j) ∧ 2 * rate N z (A j) ≤ (1 + δ) * W)
    (hG1 : (1 - 4 * η) * m ≤ (1 / P) * ∑ j with i ∈ A j, a j ^ 2)
    (hG2 : (1 / P) * ∑ j with i ∈ A j, a j ^ 2 ≤ (1 + 4 * η) * m)
    (hB : (1 / P) * ∑ j with i ∈ A j ∧ bad j, a j ^ 2 ≤ τ)
    (hτ1 : τ ≤ η * m) (hτ2 : τ * Real.exp (2 * Λ) * (N * W / (2 * c)) ≤ η * m) :
    (1 - 10 * η) * (m / (2 * N * W)) * Real.exp (W * L) ≤ mass N P A z a i L ∧
    mass N P A z a i L ≤ (1 + 10 * η) * (m / (2 * N * W)) * Real.exp (W * L) ∧
    (1 - 10 * η) * m * Real.exp (W * L) ≤
      (1 / P) * ∑ j with i ∈ A j, a j ^ 2 * Real.exp (2 * (rate N z (A j) * L)) := by
  have hWL : 0 ≤ W * L := by positivity
  have hΛ : 0 ≤ Λ := hWL.trans hLΛ
  have hpos : ∀ j, i ∈ A j → 0 < rate N z (A j) := fun j hj ↦ (by positivity : 0 < c / N).trans_le (hr j hj).1
  set X := Real.exp (W * L)
  have hX : 0 < X := Real.exp_pos _
  have hX1 : 1 ≤ X := Real.one_le_exp hWL
  -- splitting the sums
  have split : ∀ f : κ → ℝ, ∑ j with i ∈ A j, f j =
      ∑ j with i ∈ A j ∧ bad j, f j + ∑ j with i ∈ A j ∧ ¬ bad j, f j := fun f ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not _ bad, Finset.filter_filter, Finset.filter_filter]
  have hg1 : (1 - 5 * η) * m ≤ (1 / P) * ∑ j with i ∈ A j ∧ ¬ bad j, a j ^ 2 := by
    rw [split, mul_add] at hG1; linarith
  have hg2 : (1 / P) * ∑ j with i ∈ A j ∧ ¬ bad j, a j ^ 2 ≤ (1 + 4 * η) * m := by
    rw [split, mul_add] at hG2
    have : 0 ≤ (1 / P) * ∑ j with i ∈ A j ∧ bad j, a j ^ 2 := by positivity
    linarith
  -- the exponentials of the good neurons
  have hδL : δ * (W * L) ≤ η := (mul_le_mul_of_nonneg_left hLΛ hδ0).trans hδ
  have he1 : ∀ j, i ∈ A j → ¬ bad j → (1 - η) * X ≤ Real.exp (2 * (rate N z (A j) * L)) := by
    intro j hj hb
    have h1 : W * L - η ≤ 2 * (rate N z (A j) * L) := by
      have := mul_le_mul_of_nonneg_right (hgood j hj hb).1 hL
      linarith
    calc (1 - η) * X ≤ Real.exp (-η) * X := by
          gcongr; linarith [Real.add_one_le_exp (-η)]
      _ = Real.exp (W * L - η) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 h1
  have he2 : ∀ j, i ∈ A j → ¬ bad j → Real.exp (2 * (rate N z (A j) * L)) ≤ (1 + 2 * η) * X := by
    intro j hj hb
    have h1 : 2 * (rate N z (A j) * L) ≤ W * L + η := by
      have := mul_le_mul_of_nonneg_right (hgood j hj hb).2 hL
      linarith
    have h2 : Real.exp η ≤ 1 + 2 * η := by
      have h3 := Real.add_one_le_exp (-η)
      have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
      have h5 := Real.exp_pos η
      nlinarith
    calc _ ≤ Real.exp (W * L + η) := Real.exp_le_exp.2 h1
      _ = X * Real.exp η := Real.exp_add _ _
      _ ≤ X * (1 + 2 * η) := by gcongr
      _ = _ := mul_comm _ _
  have hδ1 : δ < 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (1 / P) * ∑ j with i ∈ A j ∧ ¬ bad j, a j ^ 2 * ((1 - η) * X * (2 / ((1 + η) * W))) ≤
        (1 / P) * ∑ j with i ∈ A j, a j ^ 2 * Real.exp (2 * (rate N z (A j) * L)) / rate N z (A j) := by
      rw [split]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j hj ↦ ?_) (Finset.sum_le_sum fun j hj ↦ ?_)
      · have := hpos j (Finset.mem_filter.1 hj).2.1; positivity
      · obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.1 hj).2
        have hω := hpos j hj1
        rw [mul_div_assoc, div_eq_mul_inv (Real.exp _)]
        have h2 : 2 / ((1 + η) * W) ≤ (rate N z (A j))⁻¹ := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hω]
          have : (1 + δ) * W ≤ (1 + η) * W := by gcongr
          linarith [(hgood j hj1 hj2).2]
        have := he1 j hj1 hj2
        gcongr
    rw [← Finset.sum_mul, ← mul_assoc] at h1
    unfold mass
    calc _ ≤ (1 / (4 * N)) * ((1 - 5 * η) * m * ((1 - η) * X * (2 / ((1 + η) * W)))) := by
          have h3 : 1 - 10 * η ≤ (1 - 5 * η) * (1 - η) / (1 + η) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          calc _ = (1 - 10 * η) * (m / (2 * N * W) * X) := by ring
            _ ≤ (1 - 5 * η) * (1 - η) / (1 + η) * (m / (2 * N * W) * X) := by gcongr
            _ = _ := by field_simp; norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (by positivity)
          have : 0 ≤ (1 - η) * X * (2 / ((1 + η) * W)) :=
            mul_nonneg (mul_nonneg (by linarith) hX.le) (by positivity)
          exact mul_le_mul_of_nonneg_right hg1 this
  · have h1 : (1 / P) * ∑ j with i ∈ A j, a j ^ 2 * Real.exp (2 * (rate N z (A j) * L)) / rate N z (A j) ≤
        τ * (Real.exp (2 * Λ) * (N / c)) + (1 + 4 * η) * m * ((1 + 2 * η) * X * (2 / ((1 - η) * W))) := by
      rw [split, mul_add]
      refine add_le_add ?_ ?_
      · calc _ ≤ (1 / P) * ∑ j with i ∈ A j ∧ bad j, a j ^ 2 * (Real.exp (2 * Λ) * (N / c)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
              obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.1 hj).2
              have hω := hpos j hj1
              rw [mul_div_assoc, div_eq_mul_inv (Real.exp _)]
              have h2 : (rate N z (A j))⁻¹ ≤ N / c := by
                rw [inv_eq_one_div, div_le_div_iff₀ hω hc]
                have := (hr j hj1).1
                rw [div_le_iff₀ hN] at this
                linarith
              have h3 : rate N z (A j) * L ≤ Λ := (mul_le_mul_of_nonneg_right (hr j hj1).2 hL).trans hLΛ
              gcongr
          _ ≤ _ := by
              rw [← Finset.sum_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right hB (by positivity)
      · calc _ ≤ (1 / P) * ∑ j with i ∈ A j ∧ ¬ bad j, a j ^ 2 * ((1 + 2 * η) * X * (2 / ((1 - η) * W))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
              obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.1 hj).2
              have hω := hpos j hj1
              rw [mul_div_assoc, div_eq_mul_inv (Real.exp _)]
              have h0 : 0 < (1 - η) * W := mul_pos (by linarith) hW
              have h2 : (rate N z (A j))⁻¹ ≤ 2 / ((1 - η) * W) := by
                rw [inv_eq_one_div, div_le_div_iff₀ hω h0]
                have : (1 - η) * W ≤ (1 - δ) * W := by gcongr
                linarith [(hgood j hj1 hj2).1]
              have := he2 j hj1 hj2
              gcongr
          _ ≤ _ := by
              rw [← Finset.sum_mul, ← mul_assoc]
              refine mul_le_mul_of_nonneg_right hg2 ?_
              have : 0 < 1 - η := by linarith
              positivity
    unfold mass
    have h0 : 0 < 1 - η := by linarith
    have h3 : (1 + 4 * η) * (1 + 2 * η) / (1 - η) ≤ 1 + 9 * η := by
      rw [div_le_iff₀ h0]; nlinarith
    calc _ ≤ (1 / (4 * N)) * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (τ * Real.exp (2 * Λ) * (N * W / (2 * c))) / (2 * N * W) +
          (1 + 4 * η) * (1 + 2 * η) / (1 - η) * (m / (2 * N * W) * X) := by field_simp; norm_num
      _ ≤ (η * m * X) / (2 * N * W) + (1 + 9 * η) * (m / (2 * N * W) * X) := by
          refine add_le_add (div_le_div_of_nonneg_right
            (hτ2.trans (le_mul_of_one_le_right (by positivity) hX1)) (by positivity)) ?_
          gcongr
      _ = _ := by ring
  · rw [split, mul_add]
    have h1 : 0 ≤ (1 / P) * ∑ j with i ∈ A j ∧ bad j, a j ^ 2 * Real.exp (2 * (rate N z (A j) * L)) := by
      positivity
    refine le_add_of_nonneg_of_le h1 ?_
    calc _ ≤ (1 - 5 * η) * m * ((1 - η) * X) := by
          have : 0 < m * X := by positivity
          nlinarith [mul_pos hη hη]
      _ ≤ (1 / P) * ∑ j with i ∈ A j ∧ ¬ bad j, a j ^ 2 * ((1 - η) * X) := by
          rw [← Finset.sum_mul, ← mul_assoc (1 / P)]
          have h0 : 0 ≤ (1 - η) * X := mul_nonneg (by linarith) hX.le
          exact mul_le_mul_of_nonneg_right hg1 h0
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
          obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.1 hj).2
          exact mul_le_mul_of_nonneg_left (he1 j hj1 hj2) (sq_nonneg _)

end ShallowRelu
