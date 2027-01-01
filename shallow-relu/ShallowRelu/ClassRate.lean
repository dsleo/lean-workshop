import ShallowRelu.Together

/-! # The rate of one class is of order `1/√N` -/

open MeasureTheory Filter Topology Set
open scoped Classical

set_option linter.unusedSectionVars false

namespace ShallowRelu
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace ClassFlow
variable {N P : ℝ} {I : Finset ι} {A : κ → Finset ι} {z : ι → ℝ} {b : κ → ℝ → ℝ}
  {u : κ → ι → ℝ → ℝ} {e : ι → ℝ → ℝ} {t₀ : ℝ} (h : ClassFlow N P I A z b u e t₀)
include h

theorem rate_le {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : ∀ i ∈ I, z i ≤ Z) (j : κ) : rate N z (A j) ≤ Z / √N := by
  have hN := h.N_pos
  have hsN : 0 < √N := Real.sqrt_pos.2 hN
  have hNN : √N * √N = N := Real.mul_self_sqrt hN.le
  have h1 : √(∑ i ∈ A j, z i ^ 2) ≤ √N * Z := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ ∑ i ∈ I, z i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (h.sub j) fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ _i ∈ I, Z ^ 2 := Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (h.z_pos i hi).le (hZ i hi) 2
      _ = I.card * Z ^ 2 := by simp
      _ ≤ N * Z ^ 2 := by gcongr; exact h.card
      _ = _ := by rw [mul_pow, Real.sq_sqrt hN.le]
  unfold rate
  rw [div_le_div_iff₀ hN hsN]
  calc _ ≤ √N * Z * √N := by gcongr
    _ = Z * (√N * √N) := by ring
    _ = _ := by rw [hNN]

theorem class_rate (hI : I.Nonempty) {η ρ B W cy Z s₀ w₁ w₂ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 4) (hB : 0 < B) (hBρ : B ≤ ρ / 20) (hcy : 0 < cy) (hs₀ : 0 < s₀) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hW₁ : w₁ ≤ √N * W) (hW₂ : √N * W ≤ w₂) (hz : ∀ i ∈ I, cy ≤ z i) (hZ : ∀ i ∈ I, z i ≤ Z)
    (hrW : ∀ j, rate N z (A j) ≤ W)
    (hup : ∀ j, ∀ i ∈ A j, 0 < u j i t₀)
    (hu0 : ∀ j, ∀ i ∈ A j, u j i t₀ ≤ η * b j t₀ * z i / (N * rate N z (A j)))
    (hF : ∀ i ∈ I, ∀ L, 0 ≤ L → L ≤ (Real.log (3 / B) + 1) / W →
      (1 - η) * B * Real.exp (W * L) ≤ mass N P A z (fun j ↦ b j t₀) i L ∧
      mass N P A z (fun j ↦ b j t₀) i L ≤ (1 + η) * B * Real.exp (W * L))
    (hS : ∀ i ∈ I, ∀ L, 0 ≤ L → L ≤ (Real.log (3 / B) + 1) / W → s₀ * (N * W) * (B * Real.exp (W * L)) ≤
      (1 / P) * ∑ j with i ∈ A j, b j t₀ ^ 2 * Real.exp (2 * (rate N z (A j) * L)))
    (hγ : Real.exp (15 / ρ) * (η + 2 * B / ρ * Real.log (3 / B)) ≤ ρ / 20)
    (hρs : 2 * ρ * Z ≤ s₀ * w₁ / 128 / 2)
    (hρc : 4 / (s₀ * w₁ / 128) * (2 * ρ * Z + 2 * ρ * Z * Z / (s₀ * w₁ / 128)) < cy / (12 * w₂)) :
    ∃ t₁, t₀ ≤ t₁ ∧ ∃ E₁ > 0, ∃ E₂ > 0, ∀ t, t₁ ≤ t →
      E₁ * Real.exp (-(720 * Z / √N) * (t - t₁)) ≤ ∑ i ∈ I, e i t ^ 2 ∧
      ∑ i ∈ I, e i t ^ 2 ≤ E₂ * Real.exp (-(s₀ * w₁ / 64 / √N) * (t - t₁)) := by
  have hN := h.N_pos
  have hP := h.P_pos
  have hsN : 0 < √N := Real.sqrt_pos.2 hN
  have hNN : √N * √N = N := Real.mul_self_sqrt hN.le
  have hW : 0 < W := pos_of_mul_pos_right (hw₁.trans_le hW₁) hsN.le
  obtain ⟨i₀, hi₀⟩ := hI
  have hZ0 : 0 < Z := hcy.trans_le ((hz i₀ hi₀).trans (hZ i₀ hi₀))
  obtain ⟨t₁, ht₁, L, L', hL, hLL, hWL, hLm, hY1, hY2, he, hc⟩ :=
    h.together ⟨i₀, hi₀⟩ hη hη1 hρ hρ1 hB hBρ hW hup hu0 hF hγ
  set Y := B * Real.exp (W * L)
  have h₁ := h.restart ht₁
  -- comparison of the weights at `t₁` with the initial ones
  have hbe : ∀ j, ∀ i ∈ A j, b j t₁ ≤ b j t₀ * Real.exp (rate N z (A j) * L') := by
    intro j i hi
    have hb0 := h.b_pos t₀ le_rfl j ⟨i, hi⟩
    have hω := h.rate_pos hi
    refine (hc j i hi).2.1.trans (mul_le_mul_of_nonneg_left ?_ hb0.le)
    have h1 : 0 ≤ Real.sinh (rate N z (A j) * L') :=
      Real.sinh_nonneg_iff.2 (mul_nonneg hω.le (hL.trans hLL))
    rw [← Real.cosh_add_sinh]
    nlinarith
  -- lower bound on the weights
  have hS1 : ∀ i ∈ I, 4 * (s₀ * w₁ / 128 * √N) ≤ (1 / P) * ∑ j with i ∈ A j, b j t₁ ^ 2 := by
    intro i hi
    have h1 := hS i hi L hL (hLL.trans hLm)
    have h2 : (1 / P) * ∑ j with i ∈ A j, 1 / 4 * (b j t₀ ^ 2 * Real.exp (2 * (rate N z (A j) * L))) ≤
        (1 / P) * ∑ j with i ∈ A j, b j t₁ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
      have hj := (Finset.mem_filter.1 hj).2
      have hb0 := h.b_pos t₀ le_rfl j ⟨i, hj⟩
      have h3 : b j t₀ * (Real.exp (rate N z (A j) * L) / 2) ≤ b j t₁ := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hb0.le) (hc j i hj).1
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(rate N z (A j) * L))]
      calc _ = (b j t₀ * (Real.exp (rate N z (A j) * L) / 2)) ^ 2 := by
            rw [show 2 * (rate N z (A j) * L) = (2 : ℕ) * (rate N z (A j) * L) by norm_num,
              Real.exp_nat_mul]; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 2
    rw [← Finset.mul_sum] at h2
    have h4 : s₀ * w₁ * √N / 8 ≤ s₀ * (N * W) * Y := by
      calc _ = s₀ * (√N * w₁) * (1 / 8) := by ring
        _ ≤ s₀ * (√N * (√N * W)) * Y := by gcongr
        _ = s₀ * (√N * √N * W) * Y := by ring
        _ = _ := by rw [hNN]
    linarith
  -- upper bound on the weights
  have hS2 : ∀ i ∈ I, (1 / P) * ∑ j with i ∈ A j, b j t₁ ^ 2 ≤ 45 * Z * √N := by
    intro i hi
    have h1 := (hF i hi L' (hL.trans hLL) hLm).2
    have h2 : (1 / P) * ∑ j with i ∈ A j, b j t₁ ^ 2 ≤ Z / √N * (4 * N * mass N P A z (fun j ↦ b j t₀) i L') := by
      have e1 : Z / √N * (4 * N * mass N P A z (fun j ↦ b j t₀) i L') = (1 / P) * ∑ j with i ∈ A j,
          Z / √N * (b j t₀ ^ 2 * Real.exp (2 * (rate N z (A j) * L')) / rate N z (A j)) := by
        unfold mass; rw [← Finset.mul_sum]; field_simp
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_right_comm]
      rw [e1]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
      have hj := (Finset.mem_filter.1 hj).2
      have hb1 := h.b_pos t₁ ht₁ j ⟨i, hj⟩
      have hω := h.rate_pos hj
      have h3 := h.rate_le hZ0.le hZ j
      calc b j t₁ ^ 2 ≤ (b j t₀ * Real.exp (rate N z (A j) * L')) ^ 2 := pow_le_pow_left₀ hb1.le (hbe j i hj) 2
        _ = b j t₀ ^ 2 * Real.exp (2 * (rate N z (A j) * L')) := by
            rw [show 2 * (rate N z (A j) * L') = (2 : ℕ) * (rate N z (A j) * L') by norm_num,
              Real.exp_nat_mul]; ring
        _ = rate N z (A j) * (b j t₀ ^ 2 * Real.exp (2 * (rate N z (A j) * L')) / rate N z (A j)) := by
            field_simp
        _ ≤ _ := by gcongr
    have e2 : Real.exp (W * L') = Real.exp (W * L) * Real.exp (W * (L' - L)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (W * (L' - L)) ≤ 3 :=
      (Real.exp_le_exp.2 hWL).trans (by linarith [Real.exp_one_lt_d9])
    have h4 : (1 + η) * B * Real.exp (W * L') ≤ 5 / 4 * (3 * 3) := by
      calc _ = (1 + η) * (Y * Real.exp (W * (L' - L))) := by rw [e2]; simp only [Y]; ring
        _ ≤ _ := by gcongr; linarith
    calc _ ≤ Z / √N * (4 * N * (5 / 4 * (3 * 3))) := h2.trans (by gcongr; exact h1.trans h4)
      _ = 45 * Z * (N / √N) := by ring
      _ = _ := by rw [Real.div_sqrt]
  -- the activations are comparable with the weights
  have hWL1 : 1 ≤ W * L := by
    have h1 : Real.exp 1 ≤ Real.exp (W * L) := by
      have h2 : 1 / 8 ≤ 1 / 80 * Real.exp (W * L) := hY1.trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      linarith [Real.exp_one_lt_d9]
    exact Real.exp_le_exp.1 h1
  have hur : ∀ j, ∀ i ∈ A j, cy / (12 * w₂) / √N * b j t₁ ≤ u j i t₁ := by
    intro j i hi
    have hb0 := h.b_pos t₀ le_rfl j ⟨i, hi⟩
    have hω := h.rate_pos hi
    have hiI := h.sub j hi
    have hzi := h.z_pos i hiI
    set ω := rate N z (A j)
    have hx : 0 ≤ ω * L := by positivity
    have h1 : b j t₁ ≤ b j t₀ * (6 * Real.cosh (ω * L)) := by
      refine (hbe j i hi).trans (mul_le_mul_of_nonneg_left ?_ hb0.le)
      have h2 : ω * L' ≤ ω * L + 1 := by
        have : ω * (L' - L) ≤ W * (L' - L) := mul_le_mul_of_nonneg_right (hrW j) (by linarith)
        linarith
      calc _ ≤ Real.exp (ω * L + 1) := Real.exp_le_exp.2 h2
        _ = Real.exp (ω * L) * Real.exp 1 := Real.exp_add _ _
        _ ≤ (2 * Real.cosh (ω * L)) * 3 := by
            gcongr
            · rw [Real.cosh_eq]; linarith [Real.exp_pos (-(ω * L))]
            · linarith [Real.exp_one_lt_d9]
        _ = _ := by ring
    have h3 : ω * L * Real.cosh (ω * L) ≤ (1 + ω * L) * Real.sinh (ω * L) := by
      have h4 := Real.self_le_sinh_iff.2 hx
      have h5 : Real.cosh (ω * L) - Real.sinh (ω * L) ≤ 1 := by
        rw [Real.cosh_sub_sinh]; exact Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    have hch := Real.cosh_pos (ω * L)
    have h6 : Real.cosh (ω * L) * √N / (2 * w₂) ≤ Real.sinh (ω * L) / ω := by
      have h7 : 1 + ω * L ≤ 2 * (W * L) := by
        have := mul_le_mul_of_nonneg_right (hrW j) hL
        linarith
      have h8 : Real.cosh (ω * L) / (2 * W) ≤ Real.sinh (ω * L) / ω := by
        rw [div_le_div_iff₀ (by positivity) hω]
        have h9 : 0 < 1 + ω * L := by positivity
        have h10 : 0 ≤ Real.sinh (ω * L) := Real.sinh_nonneg_iff.2 hx
        have h11 : 0 < L := pos_of_mul_pos_right (by linarith : 0 < W * L) hW.le
        have h12 : L * (Real.cosh (ω * L) * ω) ≤ L * (Real.sinh (ω * L) * (2 * W)) := by
          calc _ = ω * L * Real.cosh (ω * L) := by ring
            _ ≤ (1 + ω * L) * Real.sinh (ω * L) := h3
            _ ≤ 2 * (W * L) * Real.sinh (ω * L) := by gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_left h12 h11
      refine le_trans ?_ h8
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = 2 * Real.cosh (ω * L) * (√N * W) := by ring
        _ ≤ 2 * Real.cosh (ω * L) * w₂ := by gcongr
        _ = _ := by ring
    calc _ ≤ cy / (12 * w₂) / √N * (b j t₀ * (6 * Real.cosh (ω * L))) := by gcongr
      _ = cy * b j t₀ / N * (Real.cosh (ω * L) * √N / (2 * w₂)) := by
          generalize √N = q at hNN hsN ⊢; rw [← hNN]; field_simp; norm_num
      _ ≤ z i * b j t₀ / N * (Real.sinh (ω * L) / ω) := by
          have := hz i hiI
          gcongr
      _ = z i * b j t₀ * Real.sinh (ω * L) / (N * ω) := by field_simp
      _ ≤ _ := (hc j i hi).2.2.1
  have hl : ∀ i ∈ I, |e i t₁| ≤ 2 * ρ * Z := fun i hi ↦ by
    have h1 := h.z_pos i hi
    rw [abs_of_nonneg ((by positivity : 0 ≤ ρ * z i).trans (he i hi).1)]
    exact (he i hi).2.trans (mul_le_mul_of_nonneg_left (hZ i hi) (by positivity))
  have key := h₁.lock (s := s₀ * w₁ / 128) (l := 2 * ρ * Z) (Z := Z) (c := cy / (12 * w₂)) (by positivity)
    (by positivity) hZ hZ0.le hS1 hl hur hρs hρc
  have hE : 0 < ∑ i ∈ I, e i t₁ ^ 2 := by
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨i₀, hi₀⟩
    have h1 := h.z_pos i hi
    exact pow_pos ((by positivity : 0 < ρ * z i).trans_le (he i hi).1) 2
  refine ⟨t₁, ht₁, _, hE, _, hE, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have := h₁.decay_ge (S := 45 * Z) (fun t ht j i hi ↦ ⟨((key t ht).1 j i hi).1, ((key t ht).1 j i hi).2.2⟩) hS2 ht
    convert this using 4; ring
  · convert (key t ht).2 using 4; ring

end ClassFlow
end ShallowRelu
