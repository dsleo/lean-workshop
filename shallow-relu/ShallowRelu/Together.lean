import ShallowRelu.Growth

/-! # The examples of a class are fitted together: the stopping time -/

open MeasureTheory Filter Topology Set
open scoped Classical

set_option linter.unusedSectionVars false

namespace ShallowRelu
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- What the neurons active on example `i` contribute to `h(xᵢ)/yᵢ` at clock time `L`, up to constants. -/
noncomputable def mass (N P : ℝ) (A : κ → Finset ι) (z : ι → ℝ) (a : κ → ℝ) (i : ι) (L : ℝ) : ℝ :=
  (1 / (4 * N)) * ((1 / P) * ∑ j with i ∈ A j, a j ^ 2 * Real.exp (2 * (rate N z (A j) * L)) / rate N z (A j))

theorem prod_upper {η x : ℝ} :
    (Real.cosh x + η * Real.sinh x) * (Real.sinh x + η * Real.cosh x) ≤ (1 + η) ^ 2 * Real.exp (2 * x) / 4 := by
  have h1 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h1, Real.cosh_eq, Real.sinh_eq]
  nlinarith [sq_nonneg ((1 - η) * Real.exp (-x))]

theorem prod_lower {x : ℝ} (hx : 0 ≤ x) : (Real.exp (2 * x) - 1) / 4 ≤ Real.cosh x * Real.sinh x := by
  have h1 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [h1, Real.cosh_eq, Real.sinh_eq]
  nlinarith [Real.exp_pos (-x)]

namespace ClassFlow
variable {N P : ℝ} {I : Finset ι} {A : κ → Finset ι} {z : ι → ℝ} {b : κ → ℝ → ℝ}
  {u : κ → ι → ℝ → ℝ} {e : ι → ℝ → ℝ} {t₀ : ℝ} (h : ClassFlow N P I A z b u e t₀)
include h

theorem fit_bounds {η : ℝ} (hη : 0 ≤ η) {t L L' : ℝ} (ht : t₀ ≤ t) (hL : 0 ≤ L)
    (hc : ∀ j, ∀ i ∈ A j, b j t₀ * Real.cosh (rate N z (A j) * L) ≤ b j t ∧
      b j t ≤ b j t₀ * (Real.cosh (rate N z (A j) * L') + η * Real.sinh (rate N z (A j) * L')) ∧
      z i * b j t₀ * Real.sinh (rate N z (A j) * L) / (N * rate N z (A j)) ≤ u j i t ∧
      u j i t ≤ z i * b j t₀ * (Real.sinh (rate N z (A j) * L') +
        η * Real.cosh (rate N z (A j) * L')) / (N * rate N z (A j))) {i : ι} (hi : i ∈ I) :
    z i * (mass N P A z (fun j ↦ b j t₀) i L - mass N P A z (fun j ↦ b j t₀) i 0) ≤ z i - e i t ∧
    z i - e i t ≤ z i * ((1 + η) ^ 2 * mass N P A z (fun j ↦ b j t₀) i L') := by
  have hN := h.N_pos
  have hP := h.P_pos
  have hzi := h.z_pos i hi
  have e1 : z i - e i t = (1 / P) * ∑ j with i ∈ A j, b j t * u j i t := by rw [h.res t ht i hi]; ring
  rw [e1]
  constructor
  · have e2 : z i * (mass N P A z (fun j ↦ b j t₀) i L - mass N P A z (fun j ↦ b j t₀) i 0) =
        (1 / P) * ∑ j with i ∈ A j, z i * b j t₀ ^ 2 / (N * rate N z (A j)) *
          ((Real.exp (2 * (rate N z (A j) * L)) - 1) / 4) := by
      unfold mass
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_zero, mul_zero, Real.exp_zero]
      ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    have hj := (Finset.mem_filter.1 hj).2
    have hω := h.rate_pos hj
    have hb0 := h.b_pos t₀ le_rfl j ⟨i, hj⟩
    obtain ⟨h1, -, h3, -⟩ := hc j i hj
    have hs : 0 ≤ Real.sinh (rate N z (A j) * L) := Real.sinh_nonneg_iff.2 (by positivity)
    calc _ ≤ z i * b j t₀ ^ 2 / (N * rate N z (A j)) *
          (Real.cosh (rate N z (A j) * L) * Real.sinh (rate N z (A j) * L)) :=
          mul_le_mul_of_nonneg_left (prod_lower (by positivity)) (by positivity)
      _ = (b j t₀ * Real.cosh (rate N z (A j) * L)) *
          (z i * b j t₀ * Real.sinh (rate N z (A j) * L) / (N * rate N z (A j))) := by ring
      _ ≤ _ := mul_le_mul h1 h3 (by positivity) (h.b_pos t ht j ⟨i, hj⟩).le
  · have e2 : z i * ((1 + η) ^ 2 * mass N P A z (fun j ↦ b j t₀) i L') =
        (1 / P) * ∑ j with i ∈ A j, z i * b j t₀ ^ 2 / (N * rate N z (A j)) *
          ((1 + η) ^ 2 * Real.exp (2 * (rate N z (A j) * L')) / 4) := by
      unfold mass
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    have hj := (Finset.mem_filter.1 hj).2
    have hω := h.rate_pos hj
    have hb0 := h.b_pos t₀ le_rfl j ⟨i, hj⟩
    obtain ⟨-, h2, -, h4⟩ := hc j i hj
    calc _ ≤ (b j t₀ * (Real.cosh (rate N z (A j) * L') + η * Real.sinh (rate N z (A j) * L'))) *
          (z i * b j t₀ * (Real.sinh (rate N z (A j) * L') +
            η * Real.cosh (rate N z (A j) * L')) / (N * rate N z (A j))) :=
          mul_le_mul h2 h4 (h.u_nonneg t ht j i) ((h.b_pos t ht j ⟨i, hj⟩).le.trans h2)
      _ = z i * b j t₀ ^ 2 / (N * rate N z (A j)) *
          ((Real.cosh (rate N z (A j) * L') + η * Real.sinh (rate N z (A j) * L')) *
            (Real.sinh (rate N z (A j) * L') + η * Real.cosh (rate N z (A j) * L'))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left prod_upper (by positivity)

theorem together (hI : I.Nonempty) {η ρ B W : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 4) (hB : 0 < B) (hBρ : B ≤ ρ / 20) (hW : 0 < W)
    (hup : ∀ j, ∀ i ∈ A j, 0 < u j i t₀)
    (hu0 : ∀ j, ∀ i ∈ A j, u j i t₀ ≤ η * b j t₀ * z i / (N * rate N z (A j)))
    (hF : ∀ i ∈ I, ∀ L, 0 ≤ L → L ≤ (Real.log (3 / B) + 1) / W →
      (1 - η) * B * Real.exp (W * L) ≤ mass N P A z (fun j ↦ b j t₀) i L ∧
      mass N P A z (fun j ↦ b j t₀) i L ≤ (1 + η) * B * Real.exp (W * L))
    (hγ : Real.exp (15 / ρ) * (η + 2 * B / ρ * Real.log (3 / B)) ≤ ρ / 20) :
    ∃ t₁, t₀ ≤ t₁ ∧ ∃ L L', 0 ≤ L ∧ L ≤ L' ∧ W * (L' - L) ≤ 1 ∧ L' ≤ (Real.log (3 / B) + 1) / W ∧
      1 / 8 ≤ B * Real.exp (W * L) ∧ B * Real.exp (W * L) ≤ 3 ∧
      (∀ i ∈ I, ρ * z i ≤ e i t₁ ∧ e i t₁ ≤ 2 * ρ * z i) ∧
      ∀ j, ∀ i ∈ A j, b j t₀ * Real.cosh (rate N z (A j) * L) ≤ b j t₁ ∧
        b j t₁ ≤ b j t₀ * (Real.cosh (rate N z (A j) * L') + η * Real.sinh (rate N z (A j) * L')) ∧
        z i * b j t₀ * Real.sinh (rate N z (A j) * L) / (N * rate N z (A j)) ≤ u j i t₁ ∧
        u j i t₁ ≤ z i * b j t₀ * (Real.sinh (rate N z (A j) * L') +
          η * Real.cosh (rate N z (A j) * L')) / (N * rate N z (A j)) := by
  have hN := h.N_pos
  have hP := h.P_pos
  set φ : ι → ℝ → ℝ := fun i t ↦ (z i - e i (max t₀ t)) / z i
  have hφc : ∀ i, Continuous (φ i) := fun i ↦ by
    have : Continuous fun t ↦ e i (max t₀ t) := (cont_of_ac (h.ac_e i)).comp_continuous (by fun_prop)
      fun t ↦ mem_Ici.2 (h.start.trans (le_max_left _ _))
    exact (continuous_const.sub this).div_const _
  set hh : ℝ → ℝ := fun t ↦ I.sup' hI fun i ↦ φ i t
  set lo : ℝ → ℝ := fun t ↦ I.inf' hI fun i ↦ φ i t
  have hhi : Continuous hh := Continuous.finset_sup'_apply hI fun i _ ↦ hφc i
  have hlo : Continuous lo := Continuous.finset_inf'_apply hI fun i _ ↦ hφc i
  have le_hi : ∀ t, ∀ i ∈ I, φ i t ≤ hh t := fun t i hi ↦ Finset.le_sup' (fun i ↦ φ i t) hi
  have lo_le : ∀ t, ∀ i ∈ I, lo t ≤ φ i t := fun t i hi ↦ Finset.inf'_le (fun i ↦ φ i t) hi
  have lo_hi : ∀ t, lo t ≤ hh t := fun t ↦ by
    obtain ⟨i, hi⟩ := hI; exact (lo_le t i hi).trans (le_hi t i hi)
  have he : ∀ t, t₀ ≤ t → ∀ i ∈ I, e i t = z i * (1 - φ i t) := fun t ht i hi ↦ by
    have := (h.z_pos i hi).ne'
    simp only [φ, max_eq_right ht]; field_simp; ring
  set m : ℝ → ℝ := fun t ↦ 1 - hh t
  set g : ℝ → ℝ := fun t ↦ 1 - lo t
  have hm : Continuous m := continuous_const.sub hhi
  have hg : Continuous g := continuous_const.sub hlo
  set M : ℝ → ℝ := fun t ↦ ∫ v in t₀..t, m v
  set G : ℝ → ℝ := fun t ↦ ∫ v in t₀..t, g v
  have dM : ∀ t, HasDerivAt M (m t) t := clock_hasDerivAt hm t₀
  have dG : ∀ t, HasDerivAt G (g t) t := clock_hasDerivAt hg t₀
  have cM : ContDiff ℝ 1 M := clock_contDiff hm t₀
  have cG : ContDiff ℝ 1 G := clock_contDiff hg t₀
  have hM0 : M t₀ = 0 := by simp [M]
  have hG0 : G t₀ = 0 := by simp [G]
  have hMG : ∀ t, t₀ ≤ t → M t ≤ G t := fun t ht ↦
    intervalIntegral.integral_mono_on ht (hm.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      fun v _ ↦ by simp only [m, g]; linarith [lo_hi v]
  have hMge : ∀ t, t₀ ≤ t → (∀ v ∈ Icc t₀ t, hh v ≤ 1 - ρ) → ρ * (t - t₀) ≤ M t := by
    intro t ht hv
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ ↦ ρ) (g := m) ht
      (continuous_const.intervalIntegrable _ _)
      (hm.intervalIntegrable _ _) fun v hv' ↦ (by linarith [hv v hv'] : ρ ≤ 1 - hh v)
    simpa [mul_comm] using this
  have hM0' : ∀ t, t₀ ≤ t → (∀ v ∈ Icc t₀ t, hh v ≤ 1 - ρ) → 0 ≤ M t := fun t ht hv ↦
    (mul_nonneg hρ.le (by linarith)).trans (hMge t ht hv)
  have hcmp : ∀ t, t₀ ≤ t → (∀ v ∈ Icc t₀ t, hh v ≤ 1 - ρ) → _ := fun t ht hv ↦
    h.compare hη.le hup hu0 hm hg ht (fun v hv' ↦ by have e1 : m v = 1 - hh v := rfl; linarith [hv v hv'])
      (fun v hv' i hi ↦ by
        have hz := h.z_pos i hi
        rw [he v hv'.1 i hi]
        constructor
        · exact mul_le_mul_of_nonneg_left (by have e1 : m v = 1 - hh v := rfl; linarith [le_hi v i hi]) hz.le
        · exact mul_le_mul_of_nonneg_left (by have e1 : g v = 1 - lo v := rfl; linarith [lo_le v i hi]) hz.le)
  set Lm := (Real.log (3 / B) + 1) / W
  -- bounds on the extreme ratios
  have hbd : ∀ t, t₀ ≤ t → (∀ v ∈ Icc t₀ t, hh v ≤ 1 - ρ) → G t ≤ Lm →
      hh t ≤ (1 + η) ^ 3 * (B * Real.exp (W * G t)) ∧
      (1 - η) * (B * Real.exp (W * M t)) - (1 + η) * B ≤ lo t := by
    intro t ht hv hGt
    have hMt := hM0' t ht hv
    have hfit := fun i hi ↦ h.fit_bounds hη.le (i := i) ht hMt (hcmp t ht hv) hi
    constructor
    · refine Finset.sup'_le hI _ fun i hi ↦ ?_
      have hz := h.z_pos i hi
      have h1 := (hfit i hi).2
      have h2 := (hF i hi (G t) (hMt.trans (hMG t ht)) hGt).2
      rw [he t ht i hi] at h1
      have h3 : φ i t ≤ (1 + η) ^ 2 * mass N P A z (fun j ↦ b j t₀) i (G t) :=
        le_of_mul_le_mul_left (by linarith) hz
      calc _ ≤ (1 + η) ^ 2 * ((1 + η) * B * Real.exp (W * G t)) :=
            h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = _ := by ring
    · refine Finset.le_inf' hI _ fun i hi ↦ ?_
      have hz := h.z_pos i hi
      have h1 := (hfit i hi).1
      have h2 := (hF i hi (M t) hMt ((hMG t ht).trans hGt)).1
      have h4 := (hF i hi 0 le_rfl (hMt.trans ((hMG t ht).trans hGt))).2
      rw [mul_zero, Real.exp_zero, mul_one] at h4
      rw [he t ht i hi] at h1
      have h3 : mass N P A z (fun j ↦ b j t₀) i (M t) - mass N P A z (fun j ↦ b j t₀) i 0 ≤ φ i t :=
        le_of_mul_le_mul_left (by linarith) hz
      linarith
  have hlog : ∀ t, B * Real.exp (W * M t) ≤ 3 → W * M t ≤ Real.log (3 / B) := fun t ht ↦ by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hB]; linarith
  have hGLm : ∀ t, W * (G t - M t) ≤ 1 → B * Real.exp (W * M t) ≤ 3 → G t ≤ Lm := fun t h1 h2 ↦ by
    rw [le_div_iff₀ hW]; linarith [hlog t h2]
  have hη3 : (1 + η) ^ 3 ≤ 1 + 4 * η := by nlinarith [mul_pos hη hη]
  -- the spread of the ratios
  have hspread : ∀ t, t₀ ≤ t → (∀ v ∈ Icc t₀ t, hh v ≤ 1 - ρ) → W * (G t - M t) ≤ 1 →
      B * Real.exp (W * M t) ≤ 3 →
      hh t - lo t ≤ 5 * (B * Real.exp (W * M t)) * (W * (G t - M t) + η) + 2 * B := by
    intro t ht hv h1 h2
    obtain ⟨h3, h4⟩ := hbd t ht hv (hGLm t h1 h2)
    set D := W * (G t - M t)
    have hD : 0 ≤ D := mul_nonneg hW.le (by linarith [hMG t ht])
    have h5 : Real.exp D ≤ 1 + 2 * D := by
      have := convexOn_exp.2 (mem_univ (1 : ℝ)) (mem_univ 0) hD (by linarith : 0 ≤ 1 - D) (by ring)
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at this
      nlinarith [Real.exp_one_lt_d9]
    have h6 : Real.exp (W * G t) = Real.exp (W * M t) * Real.exp D := by
      rw [← Real.exp_add]; congr 1; simp only [D]; ring
    set Y := B * Real.exp (W * M t)
    have hY : 0 < Y := by positivity
    have h7 : hh t ≤ (1 + 4 * η) * (Y * (1 + 2 * D)) := by
      calc _ ≤ (1 + η) ^ 3 * (Y * Real.exp D) := by rw [h6] at h3; linarith
        _ ≤ _ := by gcongr
    have h8 : η * D ≤ D / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h8 hY.le]
  -- closing the continuity argument
  have step : ∀ τ, t₀ ≤ τ → (∀ v ∈ Icc t₀ τ, hh v ≤ 1 - ρ) → (∀ v ∈ Icc t₀ τ, W * (G v - M v) ≤ 1 ∧
      B * Real.exp (W * M v) ≤ 3) → W * (G τ - M τ) + η ≤ ρ / 20 ∧ B * Real.exp (W * M τ) < 3 := by
    intro τ hτ hv H
    have hττ : τ ∈ Icc t₀ τ := ⟨hτ, le_rfl⟩
    constructor
    · have key := ac_le_of_deriv_nonneg (f := fun v ↦ 2 * B / ρ * (W * M v) - (W * (G v - M v) + η) *
          Real.exp (-(5 / ρ) * (B * Real.exp (W * M v)))) hτ
        (by fun_prop : ContDiff ℝ 1 fun v ↦ 2 * B / ρ * (W * M v) - (W * (G v - M v) + η) *
          Real.exp (-(5 / ρ) * (B * Real.exp (W * M v)))).contDiffOn.absolutelyContinuousOnInterval (by
        refine Eventually.of_forall fun v hv' ↦ ?_
        have hvv : v ∈ Icc t₀ τ := ⟨hv'.1.le, hv'.2.le⟩
        have d1 := (dM v).const_mul W
        have d2 := (((dG v).fun_sub (dM v)).const_mul W).add_const η
        have d3 := ((d1.exp.const_mul B).const_mul (-(5 / ρ))).exp
        refine ⟨_, (d1.const_mul (2 * B / ρ)).fun_sub (d2.fun_mul d3), ?_⟩
        have h1 := hspread v hv'.1.le (fun w hw ↦ hv w ⟨hw.1, hw.2.trans hv'.2.le⟩) (H v hvv).1 (H v hvv).2
        have h2 : ρ ≤ m v := by simp only [m]; linarith [hv v hvv]
        set Y := B * Real.exp (W * M v)
        have hY : 0 < Y := by positivity
        set D := W * (G v - M v) + η
        have hD : 0 < D := by
          have := mul_nonneg hW.le (by linarith [hMG v hv'.1.le] : 0 ≤ G v - M v)
          simp only [D]; linarith
        set E := Real.exp (-(5 / ρ) * Y)
        have hE : 0 < E := Real.exp_pos _
        have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by
          have : 0 < 5 / ρ * Y := by positivity
          linarith)
        have e1 : g v - m v = hh v - lo v := by simp only [g, m]; ring
        rw [e1]
        have h3 : 5 * Y * D + 2 * B ≤ (5 / ρ * Y * D + 2 * B / ρ) * m v := by
          calc 5 * Y * D + 2 * B = (5 / ρ * Y * D + 2 * B / ρ) * ρ := by field_simp
            _ ≤ _ := by gcongr
        have h4 : W * (hh v - lo v) * E ≤ W * ((5 / ρ * Y * D) * m v * E) + W * (2 * B / ρ * m v) := by
          have h5 := mul_le_mul_of_nonneg_right (h1.trans h3) hE.le
          have h6 : 2 * B / ρ * m v * E ≤ 2 * B / ρ * m v :=
            mul_le_of_le_one_right (mul_nonneg (by positivity) (hρ.le.trans h2)) hE1
          nlinarith [mul_le_mul_of_nonneg_left h5 hW.le, mul_le_mul_of_nonneg_left h6 hW.le]
        have e2 : D * (E * (-(5 / ρ) * (B * (Real.exp (W * M v) * (W * m v))))) =
            -(W * ((5 / ρ * Y * D) * m v * E)) := by simp only [Y]; ring
        rw [e2]
        linarith)
      simp only [hM0, hG0, sub_zero, mul_zero, Real.exp_zero, mul_one, zero_add, zero_sub] at key
      have h1 := hlog τ (H τ hττ).2
      have h2 : Real.exp (-(5 / ρ) * B) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 < 5 / ρ * B := by positivity
        linarith)
      set D := W * (G τ - M τ) + η
      set Y := B * Real.exp (W * M τ)
      have h3 : D * Real.exp (-(5 / ρ) * Y) ≤ η + 2 * B / ρ * Real.log (3 / B) := by
        have h4 : 2 * B / ρ * (W * M τ) ≤ 2 * B / ρ * Real.log (3 / B) := by gcongr
        nlinarith
      have h5 : Real.exp (-(15 / ρ)) ≤ Real.exp (-(5 / ρ) * Y) := by
        apply Real.exp_le_exp.2
        have : 5 / ρ * Y ≤ 5 / ρ * 3 := mul_le_mul_of_nonneg_left (H τ hττ).2 (by positivity)
        have e : 5 / ρ * 3 = 15 / ρ := by ring
        linarith
      have hD : 0 ≤ D := by
        have := mul_nonneg hW.le (by linarith [hMG τ hτ] : 0 ≤ G τ - M τ)
        simp only [D]; linarith
      calc D = Real.exp (15 / ρ) * (D * Real.exp (-(15 / ρ))) := by
            rw [Real.exp_neg]; field_simp
        _ ≤ Real.exp (15 / ρ) * (D * Real.exp (-(5 / ρ) * Y)) := by gcongr
        _ ≤ Real.exp (15 / ρ) * (η + 2 * B / ρ * Real.log (3 / B)) := by gcongr
        _ ≤ _ := hγ
    · have h1 := (hbd τ hτ hv (hGLm τ (H τ hττ).1 (H τ hττ).2)).2
      have h2 := (lo_hi τ).trans (hv τ hττ)
      have h3 : 0 < B * Real.exp (W * M τ) := by positivity
      nlinarith
  have stay : ∀ T, t₀ ≤ T → (∀ v ∈ Icc t₀ T, hh v ≤ 1 - ρ) → ∀ v ∈ Icc t₀ T, W * (G v - M v) ≤ 1 ∧
      B * Real.exp (W * M v) ≤ 3 := by
    intro T hT hv v hvT
    have := stay_pos' (a := t₀) (T := T) (f := fun (q : Bool) v ↦ if q then 1 - W * (G v - M v) else
        3 - B * Real.exp (W * M v)) (by
      have c1 := cM.continuous
      have c2 := cG.continuous
      rintro (_ | _)
      · simp only [Bool.false_eq_true, ite_false]; fun_prop
      · simp only [ite_true]; fun_prop) (by
      rintro (_ | _)
      · simp [hM0]; linarith
      · simp [hM0, hG0]) (by
      intro τ hτ H
      obtain ⟨h1, h2⟩ := step τ hτ.1 (fun v h1 ↦ hv v ⟨h1.1, h1.2.trans hτ.2⟩) (fun v h1 ↦ by
        have a1 := H v h1 true
        have a2 := H v h1 false
        simp only [Bool.false_eq_true, ite_false, ite_true] at a1 a2
        exact ⟨by linarith, by linarith⟩)
      rintro (_ | _)
      · simp only [Bool.false_eq_true, ite_false]; linarith
      · simp only [ite_true]; linarith) v hvT
    have a1 := this true
    have a2 := this false
    simp only [Bool.false_eq_true, ite_false, ite_true] at a1 a2
    exact ⟨by linarith, by linarith⟩
  -- the level `1 - ρ` is reached
  have start : hh t₀ < 1 - ρ := by
    refine (Finset.sup'_lt_iff hI).2 fun i hi ↦ ?_
    have hz := h.z_pos i hi
    have h1 := (h.fit_bounds hη.le (i := i) (t := t₀) (L := 0) (L' := 0) le_rfl le_rfl (fun j i hj ↦ by
      have h2 := hu0 j i hj
      have h3 := (hup j i hj).le
      simp only [mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, add_zero, zero_div, zero_add]
      exact ⟨le_rfl, le_rfl, h3, h2.trans_eq (by ring)⟩) hi).2
    have hl : 0 ≤ Real.log (3 / B) := Real.log_nonneg (by rw [one_le_div hB]; linarith)
    have h2 := (hF i hi 0 le_rfl (by positivity)).2
    rw [mul_zero, Real.exp_zero, mul_one] at h2
    rw [he t₀ le_rfl i hi] at h1
    have h3 : φ i t₀ ≤ (1 + η) ^ 2 * mass N P A z (fun j ↦ b j t₀) i 0 :=
      le_of_mul_le_mul_left (by linarith) hz
    have h4 : (1 + η) ^ 2 * mass N P A z (fun j ↦ b j t₀) i 0 ≤ (1 + η) ^ 3 * B := by
      calc _ ≤ (1 + η) ^ 2 * ((1 + η) * B) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    nlinarith
  have reach : ∃ V, t₀ ≤ V ∧ 1 - ρ ≤ hh V := by
    by_contra hno
    push Not at hno
    set T := t₀ + (Real.log (3 / B) + 1) / (W * ρ)
    have hl : 0 ≤ Real.log (3 / B) := Real.log_nonneg (by rw [one_le_div hB]; linarith)
    have hT : t₀ ≤ T := le_add_of_nonneg_right (by positivity)
    have hv : ∀ v ∈ Icc t₀ T, hh v ≤ 1 - ρ := fun v hv ↦ (hno v hv.1).le
    have h1 := hlog T (stay T hT hv T ⟨hT, le_rfl⟩).2
    have h2 := mul_le_mul_of_nonneg_left (hMge T hT hv) hW.le
    have h3 : W * (ρ * (T - t₀)) = Real.log (3 / B) + 1 := by simp only [T]; field_simp; ring
    linarith
  obtain ⟨V, hV, hV'⟩ := reach
  obtain ⟨t₁, ht₁, heq, hv⟩ := first_time hhi start hV hV'
  have ht := ht₁.1
  have hs := stay t₁ ht hv
  obtain ⟨h1, h2⟩ := hs t₁ ⟨ht, le_rfl⟩
  obtain ⟨h3, h4⟩ := step t₁ ht hv hs
  have h5 := hspread t₁ ht hv h1 h2
  have h6 := (hbd t₁ ht hv (hGLm t₁ h1 h2)).1
  have hD0 : 0 ≤ W * (G t₁ - M t₁) := mul_nonneg hW.le (by linarith [hMG t₁ ht])
  have hY : 0 < B * Real.exp (W * M t₁) := by positivity
  refine ⟨t₁, ht, M t₁, G t₁, hM0' t₁ ht hv, hMG t₁ ht, h1, hGLm t₁ h1 h2, ?_, h2, fun i hi ↦ ?_,
    hcmp t₁ ht hv⟩
  · have e1 : Real.exp (W * G t₁) = Real.exp (W * M t₁) * Real.exp (W * (G t₁ - M t₁)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (W * (G t₁ - M t₁)) ≤ 3 :=
      (Real.exp_le_exp.2 h1).trans (by linarith [Real.exp_one_lt_d9])
    rw [heq, e1] at h6
    have h7 : (1 + η) ^ 3 * (B * (Real.exp (W * M t₁) * Real.exp (W * (G t₁ - M t₁)))) ≤
        2 * (B * (Real.exp (W * M t₁) * 3)) := by
      gcongr; linarith
    linarith
  · have hz := h.z_pos i hi
    have h7 := le_hi t₁ i hi
    have h8 := lo_le t₁ i hi
    have h9 : hh t₁ - lo t₁ ≤ ρ := by
      have h10 : 5 * (B * Real.exp (W * M t₁)) * (W * (G t₁ - M t₁) + η) ≤ 5 * 3 * (ρ / 20) := by
        gcongr
      linarith
    rw [he t₁ ht i hi]
    constructor <;> nlinarith

end ClassFlow
end ShallowRelu
