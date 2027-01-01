import ShallowRelu.Flow

/-!
# The two-dimensional system of one group

For the group initialization, `A = |aⱼ|` and `q = ⟨sⱼ wⱼ, D̄ⱼ⟩₊` solve
`A' = g q - A³/m`, `q' = g A - A² q/m`. In the variables `S = A + q` and `T = A - q` the system is
explicit.
-/

open MeasureTheory Filter Topology Set

namespace ShallowRelu

/-- `4 A²` before normalization: `(S₀ e^{x/2} + T₀ e^{-x/2})²`. -/
noncomputable def ricNum (S₀ T₀ x : ℝ) : ℝ := S₀ ^ 2 * Real.exp x + 2 * S₀ * T₀ + T₀ ^ 2 * Real.exp (-x)

/-- The denominator, `4 ρ` at `x = 0`. -/
noncomputable def ricDen (ρ S₀ T₀ x : ℝ) : ℝ :=
  4 * ρ + S₀ ^ 2 * (Real.exp x - 1) + T₀ ^ 2 * (1 - Real.exp (-x)) + 2 * S₀ * T₀ * x

theorem hasDerivAt_ricDen (ρ S₀ T₀ x : ℝ) : HasDerivAt (ricDen ρ S₀ T₀) (ricNum S₀ T₀ x) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-x) * -1) x :=
    (hasDerivAt_id x).fun_neg.exp
  have h2 : HasDerivAt (fun x : ℝ ↦ S₀ ^ 2 * (Real.exp x - 1)) (S₀ ^ 2 * Real.exp x) x :=
    ((Real.hasDerivAt_exp x).sub_const 1).const_mul _
  have h3 : HasDerivAt (fun x : ℝ ↦ T₀ ^ 2 * (1 - Real.exp (-x))) (T₀ ^ 2 * -(Real.exp (-x) * -1)) x :=
    (h1.const_sub 1).const_mul _
  have h4 : HasDerivAt (fun x : ℝ ↦ 2 * S₀ * T₀ * x) (2 * S₀ * T₀ * 1) x :=
    (hasDerivAt_id x).const_mul _
  refine (((h2.const_add (4 * ρ)).fun_add h3).fun_add h4).congr_deriv ?_
  unfold ricNum; ring

theorem four_mul_le_ricDen {ρ S₀ T₀ x : ℝ} (hS : 0 ≤ S₀) (hT : 0 ≤ T₀) (hx : 0 ≤ x) :
    4 * ρ ≤ ricDen ρ S₀ T₀ x := by
  have h1 : 0 ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have h2 : 0 ≤ 1 - Real.exp (-x) := by
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  unfold ricDen
  have := mul_nonneg (sq_nonneg S₀) h1
  have := mul_nonneg (sq_nonneg T₀) h2
  have : 0 ≤ 2 * S₀ * T₀ * x := by positivity
  linarith

/-- An absolutely continuous function with `f(0) = 0` and `f f' ≤ c f²` vanishes. -/
theorem eq_zero_of_deriv {f : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T) (hf : AbsolutelyContinuousOnInterval f 0 T)
    (h0 : f 0 = 0) (h : ∀ᵐ t, t ∈ Ioo 0 T → ∃ f', HasDerivAt f f' t ∧ f t * f' ≤ c * f t ^ 2) :
    f T = 0 := by
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ -(f t ^ 2)) 0 T := by
    simpa only [pow_two] using (hf.fun_mul hf).fun_neg
  have h1 := ac_exp_le (f := fun t ↦ -(f t ^ 2)) (c := 2 * c) hT hac (by
    filter_upwards [h] with t ht hm
    obtain ⟨f', h1, h2⟩ := ht hm
    refine ⟨_, (h1.fun_pow 2).fun_neg, ?_⟩
    norm_num
    linarith)
  simp only [h0] at h1
  norm_num at h1
  exact h1

/-- **Closed form.** `4 ρ (S T₀ - T S₀ e^{x}) = 0` and `S² · ricDen = 4 ρ S₀² e^x`, with `x = 2 g t` and
`ρ = g m`. -/
theorem closed_form {S T : ℝ → ℝ} {g m τ : ℝ} (hg : 0 < g) (hm : 0 < m) (hτ : 0 ≤ τ)
    (hS : AbsolutelyContinuousOnInterval S 0 τ) (hT : AbsolutelyContinuousOnInterval T 0 τ)
    (hS0 : 0 < S 0)
    (hd : ∀ᵐ t, t ∈ Ioo 0 τ → HasDerivAt S ((g - (S t + T t) ^ 2 / (4 * m)) * S t) t ∧
      HasDerivAt T ((-g - (S t + T t) ^ 2 / (4 * m)) * T t) t) :
    T τ * S 0 * Real.exp (2 * g * τ) = S τ * T 0 ∧
    S τ ^ 2 * ricDen (g * m) (S 0) (T 0) (2 * g * τ) = 4 * (g * m) * S 0 ^ 2 * Real.exp (2 * g * τ) := by
  have hexp : ∀ c t : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (Real.exp (c * t) * (c * 1)) t :=
    fun c t ↦ ((hasDerivAt_id t).const_mul c).exp
  have acexp : ∀ c r : ℝ, AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (c * t)) 0 r := fun c r ↦
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ Real.exp (c * t)).contDiffOn.absolutelyContinuousOnInterval
  -- the ratio `T / S`
  have hR : ∀ r ∈ Icc 0 τ, T r * S 0 * Real.exp (2 * g * r) - S r * T 0 = 0 := by
    intro r hr
    have a1 : AbsolutelyContinuousOnInterval T 0 r := hT.mono (by
      rw [uIcc_of_le hr.1, uIcc_of_le hτ]; exact Icc_subset_Icc_right hr.2)
    have a2 : AbsolutelyContinuousOnInterval S 0 r := hS.mono (by
      rw [uIcc_of_le hr.1, uIcc_of_le hτ]; exact Icc_subset_Icc_right hr.2)
    have b1 : AbsolutelyContinuousOnInterval (fun t ↦ S 0 * T t) 0 r := a1.const_mul _
    have b2 : AbsolutelyContinuousOnInterval (fun t ↦ S 0 * T t * Real.exp (2 * g * t)) 0 r :=
      b1.fun_mul (acexp _ r)
    have b3 : AbsolutelyContinuousOnInterval (fun t ↦ T 0 * S t) 0 r := a2.const_mul _
    have hac : AbsolutelyContinuousOnInterval
        (fun t ↦ S 0 * T t * Real.exp (2 * g * t) - T 0 * S t) 0 r := b2.sub b3
    have := eq_zero_of_deriv (c := g) hr.1 hac (by simp [mul_comm]) (by
      filter_upwards [hd] with t h1 ht
      obtain ⟨h2, h3⟩ := h1 ⟨ht.1, ht.2.trans_le hr.2⟩
      refine ⟨_, ((h3.const_mul (S 0)).fun_mul (hexp (2 * g) t)).fun_sub (h2.const_mul (T 0)), ?_⟩
      set α := (S t + T t) ^ 2 / (4 * m)
      have hα : 0 ≤ α := by positivity
      set E := Real.exp (2 * g * t)
      have e : S 0 * ((-g - α) * T t) * E + S 0 * T t * (E * (2 * g * 1)) - T 0 * ((g - α) * S t) =
        (g - α) * (S 0 * T t * E - T 0 * S t) := by ring
      rw [e]
      nlinarith [mul_nonneg hα (sq_nonneg (S 0 * T t * E - T 0 * S t))])
    linarith
  refine ⟨by linarith [hR τ ⟨hτ, le_rfl⟩], ?_⟩
  set D : ℝ → ℝ := ricDen (g * m) (S 0) (T 0)
  have hD : ∀ t, HasDerivAt (fun t : ℝ ↦ D (2 * g * t)) (ricNum (S 0) (T 0) (2 * g * t) * (2 * g * 1)) t :=
    fun t ↦ (hasDerivAt_ricDen _ _ _ _).comp t ((hasDerivAt_id t).const_mul (2 * g))
  have acD : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ D (2 * g * t)) 0 τ := by
    have : ContDiff ℝ 1 fun t : ℝ ↦ D (2 * g * t) := by
      simp only [D]; unfold ricDen; fun_prop
    exact this.contDiffOn.absolutelyContinuousOnInterval
  have c1 : AbsolutelyContinuousOnInterval (fun t ↦ S t * S t) 0 τ := hS.fun_mul hS
  have c2 : AbsolutelyContinuousOnInterval (fun t ↦ S t * S t * D (2 * g * t)) 0 τ := c1.fun_mul acD
  have c3 : AbsolutelyContinuousOnInterval
      (fun t ↦ S t * S t * D (2 * g * t) * Real.exp (-(2 * g) * t)) 0 τ := c2.fun_mul (acexp _ τ)
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ S t * S t * D (2 * g * t) *
      Real.exp (-(2 * g) * t) - 4 * (g * m) * S 0 ^ 2) 0 τ := c3.sub (ac_const _ _ _)
  have h0 : S 0 * S 0 * D (2 * g * 0) * Real.exp (-(2 * g) * 0) - 4 * (g * m) * S 0 ^ 2 = 0 := by
    simp [D, ricDen]; ring
  have key := eq_zero_of_deriv (c := 0) hτ hac h0 (by
    filter_upwards [hd] with t h1 ht
    obtain ⟨h2, h3⟩ := h1 ht
    refine ⟨_, (((h2.fun_mul h2).fun_mul (hD t)).fun_mul (hexp (-(2 * g)) t)).sub_const _, ?_⟩
    have hr := hR t ⟨ht.1.le, ht.2.le⟩
    set α := (S t + T t) ^ 2 / (4 * m) with hα
    set E := Real.exp (2 * g * t) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE' : Real.exp (-(2 * g) * t) = E⁻¹ := by rw [hE, ← Real.exp_neg]; ring_nf
    set N := ricNum (S 0) (T 0) (2 * g * t) with hN
    have hN' : N = S 0 ^ 2 * E + 2 * S 0 * T 0 + T 0 ^ 2 * E⁻¹ := by
      rw [hN, ricNum, ← hE, Real.exp_neg, ← hE]
    have hN0 : 0 ≤ N := by
      have : N = (S 0 * E + T 0) ^ 2 * E⁻¹ := by rw [hN']; field_simp; ring
      rw [this]; positivity
    -- `(S + T)² S₀² = S² N / E`
    have e1 : (S t + T t) ^ 2 * S 0 ^ 2 = S t ^ 2 * N * E⁻¹ := by
      have e2 : T t * S 0 = S t * T 0 * E⁻¹ := by field_simp; linarith
      calc (S t + T t) ^ 2 * S 0 ^ 2 = (S t * S 0 + T t * S 0) ^ 2 := by ring
        _ = _ := by rw [e2, hN']; field_simp; ring
    rw [hE']
    set Z := S t * S t * D (2 * g * t) * E⁻¹ - 4 * (g * m) * S 0 ^ 2 with hZ
    have e3 : ((g - α) * S t * S t + S t * ((g - α) * S t)) * D (2 * g * t) * E⁻¹ +
        S t * S t * (N * (2 * g * 1)) * E⁻¹ + S t * S t * D (2 * g * t) * (E⁻¹ * (-(2 * g) * 1)) =
        -(2 * α) * Z := by
      have e4 : S t ^ 2 * N * E⁻¹ = 4 * m * α * S 0 ^ 2 := by rw [← e1, hα]; field_simp
      have e5 : S t * S t * (N * (2 * g * 1)) * E⁻¹ = 2 * g * (S t ^ 2 * N * E⁻¹) := by ring
      rw [e5, e4, hZ]; ring
    have e6 : ((((g - α) * S t * S t + S t * ((g - α) * S t)) * D (2 * g * t) +
        S t * S t * (N * (2 * g * 1))) * E⁻¹ + S t * S t * D (2 * g * t) * (E⁻¹ * (-(2 * g) * 1))) =
        -(2 * α) * Z := by rw [← e3]; ring
    rw [e6]
    have : 0 ≤ α * Z ^ 2 := by positivity
    nlinarith)
  have hE' : Real.exp (-(2 * g) * τ) = (Real.exp (2 * g * τ))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hE'] at key
  have := Real.exp_pos (2 * g * τ)
  field_simp at key
  simp only [D] at key ⊢
  linarith

/-- `A²` in closed form. -/
theorem sq_eq_of_closed {S T S₀ T₀ ρ x : ℝ} (hS₀ : 0 < S₀) (hD : 0 < ricDen ρ S₀ T₀ x)
    (h1 : T * S₀ * Real.exp x = S * T₀) (h2 : S ^ 2 * ricDen ρ S₀ T₀ x = 4 * ρ * S₀ ^ 2 * Real.exp x) :
    ((S + T) / 2) ^ 2 = ρ * (ricNum S₀ T₀ x / ricDen ρ S₀ T₀ x) ∧
    (S + T) / 2 * ((S - T) / 2) =
      ρ * ((S₀ ^ 2 * Real.exp x - T₀ ^ 2 * Real.exp (-x)) / ricDen ρ S₀ T₀ x) := by
  have hE := Real.exp_pos x
  rw [ricNum, Real.exp_neg]
  set E := Real.exp x
  set D := ricDen ρ S₀ T₀ x
  have hT : T = S * T₀ / (S₀ * E) := by field_simp; linarith
  have hS : S ^ 2 = 4 * ρ * S₀ ^ 2 * E / D := by field_simp; linarith
  constructor
  · calc ((S + T) / 2) ^ 2 = S ^ 2 * (1 + T₀ / (S₀ * E)) ^ 2 / 4 := by rw [hT]; field_simp; ring
      _ = _ := by rw [hS]; field_simp; ring
  · calc (S + T) / 2 * ((S - T) / 2) = S ^ 2 * (1 - (T₀ / (S₀ * E)) ^ 2) / 4 := by
          rw [hT]; field_simp; ring
      _ = _ := by rw [hS]; field_simp

/-- `A² ≤ ρ` if it holds initially. -/
theorem ricNum_le {S₀ T₀ ρ x : ℝ} (hS : 0 ≤ S₀) (hT : 0 ≤ T₀) (hx : 0 ≤ x)
    (h : ((S₀ + T₀) / 2) ^ 2 ≤ ρ) : ricNum S₀ T₀ x ≤ ricDen ρ S₀ T₀ x := by
  unfold ricNum ricDen
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 0 ≤ 2 * S₀ * T₀ * x := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg T₀)]

/-- `A² ≥ ρ A₀² / (2 + A₀²)` as soon as `e^{x/2} ≥ ρ`. -/
theorem le_ricNum {S₀ T₀ ρ E x : ℝ} (hT : 0 ≤ T₀) (hTS : T₀ ≤ S₀) (hx : 0 ≤ x)
    (hE : E = Real.exp (x / 2)) (h : ((S₀ + T₀) / 2) ^ 2 ≤ ρ) (hρ : ρ ≤ E) :
    ((S₀ + T₀) / 2) ^ 2 * ricDen ρ S₀ T₀ x ≤ (2 + ((S₀ + T₀) / 2) ^ 2) * ricNum S₀ T₀ x := by
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  have hE0 : 0 < E := by linarith
  have e1 : Real.exp x = E ^ 2 := by rw [hE, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-x) = E⁻¹ ^ 2 := by rw [Real.exp_neg, e1, inv_pow]
  have hxE : x = 2 * Real.log E := by rw [hE, Real.log_exp]; ring
  unfold ricNum ricDen
  rw [e1, e2]
  set R := ((S₀ + T₀) / 2) ^ 2 with hR
  set F := E⁻¹
  have hF : 0 < F := inv_pos.2 hE0
  have hEF : E * F = 1 := mul_inv_cancel₀ hE0.ne'
  have hST : S₀ * T₀ ≤ R := by rw [hR]; nlinarith [sq_nonneg (S₀ - T₀)]
  -- `S₀ E + T₀ / E ≥ A₀ (E + 1/E)`
  have h1 : R * (E + F) ^ 2 ≤ (S₀ * E + T₀ * F) ^ 2 := by
    have h2 : (S₀ + T₀) / 2 * (E + F) ≤ S₀ * E + T₀ * F := by
      have : F ≤ E := (inv_le_one_of_one_le₀ hE1).trans hE1
      nlinarith [mul_nonneg (sub_nonneg.2 hTS) (sub_nonneg.2 this)]
    calc R * (E + F) ^ 2 = ((S₀ + T₀) / 2 * (E + F)) ^ 2 := by rw [hR]; ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h2 2
  have h3 : S₀ ^ 2 * E ^ 2 + 2 * S₀ * T₀ + T₀ ^ 2 * F ^ 2 = (S₀ * E + T₀ * F) ^ 2 := by
    calc _ = S₀ ^ 2 * E ^ 2 + 2 * S₀ * T₀ * (E * F) + T₀ ^ 2 * F ^ 2 := by rw [hEF]; ring
      _ = _ := by ring
  -- the scalar inequality `E² + 2 ≥ 2 E + S₀ T₀ (x - 1)`
  have h4 : 2 * E + S₀ * T₀ * (x - 1) ≤ E ^ 2 + 2 := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have : 0 ≤ S₀ * T₀ * (1 - x) := mul_nonneg (mul_nonneg (hT.trans hTS) hT) (by linarith)
      nlinarith [sq_nonneg (E - 1)]
    · have h5 : S₀ * T₀ * (x - 1) ≤ E * (x - 1) := by
        have : S₀ * T₀ ≤ E := hST.trans (h.trans hρ)
        gcongr
      have h6 : Real.log E ≤ E * (37 / 100) := by
        have h7 := Real.log_le_sub_one_of_pos (show 0 < E * Real.exp (-1) by positivity)
        rw [Real.log_mul hE0.ne' (Real.exp_pos _).ne', Real.log_exp] at h7
        have h8 : Real.exp (-1) ≤ 37 / 100 := by
          rw [Real.exp_neg]
          exact (inv_anti₀ (by norm_num) Real.exp_one_gt_d9.le).trans (by norm_num)
        nlinarith
      rw [hxE] at h5 ⊢
      nlinarith [sq_nonneg (E - 2), mul_le_mul_of_nonneg_left h6 hE0.le]
  have h9 : R * 4 * ρ ≤ R * 4 * E := by gcongr
  have h10 : 0 ≤ R := sq_nonneg _
  have h11 := mul_le_mul_of_nonneg_left h4 h10
  have h12 : 0 ≤ R * (S₀ ^ 2 - T₀ ^ 2) := mul_nonneg h10 (by nlinarith)
  have h13 : 0 ≤ R * (T₀ ^ 2 * F ^ 2) := by positivity
  have h14 : 0 ≤ R * F ^ 2 := by positivity
  have h15 : R * (E + F) ^ 2 = R * E ^ 2 + 2 * R + R * F ^ 2 := by
    calc _ = R * E ^ 2 + 2 * R * (E * F) + R * F ^ 2 := by ring
      _ = _ := by rw [hEF]; ring
  rw [h15, ← h3] at h1
  linarith

end ShallowRelu
