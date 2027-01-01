import ShallowRelu.Groups

/-! # Theorem 2: phase transitions -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

/-- The normalized loss of a group, `2 Lʲ / ‖Dⱼ‖²`, at the reduced time `x`. -/
noncomputable def prof (ρ S T x : ℝ) : ℝ :=
  1 - 2 * ((S ^ 2 * Real.exp x - T ^ 2 * Real.exp (-x)) / ricDen ρ S T x) +
    (ricNum S T x / ricDen ρ S T x) ^ 2

/-- The normalized loss is close to `1 / (1 + v)²` with `v = S² e^x / (4ρ)`. -/
theorem abs_prof_sub_le {ρ S T x : ℝ} (hρ : 0 < ρ) (hT : 0 ≤ T) (hTS : T ≤ S) (hx : 0 ≤ x) :
    |prof ρ S T x - (1 / (1 + S ^ 2 * Real.exp x / (4 * ρ))) ^ 2| ≤
      2 * S ^ 2 * ((1 + x) / ρ) * (4 + 2 * S ^ 2 * ((1 + x) / ρ)) := by
  have hS : 0 ≤ S := hT.trans hTS
  set v := S ^ 2 * Real.exp x / (4 * ρ) with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : S ^ 2 * Real.exp x = 4 * ρ * v := by rw [hv]; field_simp
  set F := Real.exp (-x)
  have hF0 : 0 < F := Real.exp_pos _
  have hF1 : F ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set B := ricDen ρ S T x with hB
  have hB1 : 4 * ρ ≤ B := four_mul_le_ricDen hS hT hx
  have hB0 : 0 < B := by linarith
  set e := -S ^ 2 + T ^ 2 * (1 - F) + 2 * S * T * x with he
  have hBe : B = 4 * ρ * (1 + v) + e := by rw [hB, ricDen, he]; linarith
  set w := v / (1 + v) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hw2 : 1 / (1 + v) = 1 - w := by rw [hw]; field_simp; ring
  have hwv : w * (1 + v) = v := by rw [hw]; field_simp
  have hTS2 : T ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hT hTS 2
  have hTS3 : S * T ≤ S ^ 2 := by rw [pow_two]; gcongr
  have hTF : 0 ≤ T ^ 2 * F := by positivity
  have hTF1 : T ^ 2 * F ≤ S ^ 2 := by nlinarith [sq_nonneg T]
  have hSTx : 0 ≤ S * T * x := by positivity
  have hSTx1 : S * T * x ≤ S ^ 2 * x := by gcongr
  have he1 : |w * e| ≤ S ^ 2 * (2 + 2 * x) := by
    rw [abs_mul, abs_of_nonneg hw0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hw1).trans ?_
    rw [abs_le, he]; constructor <;> nlinarith [sq_nonneg T, sq_nonneg S]
  set η := 2 * S ^ 2 * ((1 + x) / ρ)
  have hη : 0 ≤ η := by positivity
  have hηB : S ^ 2 * (8 + 8 * x) ≤ η * B := by
    calc S ^ 2 * (8 + 8 * x) = η * (4 * ρ) := by simp only [η]; field_simp; ring
      _ ≤ _ := by gcongr
  have hP : |(S ^ 2 * Real.exp x - T ^ 2 * F) / B - w| ≤ η := by
    have : (S ^ 2 * Real.exp x - T ^ 2 * F) / B - w = (-(T ^ 2 * F) - w * e) / B := by
      rw [eq_div_iff hB0.ne', sub_mul, div_mul_cancel₀ _ hB0.ne', hBe, hv1]
      linear_combination (-(4 * ρ)) * hwv
    rw [this, abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
    refine le_trans ?_ hηB
    have := abs_le.1 he1
    have := mul_nonneg (sq_nonneg S) hx
    rw [abs_le]; constructor <;> nlinarith
  have hQ : |ricNum S T x / B - w| ≤ η := by
    have : ricNum S T x / B - w = (2 * S * T + T ^ 2 * F - w * e) / B := by
      rw [eq_div_iff hB0.ne', sub_mul, div_mul_cancel₀ _ hB0.ne', hBe, ricNum, hv1]
      linear_combination (-(4 * ρ)) * hwv
    rw [this, abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
    refine le_trans ?_ hηB
    have := abs_le.1 he1
    have := mul_nonneg (sq_nonneg S) hx
    have : 0 ≤ S * T := by positivity
    rw [abs_le]; constructor <;> nlinarith
  rw [hw2, prof]
  set P := (S ^ 2 * Real.exp x - T ^ 2 * F) / B
  set Q := ricNum S T x / B
  have e1 : 1 - 2 * P + Q ^ 2 - (1 - w) ^ 2 = -2 * (P - w) + (Q - w) * ((Q - w) + 2 * w) := by ring
  rw [e1]
  calc _ ≤ |-2 * (P - w)| + |(Q - w) * ((Q - w) + 2 * w)| := abs_add_le _ _
    _ ≤ 2 * η + η * (η + 2) := by
        rw [abs_mul, abs_mul (Q - w)]
        have h1 : |Q - w + 2 * w| ≤ η + 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * w)]; linarith
        have h2 : |(-2 : ℝ)| = 2 := by norm_num
        rw [h2]
        gcongr
    _ = _ := by ring

section Sequences
variable {D L S T : ℕ → ℝ} {Dinf m M : ℝ}

/-- Data of a sequence of groups: `D` is the size of the group, `L = log(p √k)`. -/
structure IsGroupSeq (D L S T : ℕ → ℝ) (Dinf m M : ℝ) : Prop where
  D_tendsto : Tendsto D atTop (𝓝 Dinf)
  D_pos : 0 < Dinf
  L_tendsto : Tendsto L atTop atTop
  m_pos : 0 < m
  bounds : ∀ᶠ k in atTop, m ≤ S k ∧ S k ≤ M ∧ 0 ≤ T k ∧ T k ≤ S k

theorem IsGroupSeq.prof_sub (h : IsGroupSeq D L S T Dinf m M) {τ : ℕ → ℝ} {τ₁ : ℝ}
    (hτ : ∀ᶠ k in atTop, 0 ≤ τ k ∧ τ k ≤ τ₁) :
    Tendsto (fun k ↦ prof (D k * Real.exp (L k)) (S k) (T k) (τ k * (D k * L k)) -
      (1 / (1 + S k ^ 2 * Real.exp (τ k * (D k * L k)) / (4 * (D k * Real.exp (L k))))) ^ 2)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun k ↦ (D k)⁻¹ * Real.exp (-L k) + τ₁ * (L k ^ 1 * Real.exp (-L k))) atTop
      (𝓝 (Dinf⁻¹ * 0 + τ₁ * 0)) := by
    refine ((h.D_tendsto.inv₀ h.D_pos.ne').mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h.L_tendsto)).add (Tendsto.const_mul _ ?_)
    exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h.L_tendsto
  rw [mul_zero, mul_zero, add_zero] at h1
  set g : ℕ → ℝ := fun k ↦ (D k)⁻¹ * Real.exp (-L k) + τ₁ * (L k ^ 1 * Real.exp (-L k))
  have h2 : Tendsto (fun k ↦ 2 * M ^ 2 * g k * (4 + 2 * M ^ 2 * g k)) atTop
      (𝓝 (2 * M ^ 2 * 0 * (4 + 2 * M ^ 2 * 0))) :=
    (h1.const_mul _).mul ((h1.const_mul _).const_add _)
  rw [mul_zero, zero_mul] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hτ, h.bounds, h.D_tendsto.eventually (lt_mem_nhds h.D_pos),
    h.L_tendsto.eventually_ge_atTop 0] with k h3 h4 h5 h6
  have hE := Real.exp_pos (L k)
  have hx : 0 ≤ τ k * (D k * L k) := mul_nonneg h3.1 (mul_nonneg h5.le h6)
  rw [Real.norm_eq_abs]
  refine (abs_prof_sub_le (by positivity) h4.2.2.1 h4.2.2.2 hx).trans ?_
  have hS0 : 0 ≤ S k := h4.2.2.1.trans h4.2.2.2
  have h7 : (1 + τ k * (D k * L k)) / (D k * Real.exp (L k)) ≤ g k := by
    have : (1 + τ k * (D k * L k)) / (D k * Real.exp (L k)) =
        (D k)⁻¹ * Real.exp (-L k) + τ k * (L k ^ 1 * Real.exp (-L k)) := by
      rw [Real.exp_neg]; field_simp
    rw [this]
    have h8 : 0 ≤ L k ^ 1 * Real.exp (-L k) := by positivity
    have := mul_le_mul_of_nonneg_right h3.2 h8
    simp only [g]; linarith
  have h8 : 0 ≤ (1 + τ k * (D k * L k)) / (D k * Real.exp (L k)) := by positivity
  have h9 : 0 ≤ g k := h8.trans h7
  have h10 : S k ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hS0 h4.2.1 2
  gcongr

/-- The step function: before `1/Dinf` nothing is learnt, after it everything is. -/
theorem IsGroupSeq.prof_tendsto (h : IsGroupSeq D L S T Dinf m M) {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≠ 1 / Dinf) :
    Tendsto (fun k ↦ prof (D k * Real.exp (L k)) (S k) (T k) (t * (D k * L k))) atTop
      (𝓝 (if t < 1 / Dinf then 1 else 0)) := by
  have h0 := h.prof_sub (τ := fun _ ↦ t) (τ₁ := t) (Eventually.of_forall fun _ ↦ ⟨ht, le_rfl⟩)
  have hexp : Tendsto (fun k ↦ t * D k - 1) atTop (𝓝 (t * Dinf - 1)) :=
    (h.D_tendsto.const_mul t).sub_const 1
  have hv : ∀ᶠ k in atTop, S k ^ 2 * Real.exp (t * (D k * L k)) / (4 * (D k * Real.exp (L k))) =
      S k ^ 2 * (4 * D k)⁻¹ * Real.exp ((t * D k - 1) * L k) := by
    filter_upwards [h.D_tendsto.eventually (lt_mem_nhds h.D_pos)] with k h5
    rw [show (t * D k - 1) * L k = t * (D k * L k) - L k by ring, Real.exp_sub]
    field_simp
  have hDinv : Tendsto (fun k ↦ (4 * D k)⁻¹) atTop (𝓝 (4 * Dinf)⁻¹) :=
    (h.D_tendsto.const_mul 4).inv₀ (by have := h.D_pos; positivity)
  have hDi : 0 < (4 * Dinf)⁻¹ := by have := h.D_pos; positivity
  have key : Tendsto (fun k ↦ (1 / (1 + S k ^ 2 * Real.exp (t * (D k * L k)) /
      (4 * (D k * Real.exp (L k))))) ^ 2) atTop (𝓝 (if t < 1 / Dinf then 1 else 0)) := by
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · rw [ite_eq_left hlt]
      have hneg : t * Dinf - 1 < 0 := by rw [lt_div_iff₀ h.D_pos] at hlt; linarith
      have h3 : Tendsto (fun k ↦ Real.exp ((t * D k - 1) * L k)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (hexp.neg_mul_atTop hneg h.L_tendsto)
      have h4 : Tendsto (fun k ↦ S k ^ 2 * Real.exp (t * (D k * L k)) /
          (4 * (D k * Real.exp (L k)))) atTop (𝓝 0) := by
        have h5 : Tendsto (fun k ↦ M ^ 2 * (4 * D k)⁻¹ * Real.exp ((t * D k - 1) * L k)) atTop
            (𝓝 (M ^ 2 * (4 * Dinf)⁻¹ * 0)) := (hDinv.const_mul _).mul h3
        rw [mul_zero] at h5
        refine squeeze_zero' ?_ ?_ h5
        · filter_upwards [h.D_tendsto.eventually (lt_mem_nhds h.D_pos)] with k h6
          positivity
        · filter_upwards [hv, h.bounds, h.D_tendsto.eventually (lt_mem_nhds h.D_pos)] with k h6 h7 h8
          rw [h6]
          have h10 : S k ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (h7.2.2.1.trans h7.2.2.2) h7.2.1 2
          gcongr
      have h5 := ((tendsto_const_nhds (x := (1 : ℝ))).div (h4.const_add 1) (by norm_num)).pow 2
      simpa using h5
    · rw [ite_eq_right (not_lt.2 hgt.le)]
      have hpos : 0 < t * Dinf - 1 := by rw [div_lt_iff₀ h.D_pos] at hgt; linarith
      have h3 : Tendsto (fun k ↦ Real.exp ((t * D k - 1) * L k)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (hexp.pos_mul_atTop hpos h.L_tendsto)
      have h4 : Tendsto (fun k ↦ S k ^ 2 * Real.exp (t * (D k * L k)) /
          (4 * (D k * Real.exp (L k)))) atTop atTop := by
        have h5 : Tendsto (fun k ↦ m ^ 2 * (4 * D k)⁻¹ * Real.exp ((t * D k - 1) * L k)) atTop
            atTop := (hDinv.const_mul _).pos_mul_atTop
              (mul_pos (pow_pos h.m_pos 2) hDi) h3
        refine tendsto_atTop_mono' _ ?_ h5
        filter_upwards [hv, h.bounds, h.D_tendsto.eventually (lt_mem_nhds h.D_pos)] with k h6 h7 h8
        rw [h6]
        have h10 : m ^ 2 ≤ S k ^ 2 := pow_le_pow_left₀ h.m_pos.le h7.1 2
        gcongr
      have h5 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_left _ 1 h4)).pow 2
      simpa using h5
  have := h0.add key
  simpa using this

/-- The reduced time at which the normalized loss is `ε`. -/
theorem IsGroupSeq.crossing (h : IsGroupSeq D L S T Dinf m M) {ε τ₁ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {τ : ℕ → ℝ} (hτ : ∀ᶠ k in atTop, 0 ≤ τ k ∧ τ k ≤ τ₁)
    (hprof : ∀ᶠ k in atTop, prof (D k * Real.exp (L k)) (S k) (T k) (τ k * (D k * L k)) = ε) :
    ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 (Real.log (1 / √ε - 1))) ∧
      ∀ᶠ k in atTop, τ k * (D k * L k) = l k + (Real.log 4 + Real.log (D k) - 2 * Real.log (S k)) + L k := by
  set v : ℕ → ℝ := fun k ↦ S k ^ 2 * Real.exp (τ k * (D k * L k)) / (4 * (D k * Real.exp (L k)))
  have hv0 : ∀ᶠ k in atTop, 0 < v k := by
    filter_upwards [h.bounds, h.D_tendsto.eventually (lt_mem_nhds h.D_pos)] with k h1 h2
    have := h.m_pos.trans_le h1.1
    positivity
  have h1 : Tendsto (fun k ↦ (1 / (1 + v k)) ^ 2) atTop (𝓝 ε) := by
    have h2 := (tendsto_const_nhds (x := ε)).sub (h.prof_sub hτ)
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hprof] with k h3
    rw [h3]; ring
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε
  have h2 : Tendsto v atTop (𝓝 (1 / √ε - 1)) := by
    have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).div h1.sqrt hsε.ne').sub_const 1
    refine h3.congr' ?_
    filter_upwards [hv0] with k h4
    simp only [Pi.div_apply]
    rw [Real.sqrt_sq (by positivity)]; field_simp; ring
  have hpos : 0 < 1 / √ε - 1 := by
    have : √ε < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    rw [sub_pos, lt_div_iff₀ hsε]; linarith
  refine ⟨fun k ↦ Real.log (v k), h2.log hpos.ne', ?_⟩
  filter_upwards [h.bounds, h.D_tendsto.eventually (lt_mem_nhds h.D_pos)] with k h1 h2
  have hS := h.m_pos.trans_le h1.1
  simp only [v]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, Real.log_pow]
  push_cast; ring

theorem IsGroupSeq.time_tendsto (h : IsGroupSeq D L S T Dinf m M) {τ l : ℕ → ℝ} {l₀ : ℝ}
    (hl : Tendsto l atTop (𝓝 l₀)) (he : ∀ᶠ k in atTop, τ k * (D k * L k) =
      l k + (Real.log 4 + Real.log (D k) - 2 * Real.log (S k)) + L k) :
    Tendsto τ atTop (𝓝 (1 / Dinf)) := by
  have hLi : Tendsto (fun k ↦ (L k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h.L_tendsto
  have h1 : Tendsto (fun k ↦ (l k + Real.log 4 + Real.log (D k)) * (L k)⁻¹) atTop (𝓝 0) := by
    have := ((hl.add_const (Real.log 4)).add (h.D_tendsto.log h.D_pos.ne')).mul hLi
    rwa [mul_zero] at this
  have h2 : Tendsto (fun k ↦ Real.log (S k) * (L k)⁻¹) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k ↦ (|Real.log m| + |Real.log M|) * (L k)⁻¹) atTop
        (𝓝 ((|Real.log m| + |Real.log M|) * 0)) := hLi.const_mul _
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [h.bounds, h.L_tendsto.eventually_gt_atTop 0] with k h4 h5
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h5)]
    gcongr
    have h6 := Real.log_le_log h.m_pos h4.1
    have h7 := Real.log_le_log (h.m_pos.trans_le h4.1) h4.2.1
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log m), abs_nonneg (Real.log M)]
    · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log m)]
  have h3 := ((h1.sub (h2.const_mul 2)).add_const 1).mul (h.D_tendsto.inv₀ h.D_pos.ne')
  rw [mul_zero, sub_zero, zero_add, one_mul, ← one_div] at h3
  refine h3.congr' ?_
  filter_upwards [he, h.L_tendsto.eventually_gt_atTop 0,
    h.D_tendsto.eventually (lt_mem_nhds h.D_pos)] with k h4 h5 h6
  have : τ k = (l k + (Real.log 4 + Real.log (D k) - 2 * Real.log (S k)) + L k) / (D k * L k) := by
    rw [← h4]; field_simp
  rw [this]; field_simp; ring

end Sequences

/-! ### Change of time -/

/-- `log(p √k)`. -/
noncomputable def logScale (p k : ℕ) : ℝ := Real.log ((p * k : ℕ) * p) / 2

theorem sqrt_scale (p k : ℕ) : √((p * k : ℕ) * p) = p * √k := by
  rw [show ((p * k : ℕ) : ℝ) * p = p ^ 2 * k by push_cast; ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

theorem exp_logScale {p k : ℕ} (hp : 0 < p) (hk : 0 < k) : Real.exp (logScale p k) = p * √k := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < (p * k : ℕ) := by exact_mod_cast Nat.mul_pos hp hk
  rw [logScale, Real.exp_half, Real.exp_log (by positivity), sqrt_scale]

theorem logScale_tendsto {p : ℕ} (hp : 0 < p) : Tendsto (logScale p) atTop atTop := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : Tendsto (fun k : ℕ ↦ ((p * k : ℕ) : ℝ) * p) atTop atTop := by
    have : (fun k : ℕ ↦ ((p * k : ℕ) : ℝ) * p) = fun k : ℕ ↦ (p * p : ℝ) * k := by
      ext k; push_cast; ring
    rw [this]; exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  exact (Real.tendsto_log_atTop.comp h1).atTop_div_const (by norm_num)

theorem scaled_time {p k : ℕ} (hp : 0 < p) (hk : 0 < k) (y : Fin p × Fin k → ℝ) (j : Fin p) (t : ℝ) :
    2 * (groupNorm y j / (p * k : ℕ)) * (t * timeUnit p k) = t * (groupSize y j * logScale p k) ∧
    p * groupNorm y j = groupSize y j * Real.exp (logScale p k) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk'.le
  have hsk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk'
  rw [exp_logScale hp hk, groupNorm_eq hk]
  constructor
  · rw [timeUnit, sqrt_scale, logScale]
    set l := Real.log (((p * k : ℕ) : ℝ) * p)
    push_cast
    calc _ = t * groupSize y j * l / 2 * (√(k : ℝ) ^ 2 * p / (p * k)) := by ring
      _ = _ := by rw [hsk]; field_simp
  · ring

set_option maxHeartbeats 2000000 in
theorem theorem2 : Theorem2 := by
  intro p d x y sgn θ s cy Cy m M Dinf hp hcy hm hy hf hr hg hnorm hD
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  -- parameters of the explicit solution
  have hex : ∀ k, 0 < k → ∀ j, ∃ S₀ T₀ : ℝ, 0 ≤ T₀ ∧ T₀ ≤ S₀ ∧ (S₀ + T₀) / 2 =
      normPlus (x k) (θ k 0 j).2 ∧ ∀ t, 0 ≤ t → groupLoss (x k) (y k) (θ k (t * timeUnit p k)) j =
        groupSize (y k) j ^ 2 / 2 * prof (groupSize (y k) j * Real.exp (logScale p k)) S₀ T₀
          (t * (groupSize (y k) j * logScale p k)) := by
    intro k hk j
    obtain ⟨S₀, T₀, h1, h2, h3, h4, h5⟩ := group_solution (hf k) (hr k) (hg k) hp hk j
    refine ⟨S₀, T₀, h2, h3, h4, fun t ht ↦ ?_⟩
    have htu : 0 ≤ timeUnit p k := by
      unfold timeUnit
      have : (1 : ℝ) ≤ (p * k : ℕ) * p := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hp hk) hp
      have := Real.log_nonneg this
      positivity
    have h6 := (h5 _ (mul_nonneg ht htu)).2
    obtain ⟨e1, e2⟩ := scaled_time hp hk (y k) j t
    rw [e1, e2] at h6
    exact h6
  choose! S₀ T₀ hST using hex
  have hsize : ∀ k, 0 < k → ∀ j, cy ≤ groupSize (y k) j := by
    intro k hk j
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    apply Real.le_sqrt_of_sq_le
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk']
    calc cy ^ 2 * k = ∑ _i : Fin k, cy ^ 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (y k (j, i))]; exact pow_le_pow_left₀ hcy.le (hy k _).1 2
  have hDpos : ∀ j, 0 < Dinf j := fun j ↦ hcy.trans_le (ge_of_tendsto (hD j) (by
    filter_upwards [eventually_gt_atTop 0] with k hk using hsize k hk j))
  have hseq : ∀ j, IsGroupSeq (fun k ↦ groupSize (y k) j) (logScale p) (fun k ↦ S₀ k j)
      (fun k ↦ T₀ k j) (Dinf j) m (2 * M) := by
    intro j
    refine ⟨hD j, hDpos j, logScale_tendsto hp, hm, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨h1, h2, h3, -⟩ := hST k hk j
    obtain ⟨h4, h5⟩ := hnorm k j hk
    exact ⟨by linarith, by linarith, h1, h2⟩
  have hgl : ∀ j t, 0 ≤ t → t ≠ 1 / Dinf j →
      Tendsto (fun k ↦ groupLoss (x k) (y k) (θ k (t * timeUnit p k)) j) atTop
        (𝓝 (Dinf j ^ 2 / 2 * if t < 1 / Dinf j then 1 else 0)) := by
    intro j t ht ht1
    refine ((((hD j).pow 2).div_const 2).mul ((hseq j).prof_tendsto ht ht1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact ((hST k hk j).2.2.2 t ht).symm
  constructor
  · intro t ht ht1
    have h1 := (tendsto_finsetSum Finset.univ fun j _ ↦ hgl j t ht (ht1 j)).const_mul (1 / (p : ℝ))
    have e : 1 / (2 * p) * ∑ j, (if t < 1 / Dinf j then Dinf j ^ 2 else 0) =
        1 / (p : ℝ) * ∑ j, Dinf j ^ 2 / 2 * (if t < 1 / Dinf j then 1 else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [e]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [loss, groupLoss, Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; field_simp
  · intro j
    set τ₁ := 2 / Dinf j
    have hτ₁ : 0 < τ₁ := by have := hDpos j; positivity
    -- a time at which the normalized loss is `ε`
    have hcross : ∀ ε, 0 < ε → ε < 1 → ∀ᶠ k in atTop, ∃ τ, 0 ≤ τ ∧ τ ≤ τ₁ ∧
        groupLoss (x k) (y k) (θ k (τ * timeUnit p k)) j = ε / 2 * groupSize (y k) j ^ 2 := by
      intro ε hε hε1
      have h0 := (hseq j).prof_tendsto (t := 0) le_rfl (by have := hDpos j; positivity)
      have h1 := (hseq j).prof_tendsto (t := τ₁) hτ₁.le (by
        have := hDpos j
        simp only [τ₁]; intro h; field_simp at h; norm_num at h)
      rw [ite_eq_left (by have := hDpos j; positivity)] at h0
      rw [ite_eq_right (by
        have := hDpos j
        simp only [τ₁, not_lt]; gcongr; norm_num)] at h1
      filter_upwards [eventually_gt_atTop 0, h0.eventually (lt_mem_nhds hε1),
        h1.eventually (gt_mem_nhds hε)] with k hk h2 h3
      obtain ⟨-, -, -, h4⟩ := hST k hk j
      have hDk : 0 < groupSize (y k) j := hcy.trans_le (hsize k hk j)
      have htu : 0 ≤ timeUnit p k := by
        unfold timeUnit
        have : (1 : ℝ) ≤ (p * k : ℕ) * p := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hp hk) hp
        have := Real.log_nonneg this
        positivity
      have hcont : ContinuousOn (fun τ ↦ groupLoss (x k) (y k) (θ k (τ * timeUnit p k)) j)
          (Icc 0 τ₁) := by
        unfold groupLoss
        have h7 : ∀ i, ContinuousOn (fun τ ↦ residual (x k) (y k) (θ k (τ * timeUnit p k)) (j, i))
            (Icc 0 τ₁) := by
          intro i
          have h5 : ContinuousOn (fun t ↦ residual (x k) (y k) (θ k t) (j, i))
              (Icc 0 (τ₁ * timeUnit p k)) := by
            have h6 : 0 ≤ τ₁ * timeUnit p k := by positivity
            have := ((hf k).ac_residual (j, i) h6).continuousOn
            rwa [uIcc_of_le h6] at this
          exact h5.comp (f := fun τ ↦ τ * timeUnit p k) (by fun_prop) fun τ hτ ↦
            ⟨mul_nonneg hτ.1 htu, mul_le_mul_of_nonneg_right hτ.2 htu⟩
        have h8 : ContinuousOn (fun τ ↦ ∑ i,
            residual (x k) (y k) (θ k (τ * timeUnit p k)) (j, i) ^ 2) (Icc 0 τ₁) :=
          continuousOn_finsetSum _ fun i _ ↦ (h7 i).fun_pow 2
        exact continuousOn_const.mul h8
      have h5 := intermediate_value_Icc' hτ₁.le hcont
      obtain ⟨τ, hτ, h6⟩ := h5 (show ε / 2 * groupSize (y k) j ^ 2 ∈ _ from ⟨by
        rw [h4 τ₁ hτ₁.le]
        have := mul_le_mul_of_nonneg_left h3.le (by positivity : 0 ≤ groupSize (y k) j ^ 2 / 2)
        linarith, by
        rw [h4 0 le_rfl]
        have := mul_le_mul_of_nonneg_left h2.le (by positivity : 0 ≤ groupSize (y k) j ^ 2 / 2)
        linarith⟩)
      exact ⟨τ, hτ.1, hτ.2, h6⟩
    classical
    set τ : ℝ → ℕ → ℝ := fun ε k ↦ if h : ∃ τ, 0 ≤ τ ∧ τ ≤ τ₁ ∧
        groupLoss (x k) (y k) (θ k (τ * timeUnit p k)) j = ε / 2 * groupSize (y k) j ^ 2
      then h.choose else 0
    have hτ : ∀ ε, 0 < ε → ε < 1 → ∀ᶠ k in atTop, 0 ≤ τ ε k ∧ τ ε k ≤ τ₁ ∧
        groupLoss (x k) (y k) (θ k (τ ε k * timeUnit p k)) j = ε / 2 * groupSize (y k) j ^ 2 := by
      intro ε hε hε1
      filter_upwards [hcross ε hε hε1] with k hk
      simp only [τ, dite_eq_left hk]
      exact hk.choose_spec
    have hlim : ∀ ε, 0 < ε → ε < 1 → ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 (Real.log (1 / √ε - 1))) ∧
        ∀ᶠ k in atTop, τ ε k * (groupSize (y k) j * logScale p k) =
          l k + (Real.log 4 + Real.log (groupSize (y k) j) - 2 * Real.log (S₀ k j)) + logScale p k := by
      intro ε hε hε1
      refine (hseq j).crossing (τ₁ := τ₁) hε hε1 ((hτ ε hε hε1).mono fun k h ↦ ⟨h.1, h.2.1⟩) ?_
      filter_upwards [hτ ε hε hε1, eventually_gt_atTop 0] with k h1 hk
      have h2 := (hST k hk j).2.2.2 _ h1.1
      rw [h1.2.2] at h2
      have hDk : 0 < groupSize (y k) j ^ 2 / 2 := by
        have := hcy.trans_le (hsize k hk j); positivity
      have h3 : groupSize (y k) j ^ 2 / 2 * ε = groupSize (y k) j ^ 2 / 2 * prof _ _ _ _ :=
        (by ring : _ = ε / 2 * groupSize (y k) j ^ 2).trans h2
      exact (mul_left_cancel₀ hDk.ne' h3).symm
    have htu : ∀ᶠ k in atTop, 0 < timeUnit p k := by
      filter_upwards [(logScale_tendsto hp).eventually_gt_atTop 0, eventually_gt_atTop 0] with k h1 hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [timeUnit, sqrt_scale]
      have : 0 < Real.log (((p * k : ℕ) : ℝ) * p) := by unfold logScale at h1; linarith
      positivity
    refine ⟨fun ε k ↦ τ ε k * timeUnit p k, fun ε hε hε1 ↦ ?_⟩
    obtain ⟨l, hl, hle⟩ := hlim ε hε hε1
    obtain ⟨l', hl', hle'⟩ := hlim (1 - ε) (by linarith) (by linarith)
    have t1 := (hseq j).time_tendsto hl hle
    have t2 := (hseq j).time_tendsto hl' hle'
    have hsε : 0 < √ε := Real.sqrt_pos.2 hε
    have hsε' : 0 < √(1 - ε) := Real.sqrt_pos.2 (by linarith)
    have hpos : ∀ δ : ℝ, 0 < δ → δ < 1 → 0 < 1 / √δ - 1 := by
      intro δ h0 h1
      have h2 : √δ < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
      rw [sub_pos, lt_div_iff₀ (Real.sqrt_pos.2 h0)]; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hτ ε hε hε1, htu] with k h1 h2
      exact ⟨mul_nonneg h1.1 h2.le, h1.2.2⟩
    · refine t1.congr' ?_
      filter_upwards [htu] with k h2
      field_simp
    · have h1 := t1.div t2 (by have := hDpos j; positivity)
      rw [div_self (by have := hDpos j; positivity)] at h1
      refine h1.congr' ?_
      filter_upwards [htu] with k h2
      simp only [Pi.div_apply]
      rw [mul_div_mul_right _ _ h2.ne']
    · have h1 : Tendsto (fun k ↦ (l k - l' k) * (groupSize (y k) j)⁻¹ *
          (2 - Real.log p * (logScale p k)⁻¹)) atTop (𝓝 ((Real.log (1 / √ε - 1) -
            Real.log (1 / √(1 - ε) - 1)) * (Dinf j)⁻¹ * (2 - Real.log p * 0))) :=
        ((hl.sub hl').mul ((hD j).inv₀ (hDpos j).ne')).mul
          (((tendsto_inv_atTop_zero.comp (logScale_tendsto hp)).const_mul _).const_sub 2)
      have e : (Real.log (1 / √ε - 1) - Real.log (1 / √(1 - ε) - 1)) * (Dinf j)⁻¹ *
          (2 - Real.log p * 0) = 2 / Dinf j * Real.log (windowConst ε) := by
        rw [windowConst, Real.log_div (hpos ε hε hε1).ne' (hpos (1 - ε) (by linarith) (by linarith)).ne']
        ring
      rw [e] at h1
      refine h1.congr' ?_
      filter_upwards [hle, hle', htu, (logScale_tendsto hp).eventually_gt_atTop 0,
        eventually_gt_atTop 0] with k g1 g2 g3 g4 hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hn : (0 : ℝ) < (p * k : ℕ) := by exact_mod_cast Nat.mul_pos hp hk
      have hDk : 0 < groupSize (y k) j := hcy.trans_le (hsize k hk j)
      have e1 : Real.log ((p * k : ℕ) : ℝ) = 2 * logScale p k - Real.log p := by
        rw [logScale, Real.log_mul hn.ne' hp'.ne']; ring
      have e2 : l k - l' k = (τ ε k - τ (1 - ε) k) * (groupSize (y k) j * logScale p k) := by
        rw [sub_mul, g1, g2]; ring
      rw [e1, e2, ← sub_mul, mul_div_cancel_right₀ _ g3.ne']
      field_simp
    · intro hε2
      have h1 := hpos (1 - ε) (by linarith) (by linarith)
      rw [windowConst, one_lt_div h1]
      have h2 : √ε < √(1 - ε) := Real.sqrt_lt_sqrt hε.le (by linarith)
      have := one_div_lt_one_div_of_lt hsε h2
      linarith

end ShallowRelu
