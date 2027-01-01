import ShallowRelu.Extinction

/-!
# The flow of one class of examples, after the extinction phase

For orthonormal inputs, once the wrong neurons are extinct, the examples with labels of a given sign interact only
with the neurons of that sign. `ClassFlow` records this system: `b j` is the size of the output weight of neuron
`j`, `u j i` its activation on example `i`, `A j` the examples it is active on, `e i` the size of the residual.
-/

open MeasureTheory Filter Topology Set
open scoped Classical

set_option linter.unusedSectionVars false

namespace ShallowRelu

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

structure ClassFlow (N P : ℝ) (I : Finset ι) (A : κ → Finset ι) (z : ι → ℝ) (b : κ → ℝ → ℝ)
    (u : κ → ι → ℝ → ℝ) (e : ι → ℝ → ℝ) (t₀ : ℝ) : Prop where
  N_pos : 0 < N
  P_pos : 0 < P
  start : 0 ≤ t₀
  card : (I.card : ℝ) ≤ N
  sub : ∀ j, A j ⊆ I
  z_pos : ∀ i ∈ I, 0 < z i
  res : ∀ t, t₀ ≤ t → ∀ i ∈ I, e i t = z i - (1 / P) * ∑ j with i ∈ A j, b j t * u j i t
  ac_b : ∀ j T, 0 ≤ T → AbsolutelyContinuousOnInterval (b j) 0 T
  ac_u : ∀ j i T, 0 ≤ T → AbsolutelyContinuousOnInterval (u j i) 0 T
  ac_e : ∀ i T, 0 ≤ T → AbsolutelyContinuousOnInterval (e i) 0 T
  ode_b : ∀ᵐ t, t₀ < t → ∀ j, (A j).Nonempty →
    HasDerivAt (b j) ((1 / N) * ∑ i ∈ A j, e i t * u j i t) t
  ode_u : ∀ᵐ t, t₀ < t → ∀ j, ∀ i ∈ A j,
    HasDerivAt (u j i) (b j t / N * e i t * (if 0 < u j i t then 1 else 0)) t
  b_pos : ∀ t, t₀ ≤ t → ∀ j, (A j).Nonempty → 0 < b j t
  u_nonneg : ∀ t, t₀ ≤ t → ∀ j i, 0 ≤ u j i t
  u_sq : ∀ t, t₀ ≤ t → ∀ j, (A j).Nonempty → ∑ i ∈ A j, u j i t ^ 2 ≤ b j t ^ 2

theorem ac_sub {f : ℝ → ℝ} {a c : ℝ} (hf : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval f 0 T) (ha : 0 ≤ a)
    (hac : a ≤ c) : AbsolutelyContinuousOnInterval f a c :=
  (hf c (ha.trans hac)).mono (by
    rw [uIcc_of_le hac, uIcc_of_le (ha.trans hac)]; exact Icc_subset_Icc_left ha)

theorem cont_of_ac {f : ℝ → ℝ} (hf : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval f 0 T) :
    ContinuousOn f (Ici 0) := by
  intro t ht
  have := (hf (t + 1) (by simp at ht; linarith)).continuousOn
  rw [uIcc_of_le (by simp at ht; linarith)] at this
  refine (this t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

/-- Continuity argument: finitely many functions stay positive if they are positive at the first time where one of
them could vanish. -/
theorem stay_pos {κ : Type*} [Finite κ] {f : κ → ℝ → ℝ} {a : ℝ} (hf : ∀ i, ContinuousOn (f i) (Ici a))
    (h : ∀ τ, a ≤ τ → (∀ t ∈ Ico a τ, ∀ i, 0 < f i t) → ∀ i, 0 < f i τ) : ∀ t, a ≤ t → ∀ i, 0 < f i t := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht, i, hi⟩ := hno
  set S : Set ℝ := ⋃ i, Icc a t ∩ f i ⁻¹' Iic 0
  have hS : IsClosed S := isClosed_iUnion_of_finite fun i ↦
    ((hf i).mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset hS (iUnion_subset fun i ↦ inter_subset_left)
  obtain ⟨τ, hτ, hmin⟩ := hc.exists_isLeast ⟨t, mem_iUnion.2 ⟨i, ⟨ht, le_rfl⟩, hi⟩⟩
  obtain ⟨k, hk, hk2⟩ := mem_iUnion.1 hτ
  refine absurd (h τ hk.1 (fun v hv l ↦ ?_) k) (not_lt.2 hk2)
  by_contra hlt
  exact absurd (hmin (mem_iUnion.2 ⟨l, ⟨hv.1, hv.2.le.trans hk.2⟩, not_lt.1 hlt⟩)) (not_le.2 hv.2)

theorem ac_abs {f : ℝ → ℝ} {a c : ℝ} (hf : AbsolutelyContinuousOnInterval f a c) :
    AbsolutelyContinuousOnInterval (fun t ↦ |f t|) a c :=
  (lipschitzWith_one_norm (E := ℝ)).comp_absolutelyContinuousOnInterval hf

/-- The derivative of `|f|`. -/
theorem ae_hasDerivAt_abs {f : ℝ → ℝ} (hf : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval f 0 T) :
    ∀ᵐ t, 0 < t → ∀ f', HasDerivAt f f' t → HasDerivAt (fun t ↦ |f t|) (SignType.sign (f t) * f') t := by
  have h1 : ∀ᵐ t, ∀ N : ℕ, t ∈ Ioo (0 : ℝ) N → ∀ u' σ, HasDerivAt f u' t → (0 < f t → σ = 1) →
      (f t < 0 → σ = 0) → HasDerivAt (fun τ ↦ relu (f τ)) (σ * u') t ∧ (f t = 0 → u' = 0) := by
    simp_rw [ae_all_iff]
    exact fun N ↦ ae_hasDerivAt_relu (hf N N.cast_nonneg)
  filter_upwards [h1] with t h1 ht f' hd
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have e : (fun t ↦ |f t|) = fun t ↦ 2 * relu (f t) - f t := by
    ext t; unfold relu
    rcases le_total 0 (f t) with h | h
    · rw [abs_of_nonneg h, max_eq_right h]; ring
    · rw [abs_of_nonpos h, max_eq_left h]; ring
  rw [e]
  rcases lt_trichotomy (f t) 0 with h | h | h
  · have := ((h1 N ⟨ht, hN⟩ f' 0 hd (fun h' ↦ by linarith) fun _ ↦ rfl).1.const_mul 2).fun_sub hd
    refine this.congr_deriv ?_
    rw [sign_neg h]; simp
  · have h2 := h1 N ⟨ht, hN⟩ f' 0 hd (fun h' ↦ by linarith) fun _ ↦ rfl
    refine ((h2.1.const_mul 2).fun_sub hd).congr_deriv ?_
    rw [h2.2 h]; simp
  · have := ((h1 N ⟨ht, hN⟩ f' 1 hd (fun _ ↦ rfl) fun h' ↦ by linarith).1.const_mul 2).fun_sub hd
    refine this.congr_deriv ?_
    rw [sign_pos h]; simp; ring

namespace ClassFlow
variable {N P : ℝ} {I : Finset ι} {A : κ → Finset ι} {z : ι → ℝ} {b : κ → ℝ → ℝ}
  {u : κ → ι → ℝ → ℝ} {e : ι → ℝ → ℝ} {t₀ : ℝ} (h : ClassFlow N P I A z b u e t₀)
include h

theorem restart {t₁ : ℝ} (ht : t₀ ≤ t₁) : ClassFlow N P I A z b u e t₁ :=
  { h with
    start := h.start.trans ht
    res := fun t h1 ↦ h.res t (ht.trans h1)
    ode_b := h.ode_b.mono fun _ h1 h2 ↦ h1 (ht.trans_lt h2)
    ode_u := h.ode_u.mono fun _ h1 h2 ↦ h1 (ht.trans_lt h2)
    b_pos := fun t h1 ↦ h.b_pos t (ht.trans h1)
    u_nonneg := fun t h1 ↦ h.u_nonneg t (ht.trans h1)
    u_sq := fun t h1 ↦ h.u_sq t (ht.trans h1) }

omit h in
theorem swap (hs : ∀ j, A j ⊆ I) (f : κ → ι → ℝ) :
    ∑ i ∈ I, ∑ j with i ∈ A j, f j i = ∑ j, ∑ i ∈ A j, f j i :=
  Finset.sum_comm' fun i j ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs j h, h⟩⟩

/-- The equation of the residuals, while the neurons are active. -/
theorem ode_e : ∀ᵐ t, t₀ < t → (∀ j, ∀ i ∈ A j, 0 < u j i t) → ∀ i ∈ I, HasDerivAt (e i)
    (-(1 / N) * ((1 / P) * ∑ j with i ∈ A j, b j t ^ 2) * e i t -
      (1 / N) * ((1 / P) * ∑ j with i ∈ A j, u j i t * ∑ k ∈ A j, e k t * u j k t)) t := by
  filter_upwards [h.ode_b, h.ode_u] with t h1 h2 ht hu i hi
  have h3 : ∀ j ∈ Finset.univ.filter (fun j ↦ i ∈ A j), HasDerivAt (fun t ↦ b j t * u j i t)
      (((1 / N) * ∑ k ∈ A j, e k t * u j k t) * u j i t + b j t * (b j t / N * e i t)) t := by
    intro j hj
    have hj := (Finset.mem_filter.1 hj).2
    have := h2 ht j i hj
    rw [ite_eq_left (hu j i hj), mul_one] at this
    exact (h1 ht j ⟨i, hj⟩).fun_mul this
  have h4 := ((HasDerivAt.fun_sum h3).const_mul (1 / P)).const_sub (z i)
  refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with τ hτ using h.res τ hτ.le i hi
  · have e1 : ∑ j with i ∈ A j, (((1 / N) * ∑ k ∈ A j, e k t * u j k t) * u j i t + b j t * (b j t / N * e i t)) =
        (1 / N) * e i t * ∑ j with i ∈ A j, b j t ^ 2 +
          (1 / N) * ∑ j with i ∈ A j, u j i t * ∑ k ∈ A j, e k t * u j k t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e1]; ring

theorem ode_sq : ∀ᵐ t, t₀ < t → (∀ j, ∀ i ∈ A j, 0 < u j i t) →
    HasDerivAt (fun t ↦ ∑ i ∈ I, e i t ^ 2) (-(2 / N) * (∑ i ∈ I, ((1 / P) * ∑ j with i ∈ A j, b j t ^ 2) *
      e i t ^ 2 + (1 / P) * ∑ j, (∑ k ∈ A j, e k t * u j k t) ^ 2)) t := by
  filter_upwards [h.ode_e] with t h1 ht hu
  refine (HasDerivAt.fun_sum fun i hi ↦ (h1 ht hu i hi).fun_pow 2).congr_deriv ?_
  have e1 : ∑ j, (∑ k ∈ A j, e k t * u j k t) ^ 2 =
      ∑ i ∈ I, e i t * ∑ j with i ∈ A j, u j i t * ∑ k ∈ A j, e k t * u j k t := by
    simp_rw [Finset.mul_sum (s := Finset.univ.filter _)]
    rw [swap h.sub fun j i ↦ e i t * (u j i t * ∑ k ∈ A j, e k t * u j k t)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [e1, Finset.mul_sum (s := I) (a := 1 / P), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  norm_num
  ring

omit h in
theorem ac_sq (he : ∀ i T, 0 ≤ T → AbsolutelyContinuousOnInterval (e i) 0 T) (T : ℝ) (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ I, e i t ^ 2) 0 T := by
  simp only [pow_two]
  exact ac_sum _ fun i _ ↦ (he i T hT).fun_mul (he i T hT)

/-- `|∑ₖ eₖ uⱼₖ| ≤ ‖e‖ bⱼ`. -/
theorem abs_drive_le {t : ℝ} (ht : t₀ ≤ t) (j : κ) (hj : (A j).Nonempty) :
    |∑ k ∈ A j, e k t * u j k t| ≤ √(∑ i ∈ I, e i t ^ 2) * b j t := by
  have hb := (h.b_pos t ht j hj).le
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have := h.u_sq t ht j hj
  have h2 : ∑ i ∈ A j, e i t ^ 2 ≤ ∑ i ∈ I, e i t ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (h.sub j) fun _ _ _ ↦ sq_nonneg _
  gcongr

/-- **Lock-in.** If all residuals are small compared with the weights, the weights hardly move any more and the
residuals decay at a rate of order `1/√N`. -/
theorem lock {s l Z c : ℝ} (hs : 0 < s) (hl : 0 ≤ l) (hZ : ∀ i ∈ I, z i ≤ Z) (hZ0 : 0 ≤ Z)
    (hS : ∀ i ∈ I, 4 * (s * √N) ≤ (1 / P) * ∑ j with i ∈ A j, b j t₀ ^ 2)
    (he : ∀ i ∈ I, |e i t₀| ≤ l) (hu : ∀ j, ∀ i ∈ A j, c / √N * b j t₀ ≤ u j i t₀)
    (hls : l ≤ s / 2) (hc : 4 / s * (l + l * Z / s) < c) :
    ∀ t, t₀ ≤ t → (∀ j, ∀ i ∈ A j, 0 < u j i t ∧ b j t₀ / 2 < b j t ∧ b j t < 2 * b j t₀) ∧
      ∑ i ∈ I, e i t ^ 2 ≤ (∑ i ∈ I, e i t₀ ^ 2) * Real.exp (-(2 * s / √N) * (t - t₀)) := by
  have hN := h.N_pos
  have hP := h.P_pos
  have hsN : 0 < √N := Real.sqrt_pos.2 hN
  have hNN : √N * √N = N := Real.mul_self_sqrt hN.le
  -- decay of the residuals before `τ`
  have decay : ∀ τ, t₀ ≤ τ → (∀ t ∈ Ico t₀ τ, ∀ j, ∀ i ∈ A j, 0 < u j i t ∧ b j t₀ / 2 < b j t ∧
      b j t < 2 * b j t₀) → ∀ t ∈ Icc t₀ τ, ∑ i ∈ I, e i t ^ 2 ≤
        (∑ i ∈ I, e i t₀ ^ 2) * Real.exp (-(2 * s / √N) * (t - t₀)) := by
    intro τ hτ H t ht
    have key := ac_exp_le (c := -(2 * s / √N)) ht.1
      (ac_sub (fun T hT ↦ (ac_sq (I := I) h.ac_e T hT).fun_neg) h.start ht.1) (by
        filter_upwards [h.ode_sq] with v h1 hv
        have Hv := H v ⟨hv.1.le, hv.2.trans_le ht.2⟩
        refine ⟨_, (h1 hv.1 fun j i hi ↦ (Hv j i hi).1).fun_neg, ?_⟩
        have h2 : ∀ i ∈ I, s * √N * e i v ^ 2 ≤ ((1 / P) * ∑ j with i ∈ A j, b j v ^ 2) * e i v ^ 2 := by
          intro i hi
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h3 : (1 / P) * ∑ j with i ∈ A j, b j t₀ ^ 2 ≤ (1 / P) * ∑ j with i ∈ A j, 4 * b j v ^ 2 := by
            gcongr with j hj
            have hj := (Finset.mem_filter.1 hj).2
            have := h.b_pos t₀ le_rfl j ⟨i, hj⟩
            nlinarith [(Hv j i hj).2.1]
          rw [← Finset.mul_sum] at h3
          linarith [hS i hi]
        have h4 := Finset.sum_le_sum h2
        rw [← Finset.mul_sum] at h4
        have h5 : 0 ≤ (1 / P) * ∑ j, (∑ k ∈ A j, e k v * u j k v) ^ 2 := by positivity
        have h6 : 2 * s / √N = 2 / N * (s * √N) := by
          generalize √N = q at hNN hsN ⊢; rw [← hNN]; field_simp
        rw [h6]
        have h7 : 0 < 2 / N := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (h4.trans (le_add_of_nonneg_right h5)) h7.le])
    linarith
  have main := stay_pos (a := t₀) (f := fun (q : κ × ι) t ↦ if q.2 ∈ A q.1 then
      min (u q.1 q.2 t) (min (b q.1 t - b q.1 t₀ / 2) (2 * b q.1 t₀ - b q.1 t)) else 1) (by
    rintro ⟨j, i⟩
    have h1 := (cont_of_ac (h.ac_b j)).mono (Ici_subset_Ici.2 h.start)
    have h2 := (cont_of_ac (h.ac_u j i)).mono (Ici_subset_Ici.2 h.start)
    by_cases hi : i ∈ A j
    · simp only [hi, ite_true]
      exact h2.inf ((h1.sub continuousOn_const).inf (continuousOn_const.sub h1))
    · simp only [hi, ite_false]; exact continuousOn_const) (by
    intro τ hτ H
    have H' : ∀ t ∈ Ico t₀ τ, ∀ j, ∀ i ∈ A j, 0 < u j i t ∧ b j t₀ / 2 < b j t ∧ b j t < 2 * b j t₀ := by
      intro t ht j i hi
      have := H t ht (j, i)
      simp only [hi, ite_true, lt_min_iff] at this
      exact ⟨this.1, by linarith [this.2.1], by linarith [this.2.2]⟩
    have hdec := decay τ hτ H'
    set E : ℝ → ℝ := fun t ↦ Real.exp (-(s / √N) * (t - t₀))
    have hE0 : ∀ t, 0 < E t := fun t ↦ Real.exp_pos _
    have hE1 : E t₀ = 1 := by simp [E]
    have hEle : ∀ t, t₀ ≤ t → E t ≤ 1 := fun t ht ↦ Real.exp_le_one_iff.2 (by
      have : 0 ≤ s / √N * (t - t₀) := mul_nonneg (by positivity) (by linarith)
      linarith)
    have hEd : ∀ t, HasDerivAt E (E t * -(s / √N)) t := fun t ↦
      (((hasDerivAt_id t).sub_const t₀).const_mul (-(s / √N))).exp.congr_deriv (by simp [E])
    -- the size of the residuals
    have hR : ∀ t ∈ Icc t₀ τ, √(∑ i ∈ I, e i t ^ 2) ≤ √N * l * E t := by
      intro t ht
      apply Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (hE0 t).le, (hdec t ht).trans ?_⟩
      have h1 : ∑ i ∈ I, e i t₀ ^ 2 ≤ N * l ^ 2 := by
        calc _ ≤ ∑ _i ∈ I, l ^ 2 := Finset.sum_le_sum fun i hi ↦ sq_le_sq' (abs_le.1 (he i hi)).1 (abs_le.1 (he i hi)).2
          _ = I.card * l ^ 2 := by simp
          _ ≤ _ := by gcongr; exact h.card
      have h2 : Real.exp (-(2 * s / √N) * (t - t₀)) = E t ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [h2, mul_pow, mul_pow, Real.sq_sqrt hN.le]
      gcongr
    have hdb : ∀ᵐ v, v ∈ Ioo t₀ τ → ∀ j, (A j).Nonempty → ∃ b', HasDerivAt (b j) b' v ∧
        |b'| ≤ l / √N * E v * b j v := by
      filter_upwards [h.ode_b] with v h1 hv j hj
      refine ⟨_, h1 hv.1 j hj, ?_⟩
      have hb := h.b_pos v hv.1.le j hj
      rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ 1 / N * (√N * l * E v * b j v) := by
            gcongr
            exact (h.abs_drive_le hv.1.le j hj).trans (by gcongr; exact hR v ⟨hv.1.le, hv.2.le⟩)
        _ = _ := by generalize √N = q at hNN hsN ⊢; rw [← hNN]; field_simp
    have hls1 : l / s ≤ 1 / 2 := by rw [div_le_iff₀ hs]; linarith
    have hexp : Real.exp (l / s) < 2 := by
      have h1 : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num
        linarith [Real.exp_one_lt_d9]
      exact (Real.exp_le_exp.2 hls1).trans_lt (lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1)
    have hbb : ∀ t ∈ Icc t₀ τ, ∀ j, (A j).Nonempty → b j t₀ / 2 < b j t ∧ b j t < 2 * b j t₀ := by
      intro t ht j hj
      have hb0 := h.b_pos t₀ le_rfl j hj
      have side : ∀ σ : ℝ, HasDerivAt (fun t ↦ Real.exp (σ * (l / s) * E t))
          (Real.exp (σ * (l / s) * E t) * (σ * (l / s) * (E t * -(s / √N)))) t := fun σ ↦
        ((hEd t).const_mul (σ * (l / s))).exp
      have acE : ∀ σ : ℝ, AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (σ * (l / s) * E t)) t₀ t :=
        fun σ ↦ (by fun_prop : ContDiff ℝ 1 fun t ↦ Real.exp (σ * (l / s) * E t)).contDiffOn.absolutelyContinuousOnInterval
      have hd : ∀ (σ : ℝ) v, HasDerivAt (fun t ↦ Real.exp (σ * (l / s) * E t))
          (Real.exp (σ * (l / s) * E v) * (-σ * (l / √N * E v))) v := fun σ v ↦
        ((hEd v).const_mul (σ * (l / s))).exp.congr_deriv (by field_simp)
      have up := ac_le_of_deriv_nonneg ht.1 ((ac_sub (h.ac_b j) h.start ht.1).fun_mul (acE 1)).fun_neg (by
        filter_upwards [hdb] with v h1 hv
        obtain ⟨b', h2, h3⟩ := h1 ⟨hv.1, hv.2.trans_le ht.2⟩ j hj
        refine ⟨_, (h2.fun_mul (hd 1 v)).fun_neg, ?_⟩
        have := (abs_le.1 h3).2
        nlinarith [Real.exp_pos (1 * (l / s) * E v)])
      have lo := ac_le_of_deriv_nonneg ht.1 ((ac_sub (h.ac_b j) h.start ht.1).fun_mul (acE (-1))) (by
        filter_upwards [hdb] with v h1 hv
        obtain ⟨b', h2, h3⟩ := h1 ⟨hv.1, hv.2.trans_le ht.2⟩ j hj
        refine ⟨_, h2.fun_mul (hd (-1) v), ?_⟩
        have := (abs_le.1 h3).1
        nlinarith [Real.exp_pos (-1 * (l / s) * E v)])
      simp only [hE1, mul_one, one_mul, neg_mul, neg_le_neg_iff] at up lo
      have hbt := h.b_pos t ht.1 j hj
      have hls0 : 0 ≤ l / s := by positivity
      constructor
      · have h1 : Real.exp (-(l / s * E t)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hls0 (hE0 t).le))
        have h2 : 1 / 2 < Real.exp (-(l / s)) := by
          rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos _) hexp
        nlinarith
      · have h1 : 1 ≤ Real.exp (l / s * E t) := Real.one_le_exp (mul_nonneg hls0 (hE0 t).le)
        nlinarith
    -- the activations stay positive
    have huu : ∀ j, ∀ i ∈ A j, 0 < u j i τ := by
      intro j i hi
      have hiI := h.sub j hi
      have hj : (A j).Nonempty := ⟨i, hi⟩
      have hb0 := h.b_pos t₀ le_rfl j hj
      set m := 4 * b j t₀ / (s * √N)
      have hm : 0 < m := by positivity
      have key := ac_le_of_deriv_nonneg (f := fun t ↦ u j i t - m * (|e i t| + l * Z / s * E t)) hτ
        ((ac_sub (h.ac_u j i) h.start hτ).sub (((ac_abs (ac_sub (h.ac_e i) h.start hτ)).add
          (by fun_prop : ContDiff ℝ 1 fun t ↦ l * Z / s * E t).contDiffOn.absolutelyContinuousOnInterval).const_mul m)) (by
        filter_upwards [h.ode_u, h.ode_e, ae_hasDerivAt_abs (h.ac_e i)] with v h1 h2 h3 hv
        have Hv := H' v ⟨hv.1.le, hv.2⟩
        have h2 := h2 hv.1 (fun j i hi ↦ (Hv j i hi).1) i hiI
        have h3 := h3 (h.start.trans_lt hv.1) _ h2
        have h1 := h1 hv.1 j i hi
        rw [ite_eq_left (Hv j i hi).1, mul_one] at h1
        refine ⟨_, h1.fun_sub ((h3.fun_add ((hEd v).const_mul (l * Z / s))).const_mul m), ?_⟩
        set Si := (1 / P) * ∑ j with i ∈ A j, b j v ^ 2
        set Ri := (1 / P) * ∑ j with i ∈ A j, u j i v * ∑ k ∈ A j, e k v * u j k v
        have hSi : s * √N ≤ Si := by
          have h3 : (1 / P) * ∑ j with i ∈ A j, b j t₀ ^ 2 ≤ (1 / P) * ∑ j with i ∈ A j, 4 * b j v ^ 2 := by
            gcongr with j hj
            have hj := (Finset.mem_filter.1 hj).2
            have := h.b_pos t₀ le_rfl j ⟨i, hj⟩
            nlinarith [(Hv j i hj).2.1]
          rw [← Finset.mul_sum] at h3
          simp only [Si]; linarith [hS i hiI]
        have hRi : |Ri| ≤ √N * l * E v * (Z + |e i v|) := by
          have hE' := (hE0 v).le
          calc |Ri| ≤ (1 / P) * ∑ j with i ∈ A j, |u j i v * ∑ k ∈ A j, e k v * u j k v| := by
                simp only [Ri]; rw [abs_mul, abs_of_pos (by positivity)]
                gcongr; exact Finset.abs_sum_le_sum_abs _ _
            _ ≤ (1 / P) * ∑ j with i ∈ A j, √N * l * E v * (b j v * u j i v) := by
                gcongr with j hj
                have hj := (Finset.mem_filter.1 hj).2
                have hu0 := h.u_nonneg v hv.1.le j i
                have hbv := h.b_pos v hv.1.le j ⟨i, hj⟩
                rw [abs_mul, abs_of_nonneg hu0]
                calc _ ≤ u j i v * (√N * l * E v * b j v) := by
                      gcongr
                      exact (h.abs_drive_le hv.1.le j ⟨i, hj⟩).trans (by
                        gcongr; exact hR v ⟨hv.1.le, hv.2.le⟩)
                  _ = _ := by ring
            _ = √N * l * E v * (z i - e i v) := by
                rw [← Finset.mul_sum, h.res v hv.1.le i hiI]; ring
            _ ≤ _ := by
                gcongr
                linarith [hZ i hiI, neg_abs_le (e i v)]
        have hσ : (SignType.sign (e i v) : ℝ) * (-(1 / N) * Si * e i v - 1 / N * Ri) ≤
            -(1 / N) * (s * √N) * |e i v| + 1 / N * |Ri| := by
          have a1 : (SignType.sign (e i v) : ℝ) * e i v = |e i v| := sign_mul_self _
          have a2 : -((SignType.sign (e i v) : ℝ) * Ri) ≤ |Ri| := by
            refine (neg_le_abs _).trans ?_
            rw [abs_mul]
            refine mul_le_of_le_one_left (abs_nonneg _) ?_
            rcases lt_trichotomy (e i v) 0 with h | h | h <;> simp [h, sign_neg, sign_pos]
          have a3 : 0 < 1 / N := by positivity
          calc _ = -(1 / N) * Si * ((SignType.sign (e i v) : ℝ) * e i v) +
                1 / N * -((SignType.sign (e i v) : ℝ) * Ri) := by ring
            _ ≤ _ := by
              rw [a1]
              have := mul_le_mul_of_nonneg_right hSi (abs_nonneg (e i v))
              nlinarith [mul_le_mul_of_nonneg_left this a3.le, mul_le_mul_of_nonneg_left a2 a3.le]
        have hE' := hE0 v
        have hE1' := hEle v hv.1.le
        have hfin : (SignType.sign (e i v) : ℝ) * (-(1 / N) * Si * e i v - 1 / N * Ri) +
            l * Z / s * (E v * -(s / √N)) ≤ -(s / (2 * √N)) * |e i v| := by
          have b1 : 1 / N * (√N * l * E v * (Z + |e i v|)) = l * E v * Z / √N + l * E v * |e i v| / √N := by
            generalize √N = q at hNN hsN ⊢; rw [← hNN]; field_simp
          have b2 : l * Z / s * (E v * -(s / √N)) = -(l * E v * Z / √N) := by field_simp
          have b3 : -(1 / N) * (s * √N) * |e i v| = -(s * |e i v| / √N) := by generalize √N = q at hNN hsN ⊢; rw [← hNN]; field_simp
          have b4 : l * E v * |e i v| / √N ≤ s / 2 * |e i v| / √N := by
            gcongr
            nlinarith
          have b5 : 1 / N * |Ri| ≤ 1 / N * (√N * l * E v * (Z + |e i v|)) := by gcongr
          have b6 : -(s / (2 * √N)) * |e i v| = -(s * |e i v| / √N) + s / 2 * |e i v| / √N := by
            field_simp; ring
          linarith
        have hbv := h.b_pos v hv.1.le j hj
        have c1 : -(2 * b j t₀ / N * |e i v|) ≤ b j v / N * e i v := by
          have c2 : b j v / N * |e i v| ≤ 2 * b j t₀ / N * |e i v| := by
            gcongr; exact (Hv j i hi).2.2.le
          have c3 : -(b j v / N * |e i v|) ≤ b j v / N * e i v := by
            rw [← mul_neg]; gcongr; exact neg_abs_le _
          linarith
        have c4 : m * (-(s / (2 * √N)) * |e i v|) = -(2 * b j t₀ / N * |e i v|) := by
          simp only [m]; generalize √N = q at hNN hsN ⊢; rw [← hNN]; field_simp; norm_num
        have c5 := mul_le_mul_of_nonneg_left hfin hm.le
        linarith)
      simp only [hE1, mul_one] at key
      have h1 : 0 ≤ m * (|e i τ| + l * Z / s * E τ) := by have := hE0 τ; positivity
      have h2 : m * (|e i t₀| + l * Z / s) ≤ b j t₀ / √N * (4 / s * (l + l * Z / s)) := by
        calc _ ≤ m * (l + l * Z / s) := by gcongr; exact he i hiI
          _ = _ := by simp only [m]; field_simp
      have h3 : b j t₀ / √N * (4 / s * (l + l * Z / s)) < b j t₀ / √N * c := by gcongr
      have h4 : b j t₀ / √N * c = c / √N * b j t₀ := by ring
      linarith [hu j i hi]
    rintro ⟨j, i⟩
    by_cases hi : i ∈ A j
    · simp only [hi, ite_true, lt_min_iff]
      obtain ⟨h1, h2⟩ := hbb τ ⟨hτ, le_rfl⟩ j ⟨i, hi⟩
      exact ⟨huu j i hi, by linarith, by linarith⟩
    · simp [hi])
  have main' : ∀ t, t₀ ≤ t → ∀ j, ∀ i ∈ A j, 0 < u j i t ∧ b j t₀ / 2 < b j t ∧ b j t < 2 * b j t₀ := by
    intro t ht j i hi
    have := main t ht (j, i)
    simp only [hi, ite_true, lt_min_iff] at this
    exact ⟨this.1, by linarith [this.2.1], by linarith [this.2.2]⟩
  exact fun t ht ↦ ⟨main' t ht, decay t ht (fun v hv ↦ main' v hv.1) t ⟨ht, le_rfl⟩⟩

/-- The residuals decay at most at a rate of order `1/√N` when the weights have order `√N`. -/
theorem decay_ge {S : ℝ} (hu : ∀ t, t₀ ≤ t → ∀ j, ∀ i ∈ A j, 0 < u j i t ∧ b j t < 2 * b j t₀)
    (hS : ∀ i ∈ I, (1 / P) * ∑ j with i ∈ A j, b j t₀ ^ 2 ≤ S * √N) {t : ℝ} (ht : t₀ ≤ t) :
    (∑ i ∈ I, e i t₀ ^ 2) * Real.exp (-(16 * S / √N) * (t - t₀)) ≤ ∑ i ∈ I, e i t ^ 2 := by
  have hN := h.N_pos
  have hP := h.P_pos
  have hsN : 0 < √N := Real.sqrt_pos.2 hN
  have hNN : √N * √N = N := Real.mul_self_sqrt hN.le
  refine ac_exp_le ht (ac_sub (ac_sq h.ac_e) h.start ht) ?_
  filter_upwards [h.ode_sq] with v h1 hv
  have Hv := hu v hv.1.le
  refine ⟨_, h1 hv.1 fun j i hi ↦ (Hv j i hi).1, ?_⟩
  set Si : ι → ℝ := fun i ↦ (1 / P) * ∑ j with i ∈ A j, b j v ^ 2
  have h2 : ∑ i ∈ I, Si i * e i v ^ 2 ≤ 4 * S * √N * ∑ i ∈ I, e i v ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h3 : Si i ≤ (1 / P) * ∑ j with i ∈ A j, 4 * b j t₀ ^ 2 := by
      simp only [Si]
      gcongr with j hj
      have hj := (Finset.mem_filter.1 hj).2
      have := h.b_pos v hv.1.le j ⟨i, hj⟩
      nlinarith [(Hv j i hj).2]
    rw [← Finset.mul_sum] at h3
    linarith [hS i hi]
  have h4 : (1 / P) * ∑ j, (∑ k ∈ A j, e k v * u j k v) ^ 2 ≤ ∑ i ∈ I, Si i * e i v ^ 2 := by
    calc _ ≤ (1 / P) * ∑ j, ∑ k ∈ A j, b j v ^ 2 * e k v ^ 2 := by
          gcongr with j
          rcases (A j).eq_empty_or_nonempty with hj | hj
          · simp [hj]
          · refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
            rw [← Finset.mul_sum, mul_comm]
            gcongr; exact h.u_sq v hv.1.le j hj
      _ = _ := by
          rw [← swap h.sub fun j k ↦ b j v ^ 2 * e k v ^ 2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Si]; rw [← Finset.sum_mul]; ring
  have h5 : 16 * S / √N = 2 / N * (2 * (4 * S * √N)) := by generalize √N = q at hNN hsN ⊢; rw [← hNN]; field_simp; ring
  rw [h5]
  have h6 : 0 < 2 / N := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 (h4.trans h2)) h6.le]

end ClassFlow
end ShallowRelu
