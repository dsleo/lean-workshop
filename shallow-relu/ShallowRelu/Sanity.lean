import ShallowRelu.Flow

/-!
# Sanity checks

The hypotheses on the initialization can be met in every dimension, and `velocity` is `-p ∇L` wherever no
neuron sits at a kink.
-/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal

namespace ShallowRelu

/-- A fair sign. -/
noncomputable def signLaw : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1))

/-- The uniform law on the unit ball. -/
noncomputable def ballLaw (d : ℕ) : Measure (Vec d) :=
  (volume (Metric.ball (0 : Vec d) 1))⁻¹ • volume.restrict (Metric.ball 0 1)

instance : IsProbabilityMeasure signLaw := ⟨by
  simp [signLaw, ENNReal.inv_two_add_inv_two]⟩

instance (d : ℕ) : IsProbabilityMeasure (ballLaw d) := ⟨by
  have h1 : volume (Metric.ball (0 : Vec d) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  simp [ballLaw, ENNReal.inv_mul_cancel h1 measure_ball_lt_top.ne]⟩

/-- Under this law `|a| = 1` and `0 < ‖w‖ ≤ 1`. -/
theorem ae_sign_ball (d : ℕ) (hd : 0 < d) :
    ∀ᵐ q ∂signLaw.prod (ballLaw d), |q.1| = 1 ∧ ‖q.2‖ ≤ 1 ∧ q.2 ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : ∀ᵐ a ∂signLaw, |a| = 1 := by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_add_measure_iff]
    constructor <;> rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))] <;> simp
  have hb : ∀ᵐ w ∂ballLaw d, ‖w‖ ≤ 1 ∧ w ≠ 0 := by
    refine Measure.ae_smul_measure ?_ _
    have h1 : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Vec d) 1)), w ∈ Metric.ball (0 : Vec d) 1 :=
      ae_restrict_mem measurableSet_ball
    have h2 : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Vec d) 1)), w ≠ 0 :=
      ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [h1, h2] with w h1 h2
    exact ⟨(mem_ball_zero_iff.1 h1).le, h2⟩
  have hs' : ∀ᵐ q ∂signLaw.prod (ballLaw d), |q.1| = 1 :=
    Measure.quasiMeasurePreserving_fst.ae hs
  have hb' : ∀ᵐ q ∂signLaw.prod (ballLaw d), ‖q.2‖ ≤ 1 ∧ q.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae hb
  exact hs'.and hb'

/-- `a = ±1` and `w` uniform on the ball satisfy all the hypotheses on the initialization. -/
theorem exists_isInitLaw (d : ℕ) (hd : 0 < d) :
    IsInitLaw (signLaw.prod (ballLaw d)) 2 ∧ Asymmetric (signLaw.prod (ballLaw d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs' := (ae_sign_ball d hd).mono fun _ h ↦ h.1
  have hb' := (ae_sign_ball d hd).mono fun _ h ↦ h.2
  refine ⟨⟨inferInstance, ?_, fun O ↦ ?_, ?_, ?_, two_pos, ?_⟩, ?_⟩
  · have h1 : signLaw.map (fun a ↦ -a) = signLaw := by
      rw [signLaw, Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_add _ _ measurable_neg,
        Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
    have h2 := Measure.map_prod_map signLaw (ballLaw d) measurable_neg measurable_id
    rw [Measure.map_id, show signLaw.map Neg.neg = signLaw from h1] at h2
    exact h2.symm
  · have h1 : (ballLaw d).map O = ballLaw d := by
      have h3 : O ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
        ext w; simp
      have h2 := (O.measurePreserving.restrict_preimage
        (measurableSet_ball (x := (0 : Vec d)) (ε := 1))).map_eq
      rw [h3] at h2
      rw [ballLaw, Measure.map_smul _ O.continuous.aemeasurable, h2]
    have h2 := Measure.map_prod_map signLaw (ballLaw d) measurable_id O.continuous.measurable
    rw [Measure.map_id, h1] at h2
    exact h2.symm
  · filter_upwards [hs'] with q hq h0
    rw [h0, abs_zero] at hq; exact zero_ne_one hq
  · filter_upwards [hb'] with q hq using hq.2
  · calc _ ≤ ∫⁻ _q, 2 ∂(signLaw.prod (ballLaw d)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hs', hb'] with q h1 h2
          refine (ENNReal.ofReal_le_ofReal (q := 2) ?_).trans (by simp)
          have h3 : q.1 ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
          have h4 : ‖q.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2.1
          have h5 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]
            norm_num
            linarith [Real.exp_one_lt_d9]
          refine (Real.exp_le_exp.2 (by linarith : (q.1 ^ 2 + ‖q.2‖ ^ 2) / 2 ^ 2 ≤ 1 / 2)).trans ?_
          exact le_of_sq_le_sq h5 (by norm_num)
      _ = 2 := by simp
  · filter_upwards [hs', hb'] with q h1 h2
    rw [h1]; exact h2.1

/-- Away from the kinks, the derivative of the loss in the direction `v` is `-⟨velocity, v⟩ / p`: the
right-hand side of the flow is `-p ∇L`. -/
theorem velocity_eq_neg_gradient {ι : Type*} [Fintype ι] {p d : ℕ} (x : ι → Vec d) (y : ι → ℝ)
    (θ v : Params p d) (h : ∀ j i, ⟪(θ j).2, x i⟫_ℝ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ loss x y (θ + t • v))
      (-(1 / p * ∑ j, ((velocity x y θ (paperSlope x θ) j).1 * (v j).1 +
        ⟪(velocity x y θ (paperSlope x θ) j).2, (v j).2⟫_ℝ))) 0 := by
  set s := paperSlope x θ with hs
  have h1 : ∀ j i, HasDerivAt (fun t : ℝ ↦ ⟪((θ + t • v) j).2, x i⟫_ℝ) ⟪(v j).2, x i⟫_ℝ 0 := by
    intro j i
    have e : (fun t : ℝ ↦ ⟪((θ + t • v) j).2, x i⟫_ℝ) =
        fun t : ℝ ↦ ⟪(θ j).2, x i⟫_ℝ + t * ⟪(v j).2, x i⟫_ℝ := by
      ext t; simp [inner_add_left, inner_smul_left]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪(v j).2, x i⟫_ℝ).const_add ⟪(θ j).2, x i⟫_ℝ
  have h2 : ∀ j i, HasDerivAt (fun t : ℝ ↦ relu ⟪((θ + t • v) j).2, x i⟫_ℝ)
      (s j i * ⟪(v j).2, x i⟫_ℝ) 0 := by
    intro j i
    have h0 : ⟪((θ + (0 : ℝ) • v) j).2, x i⟫_ℝ = ⟪(θ j).2, x i⟫_ℝ := by simp
    rcases lt_or_gt_of_ne (h j i) with hlt | hgt
    · have h3 : s j i = 0 := by simp [hs, paperSlope, hlt.le]
      rw [h3, zero_mul]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(h1 j i).continuousAt.eventually_lt continuousAt_const (by rwa [h0])] with t ht
      exact relu_of_nonpos ht.le
    · have h3 : s j i = 1 := by simp [hs, paperSlope, hgt]
      rw [h3, one_mul]
      refine (h1 j i).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt (h1 j i).continuousAt (by rwa [h0])] with t ht
      exact relu_of_pos ht.le
  have h3 : ∀ j, HasDerivAt (fun t : ℝ ↦ ((θ + t • v) j).1) (v j).1 0 := by
    intro j
    have e : (fun t : ℝ ↦ ((θ + t • v) j).1) = fun t : ℝ ↦ (θ j).1 + t * (v j).1 := by ext t; simp
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j).1).const_add (θ j).1
  have h4 : ∀ i, HasDerivAt (fun t : ℝ ↦ residual x y (θ + t • v) i)
      (-(1 / p * ∑ j, ((v j).1 * relu ⟪(θ j).2, x i⟫_ℝ + (θ j).1 * (s j i * ⟪(v j).2, x i⟫_ℝ)))) 0 := by
    intro i
    unfold residual network
    have := ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (h3 j).fun_mul (h2 j i)).const_mul (1 / (p : ℝ))).const_sub (y i)
    simpa using this
  have h5 : HasDerivAt (fun t : ℝ ↦ loss x y (θ + t • v))
      (1 / (2 * Fintype.card ι) * ∑ i, 2 * residual x y θ i *
        -(1 / p * ∑ j, ((v j).1 * relu ⟪(θ j).2, x i⟫_ℝ + (θ j).1 * (s j i * ⟪(v j).2, x i⟫_ℝ)))) 0 := by
    unfold loss
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (h4 i).fun_pow 2).const_mul
      (1 / (2 * Fintype.card ι : ℝ))
    simpa using this
  refine h5.congr_deriv ?_
  simp_rw [inner_vel]
  simp only [velocity, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (x i) (v j).2]
  ring

end ShallowRelu
