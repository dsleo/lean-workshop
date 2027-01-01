import ShallowRelu.Init
import TauCeti.Statistics.Asymptotic.Euclidean.DeltaMethod

/-!
# Lemma 4: curvature at initialization

`n μ(0)` is a smooth function of an average of independent vectors, so the multivariate central limit theorem
and the delta method apply.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace

namespace ShallowRelu

variable {n d : ℕ} {x : Fin n → Vec d} {y : Fin n → ℝ}

/-- Index of the averaged vector: the matrix `M` and the outputs `h`. -/
abbrev Idx (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

/-- The slope `1_{z > 0}`. -/
noncomputable def step (z : ℝ) : ℝ := if 0 < z then 1 else 0

theorem step_measurable : Measurable step :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem step_mem (z : ℝ) : 0 ≤ step z ∧ step z ≤ 1 := by unfold step; split_ifs <;> norm_num

/-- The contribution of one neuron. -/
noncomputable def feat (x : Fin n → Vec d) (q : ℝ × Vec d) : Idx n → ℝ :=
  Sum.elim (fun ik ↦ relu ⟪q.2, x ik.1⟫_ℝ * relu ⟪q.2, x ik.2⟫_ℝ +
      q.1 ^ 2 * (step ⟪q.2, x ik.1⟫_ℝ * step ⟪q.2, x ik.2⟫_ℝ) * ⟪x ik.1, x ik.2⟫_ℝ)
    fun i ↦ q.1 * relu ⟪q.2, x i⟫_ℝ

/-- `n μ` as a function of the average. -/
noncomputable def ratio (y : Fin n → ℝ) (m : EuclideanSpace ℝ (Idx n)) : ℝ :=
  2 * (∑ i, ∑ k, (y i - m (.inr i)) * (y k - m (.inr k)) * m (.inl (i, k))) /
    ∑ i, (y i - m (.inr i)) ^ 2

theorem feat_measurable (c : Idx n) : Measurable fun q ↦ feat x q c := by
  have h1 := relu_continuous.measurable
  have h2 := step_measurable
  rcases c with ⟨i, k⟩ | i <;> simp only [feat, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem ratio_measurable : Measurable (ratio y) := by unfold ratio; fun_prop

theorem curvature_eq_ratio (hn : 0 < n) {p : ℕ} (q : Fin p → ℝ × Vec d) :
    n * curvature x y q (paperSlope x q) =
      ratio y (WithLp.toLp 2 fun c ↦ 1 / (p : ℝ) * ∑ j, feat x (q j) c) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set r := residual x y q with hr
  have h1 : ∀ i, y i - 1 / (p : ℝ) * ∑ j, feat x (q j) (.inr i) = r i := fun i ↦ rfl
  have h2 : ∀ j, (velocity x y q (paperSlope x q) j).1 ^ 2 +
      ‖(velocity x y q (paperSlope x q) j).2‖ ^ 2 =
        1 / (n : ℝ) ^ 2 * ∑ i, ∑ k, r i * r k * feat x (q j) (.inl (i, k)) := by
    intro j
    simp only [velocity, Fintype.card_fin]
    rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, sum_inner, mul_pow,
      pow_two (∑ i, _), Finset.sum_mul_sum]
    simp only [inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [feat, Sum.elim_inl, paperSlope, step, ← hr, conj_trivial]
    ring
  rw [ratio, curvature, loss, Fintype.card_fin]
  simp only [h1, h2, ← hr]
  have h3 : ∑ i, ∑ k, r i * r k * (1 / (p : ℝ) * ∑ j, feat x (q j) (.inl (i, k))) =
      1 / (p : ℝ) * ∑ j, ∑ i, ∑ k, r i * r k * feat x (q j) (.inl (i, k)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ ↦ Finset.univ)
      (t' := Finset.univ) (s' := fun _ ↦ Finset.univ) (by simp)]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h3, ← Finset.mul_sum]
  by_cases h4 : ∑ i, r i ^ 2 = 0
  · simp [h4]
  · field_simp

theorem IsInitLaw.memLp_feat {ν : Measure (ℝ × Vec d)} {K : ℝ} (h : IsInitLaw ν K) (c : Idx n) :
    MemLp (fun q ↦ feat x q c) 2 ν := by
  have hg : MemLp (fun q : ℝ × Vec d ↦ q.1 ^ 2 + ‖q.2‖ ^ 2) 2 ν := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    refine (h.exp_int.1.const_mul (2 * K ^ 4)).mono' (by fun_prop) (Eventually.of_forall fun q ↦ ?_)
    have hK := h.K_pos
    set z := q.1 ^ 2 + ‖q.2‖ ^ 2
    have hz : 0 ≤ z / K ^ 2 := by positivity
    have h1 := Real.quadratic_le_exp_of_nonneg hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z)]
    calc z ^ 2 = 2 * K ^ 4 * ((z / K ^ 2) ^ 2 / 2) := by field_simp
      _ ≤ _ := by gcongr; linarith
  have hr : ∀ (q : ℝ × Vec d) i, relu ⟪q.2, x i⟫_ℝ ≤ ‖q.2‖ * ‖x i‖ := fun q i ↦
    (relu_le_abs _).trans (abs_real_inner_le_norm _ _)
  rcases c with ⟨i, k⟩ | i
  · refine (hg.const_mul (‖x i‖ * ‖x k‖)).mono (feat_measurable _).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    simp only [feat, Sum.elim_inl]
    have e1 : relu ⟪q.2, x i⟫_ℝ * relu ⟪q.2, x k⟫_ℝ ≤ ‖x i‖ * ‖x k‖ * ‖q.2‖ ^ 2 := by
      calc _ ≤ (‖q.2‖ * ‖x i‖) * (‖q.2‖ * ‖x k‖) :=
            mul_le_mul (hr q i) (hr q k) (relu_nonneg _) (by positivity)
        _ = _ := by ring
    have e0 : 0 ≤ relu ⟪q.2, x i⟫_ℝ * relu ⟪q.2, x k⟫_ℝ := mul_nonneg (relu_nonneg _) (relu_nonneg _)
    obtain ⟨a1, a2⟩ := step_mem ⟪q.2, x i⟫_ℝ
    obtain ⟨b1, b2⟩ := step_mem ⟪q.2, x k⟫_ℝ
    have e2 : |q.1 ^ 2 * (step ⟪q.2, x i⟫_ℝ * step ⟪q.2, x k⟫_ℝ) * ⟪x i, x k⟫_ℝ| ≤
        ‖x i‖ * ‖x k‖ * q.1 ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ q.1 ^ 2 * 1 * (‖x i‖ * ‖x k‖) := by
            gcongr
            · exact (mul_le_mul a2 b2 b1 zero_le_one).trans (one_mul 1).le
            · exact abs_real_inner_le_norm _ _
        _ = _ := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x i‖ * ‖x k‖ * _)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg e0]
    linarith
  · refine (hg.const_mul ‖x i‖).mono (feat_measurable _).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    simp only [feat, Sum.elim_inr]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x i‖ * _), abs_mul,
      abs_of_nonneg (relu_nonneg _)]
    have h2 := two_mul_le_add_sq |q.1| ‖q.2‖
    rw [sq_abs] at h2
    have h3 : 0 ≤ |q.1| * ‖q.2‖ := by positivity
    calc |q.1| * relu ⟪q.2, x i⟫_ℝ ≤ |q.1| * (‖q.2‖ * ‖x i‖) := by gcongr; exact hr q i
      _ = ‖x i‖ * (|q.1| * ‖q.2‖) := by ring
      _ ≤ _ := by gcongr; linarith

theorem lemma4 : Lemma4 := by
  intro n d ν K hν x y hy
  have := hν.prob
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Subsingleton.elim y 0) hy
    · exact h
  set ξ : ℝ × Vec d → EuclideanSpace ℝ (Idx n) := fun q ↦ WithLp.toLp 2 (feat x q)
  have hξm : Measurable ξ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun c ↦ feat_measurable c)
  have hξ2 : MemLp ξ 2 ν := MemLp.of_eval_piLp fun c ↦ hν.memLp_feat c
  set m : EuclideanSpace ℝ (Idx n) := ∫ q, ξ q ∂ν
  have hm : ∀ i, m (.inr i) = 0 := by
    intro i
    simp only [m]
    rw [eval_integral_piLp fun c ↦ (hν.memLp_feat c).integrable (by norm_num)]
    have h1 : ∫ q, q.1 * relu ⟪q.2, x i⟫_ℝ ∂ν = -∫ q, q.1 * relu ⟪q.2, x i⟫_ℝ ∂ν := by
      have hr := relu_continuous
      conv_lhs => rw [← hν.sign_symm]
      rw [integral_map (by fun_prop) (by fun_prop), ← integral_neg]
      simp
    simp only [ξ, feat, Sum.elim_inr]
    linarith
  have hden : ∑ i, (y i - m (.inr i)) ^ 2 ≠ 0 := by
    simp only [hm, sub_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine (Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩).ne'
    have : y i ≠ 0 := hi
    positivity
  have hdiff : DifferentiableAt ℝ (ratio y) m := by
    have a1 : DifferentiableAt ℝ (fun m : EuclideanSpace ℝ (Idx n) ↦
        2 * (∑ i, ∑ k, (y i - m (.inr i)) * (y k - m (.inr k)) * m (.inl (i, k)))) m := by fun_prop
    have a2 : DifferentiableAt ℝ (fun m : EuclideanSpace ℝ (Idx n) ↦
        ∑ i, (y i - m (.inr i)) ^ 2) m := by fun_prop
    have a3 := a1.fun_mul (a2.fun_inv hden)
    simp only [← div_eq_mul_inv] at a3
    exact a3
  set D := fderiv ℝ (ratio y) m
  set S : Matrix (Idx n) (Idx n) ℝ := fun c c' ↦ cov[fun q ↦ ξ q c, fun q ↦ ξ q c'; ν]
  set G : Measure (EuclideanSpace ℝ (Idx n)) := multivariateGaussian 0 S
  refine ⟨ratio y m, NNReal.sqrt (Var[D; G]).toNNReal, fun Ω _ P _ q hind hlaw ↦ ?_⟩
  have hlawD : G.map D = gaussianReal 0 (NNReal.sqrt (Var[D; G]).toNNReal ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal D, NNReal.sq_sqrt]
    congr 1
    have : ∫ z, D z ∂G = D (∫ z, z ∂G) := D.integral_comp_comm IsGaussian.integrable_fun_id
    rw [this, integral_id_multivariateGaussian, map_zero]
  have hX0 : P[ξ ∘ q 0] = m := (hlaw 0).integral_comp hξm.aestronglyMeasurable
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub (P := P) (P' := G) (S := S)
    (X := fun j ω ↦ ξ (q j ω)) (Y := id) HasLaw.id
    (fun c c' ↦ (hlaw 0).covariance_comp (f := fun q ↦ ξ q c) (g := fun q ↦ ξ q c')
      (by fun_prop) (by fun_prop))
    ((hlaw 0).memLp_comp hξ2) (hind.comp (fun _ ↦ ξ) fun _ ↦ hξm)
    (fun j ↦ ((hlaw j).identDistrib (hlaw 0)).comp hξm)
  set T : ℕ → Ω → EuclideanSpace ℝ (Idx n) := fun p ω ↦ (1 / (p : ℝ)) • ∑ k ∈ Finset.range p, ξ (q k ω)
  have hT : ∀ p, AEMeasurable (T p) P := fun p ↦ by
    have : ∀ k, AEMeasurable (fun ω ↦ ξ (q k ω)) P := fun k ↦
      hξm.comp_aemeasurable (hlaw k).aemeasurable
    fun_prop
  have hscale : TendstoInDistribution (fun (p : ℕ) ω ↦ √(p : ℝ) • (T p ω - m)) atTop id
      (fun _ ↦ P) G := by
    refine hclt.congr (fun p ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have hs : √(p : ℝ) * √(p : ℝ) = p := Real.mul_self_sqrt hp'.le
      have hs0 : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp').ne'
      have hX0' : ∫ ω, ξ (q 0 ω) ∂P = m := hX0
      simp only [T, hX0']
      rw [smul_sub, smul_sub, smul_smul, smul_smul]
      congr 2
      · calc (√(p : ℝ))⁻¹ = √(p : ℝ) * (1 / (√(p : ℝ) * √(p : ℝ))) := by field_simp
          _ = _ := by rw [hs]
      · exact (inv_mul_eq_iff_eq_mul₀ hs0).2 hs.symm
  have hdelta := (TauCeti.tendstoInDistribution_delta_method (T := T) (g := ratio y)
    (fun p ↦ ratio_measurable.comp_aemeasurable (hT p)) hdiff.hasFDerivAt hscale).1
  have hfun : (fun (p : ℕ) ω ↦ √(p : ℝ) • (ratio y (T p ω) - ratio y m)) =
      fun (p : ℕ) ω ↦ √p * (n * curvature x y (fun j : Fin p ↦ q j ω)
          (paperSlope x fun j : Fin p ↦ q j ω) - ratio y m) := by
    ext p ω
    rw [curvature_eq_ratio hn, smul_eq_mul]
    congr 4
    ext c
    simp only [T, ξ, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_range fun k ↦ feat x (q k ω) c]
  rw [hfun] at hdelta
  refine ⟨hdelta.forall_aemeasurable, by fun_prop, ?_⟩
  convert! hdelta.tendsto using 2
  refine Subtype.ext ?_
  simp only [Function.comp_id, Measure.map_id]
  exact hlawD.symm

end ShallowRelu
