import LargeStepsizes.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Location
import TauCeti.Statistics.PACBayes.ChangeOfMeasure

/-!
# A uniform multiplicative bound for the sigmoid loss of linear predictors

With probability at least `1 - δ`, for every `w` in a separable Hilbert space,
`E σ(y xᵀw + a) ≤ 24 Ê σ(y xᵀw + a) + (4‖w‖² + 8 ln(1/δ)) / n`, where `σ(z) = 1 / (1 + eᶻ)`.

This is a PAC-Bayes bound with prior `N(0, I)` and posteriors `N(w, I)`. Averaging over the posterior
changes `σ` by a constant factor only. Gaussian measures need finite dimension, so we work in the
spans of the first `k` vectors of a dense sequence and let `k → ∞`.
-/

open Real MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace LargeStepsizes

universe u

/-- The sigmoid loss `1 / (1 + eᶻ)`. -/
noncomputable def sg (z : ℝ) : ℝ := 1 / (1 + exp z)

lemma sg_pos (z : ℝ) : 0 < sg z := by unfold sg; positivity

lemma sg_le_one (z : ℝ) : sg z ≤ 1 := by
  rw [sg, div_le_one (by positivity)]; linarith [exp_pos z]

lemma continuous_sg : Continuous sg := by
  have h : Continuous fun z : ℝ ↦ 1 / (1 + exp z) :=
    continuous_const.div (continuous_const.add continuous_exp) fun z ↦
      (add_pos one_pos (exp_pos z)).ne'
  exact h

lemma sg_add_le (u t : ℝ) : sg (u + t) ≤ sg u * (1 + exp (-t)) := by
  have h : exp (u + t) * exp (-t) = exp u := by rw [← exp_add]; ring_nf
  rw [sg, sg, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [exp_pos (u + t), exp_pos (-t)]

lemma le_sg_add (u t : ℝ) : sg u * ((3 - exp t) / 4) ≤ sg (u + t) := by
  have h1 : (3 - exp t) / 4 ≤ 1 / (1 + exp t) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (exp t - 1)]
  refine (mul_le_mul_of_nonneg_left h1 (sg_pos u).le).trans ?_
  rw [sg, sg, div_mul_div_comm, one_mul, exp_add]
  gcongr
  nlinarith [exp_pos u, exp_pos t]

section Gaussian

variable {d : ℕ}

lemma stdGaussian_exp (L : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (hL : ‖L‖ ≤ 1) :
    Integrable (fun v ↦ exp (L v)) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ v, exp (L v) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ 2 := by
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map L =
      gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hLm : AEMeasurable L (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    L.continuous.measurable.aemeasurable
  constructor
  · have h := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal) 1
    rw [← hmap, integrable_map_measure (by fun_prop) hLm] at h
    simpa [Function.comp_def] using h
  · have h := TauCeti.Probability.integral_exp_mul_gaussianReal 0 (‖L‖ ^ 2).toNNReal 1
    rw [← hmap, integral_map hLm (by fun_prop)] at h
    simp only [one_mul] at h
    rw [h, Real.coe_toNNReal _ (sq_nonneg _)]
    have : ‖L‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
    calc _ ≤ exp (log 2) := exp_le_exp.2 (by linarith [log_two_gt_d9])
      _ = 2 := exp_log two_pos

/-- Averaging `σ` over a standard Gaussian changes it by at most a constant factor. -/
lemma stdGaussian_sg (L : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (hL : ‖L‖ ≤ 1) (z : ℝ) :
    sg z / 4 ≤ ∫ v, sg (z + L v) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      ∫ v, sg (z + L v) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ 3 * sg z := by
  obtain ⟨hi, hb⟩ := stdGaussian_exp L hL
  obtain ⟨hi', hb'⟩ := stdGaussian_exp (-L) (by rwa [norm_neg])
  simp only [neg_apply] at hi' hb'
  have hs : Integrable (fun v ↦ sg (z + L v)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    Integrable.of_bound (continuous_sg.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (sg_pos _).le]; exact sg_le_one _)
  constructor
  · have h := integral_mono (((integrable_const (3 : ℝ)).sub hi).div_const 4 |>.const_mul (sg z))
      hs fun v ↦ le_sg_add z (L v)
    refine le_trans ?_ h
    simp only [Pi.sub_apply]
    rw [integral_const_mul, integral_div, integral_sub (integrable_const _) hi]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sg_pos z]
  · have h := integral_mono hs (((integrable_const (1 : ℝ)).add hi').const_mul (sg z))
      fun v ↦ sg_add_le z (L v)
    refine h.trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (integrable_const _) hi']
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sg_pos z]

end Gaussian

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- The loss of the predictor `w`, with the margin shifted by `a`. -/
noncomputable def sgLoss (a : ℝ) (w : H) (p : H × ℝ) : ℝ := sg (p.2 * ⟪p.1, w⟫_ℝ + a)

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
lemma continuous_sgLoss (a : ℝ) {X : Type*} [TopologicalSpace X] {f : X → H} {g : X → H × ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun q ↦ sgLoss a (f q) (g q) := by
  have h : Continuous fun q ↦ (g q).2 * ⟪(g q).1, f q⟫_ℝ + a :=
    ((continuous_snd.comp hg).mul ((continuous_fst.comp hg).inner hf)).add continuous_const
  exact continuous_sg.comp h

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
lemma continuous_sgLoss_left (a : ℝ) (p : H × ℝ) : Continuous fun w : H ↦ sgLoss a w p :=
  continuous_sg.comp (by fun_prop)

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
lemma continuous_sgLoss_right (a : ℝ) (w : H) : Continuous (sgLoss a w) :=
  continuous_sg.comp (by fun_prop)

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
lemma norm_sgLoss_le (a : ℝ) (w : H) (p : H × ℝ) : ‖sgLoss a w p‖ ≤ 1 :=
  (Real.norm_of_nonneg (sg_pos _).le).trans_le (sg_le_one _)

omit [SecondCountableTopology H] in
lemma integrable_sgLoss (P : Measure (H × ℝ)) [IsProbabilityMeasure P] (a : ℝ) (w : H) :
    Integrable (sgLoss a w) P :=
  Integrable.of_bound (continuous_sgLoss_right a w).aestronglyMeasurable
    1 (ae_of_all _ (norm_sgLoss_le a w))

omit [SecondCountableTopology H] in
lemma continuous_integral_sgLoss (P : Measure (H × ℝ)) [IsProbabilityMeasure P] (a : ℝ) :
    Continuous fun w : H ↦ ∫ p, sgLoss a w p ∂P := by
  have h1 : ∀ w : H, AEStronglyMeasurable (sgLoss a w) P := fun w ↦
    (integrable_sgLoss P a w).aestronglyMeasurable
  have h2 : ∀ w : H, ∀ᵐ p ∂P, ‖sgLoss a w p‖ ≤ (fun _ ↦ (1 : ℝ)) p := fun w ↦
    ae_of_all _ (norm_sgLoss_le a w)
  have h3 : ∀ᵐ p ∂P, Continuous fun w : H ↦ sgLoss a w p :=
    ae_of_all _ (continuous_sgLoss_left a)
  exact continuous_of_dominated h1 h2 (integrable_const _) h3

/-- The exponential moment of the lower tail, for a loss with values in `[0, 1]`. -/
lemma lintegral_exp_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) {g : Ω → ℝ} (hg : Measurable g) (h0 : ∀ p, 0 ≤ g p) (h1 : ∀ p, g p ≤ 1) :
    ∫⁻ S : Fin n → Ω, ENNReal.ofReal (exp (n * (∫ p, g p ∂P) / 2 - ∑ i, g (S i)))
      ∂Measure.pi (fun _ ↦ P) ≤ 1 := by
  set m := ∫ p, g p ∂P with hm
  have hgi : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (h0 p)).trans_le (h1 p))
  have he : Integrable (fun p ↦ exp (-g p)) P :=
    Integrable.of_bound hg.neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
      exact h0 p)
  have h2 : ∫ p, exp (-g p) ∂P ≤ exp (-(m / 2)) := by
    have h3 : ∫ p, exp (-g p) ∂P ≤ ∫ p, (1 - g p / 2) ∂P := by
      refine integral_mono he ((integrable_const _).sub (hgi.div_const 2)) fun p ↦ ?_
      have h3 := add_one_le_exp (g p)
      have h4 : exp (-g p) * exp (g p) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      have h5 := exp_pos (-g p)
      have h6 := h0 p
      have h7 := h1 p
      change exp (-g p) ≤ 1 - g p / 2
      nlinarith
    refine h3.trans ?_
    rw [integral_sub (integrable_const _) (hgi.div_const 2), integral_div]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [add_one_le_exp (-(m / 2))]
  have hint : Integrable (fun S : Fin n → Ω ↦ ∏ i, exp (-g (S i)))
      (Measure.pi fun _ ↦ P) := Integrable.fintype_prod (f := fun (_ : Fin n) p ↦ exp (-g p)) fun _ ↦ he
  have e (S : Fin n → Ω) : exp (n * m / 2 - ∑ i, g (S i)) =
      exp (n * m / 2) * ∏ i, exp (-g (S i)) := by
    rw [← exp_sum, ← exp_add, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (ae_of_all _ fun S ↦ by positivity), integral_const_mul,
    integral_fintype_prod_eq_pow (fun p ↦ exp (-g p)), Fintype.card_fin, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc exp (n * m / 2) * (∫ p, exp (-g p) ∂P) ^ n
      ≤ exp (n * m / 2) * exp (-(m / 2)) ^ n := by
        gcongr
    _ = 1 := by rw [← exp_natCast_mul, ← exp_add]; ring_nf; simp

/-- The samples for which the bound fails at `w`. -/
def badSet (P : Measure (H × ℝ)) (a δ : ℝ) (n : ℕ) (w : H) : Set (Fin n → H × ℝ) :=
  {S | 24 * ((1 / n) * ∑ i, sgLoss a w (S i)) + (4 * ‖w‖ ^ 2 + 8 * log (1 / δ)) / n <
    ∫ p, sgLoss a w p ∂P}

section Posterior

variable {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H) (a : ℝ) (θ : EuclideanSpace ℝ (Fin d))

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
/-- The marginal of the posterior in the direction of one example. -/
lemma exists_dual {p : H × ℝ} (hp : ‖p.2 • p.1‖ ≤ 1) :
    ∃ L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)), ‖L‖ ≤ 1 ∧
      ∀ v, sgLoss a (A (θ + (1 : ℝ) • v)) p = sg (p.2 * ⟪p.1, A θ⟫_ℝ + a + L v) := by
  refine ⟨(innerSL ℝ (p.2 • p.1)).comp A.toContinuousLinearMap, ?_, fun v ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have h1 := norm_inner_le_norm (𝕜 := ℝ) (p.2 • p.1) (A v)
    rw [A.norm_map] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  · have h1 : ((innerSL ℝ (p.2 • p.1)).comp A.toContinuousLinearMap) v = p.2 * ⟪p.1, A v⟫_ℝ := by
      change ⟪p.2 • p.1, A v⟫_ℝ = _
      rw [real_inner_smul_left]
    rw [h1, sgLoss, one_smul, map_add, inner_add_right]
    ring_nf

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
lemma continuous_shift : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ A (θ + (1 : ℝ) • v) :=
  A.continuous.comp (by fun_prop)

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
lemma posterior_emp {p : H × ℝ} (hp : ‖p.2 • p.1‖ ≤ 1) :
    Integrable (fun v ↦ sgLoss a (A (θ + (1 : ℝ) • v)) p)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    sgLoss a (A θ) p / 4 ≤
      ∫ v, sgLoss a (A (θ + (1 : ℝ) • v)) p ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
    ∫ v, sgLoss a (A (θ + (1 : ℝ) • v)) p ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      3 * sgLoss a (A θ) p := by
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ sgLoss a (A (θ + (1 : ℝ) • v)) p :=
    (continuous_sgLoss_left a p).comp (continuous_shift A θ)
  refine ⟨Integrable.of_bound hc.aestronglyMeasurable 1
    (ae_of_all _ fun v ↦ norm_sgLoss_le _ _ _), ?_⟩
  obtain ⟨L, hL, hLv⟩ := exists_dual A a θ hp
  simp only [hLv]
  exact stdGaussian_sg L hL _

lemma posterior_pop (P : Measure (H × ℝ)) [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, ‖p.2 • p.1‖ ≤ 1) :
    Integrable (fun v ↦ ∫ p, sgLoss a (A (θ + (1 : ℝ) • v)) p ∂P)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    (∫ p, sgLoss a (A θ) p ∂P) / 4 ≤ ∫ v, ∫ p, sgLoss a (A (θ + (1 : ℝ) • v)) p ∂P
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin d) × (H × ℝ) ↦
      sgLoss a (A (θ + (1 : ℝ) • q.1)) q.2 :=
    continuous_sgLoss a ((continuous_shift A θ).comp continuous_fst) continuous_snd
  have hjoint : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (H × ℝ) ↦
      sgLoss a (A (θ + (1 : ℝ) • q.1)) q.2)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod P) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ norm_sgLoss_le _ _ _)
  refine ⟨hjoint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hjoint, ← integral_div]
  refine integral_mono_ae ((integrable_sgLoss P a _).div_const 4) hjoint.integral_prod_right ?_
  filter_upwards [hP] with p hp
  exact (posterior_emp A a θ hp).2.1

end Posterior

/-- The exponent of the PAC-Bayes argument. -/
noncomputable def pacExp (P : Measure (H × ℝ)) (a : ℝ) {n : ℕ} (w : H) (S : Fin n → H × ℝ) : ℝ :=
  n * (∫ p, sgLoss a w p ∂P) / 2 - ∑ i, sgLoss a w (S i)

omit [SecondCountableTopology H] in
lemma continuous_pacExp (P : Measure (H × ℝ)) [IsProbabilityMeasure P] (a : ℝ) {n : ℕ}
    {X : Type*} [TopologicalSpace X] {f : X → H} {g : X → Fin n → H × ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun q ↦ pacExp P a (f q) (g q) := by
  have h0 : Continuous fun q ↦ ∫ p, sgLoss a (f q) p ∂P :=
    (continuous_integral_sgLoss P a).comp hf
  have h1 : Continuous fun q ↦ n * (∫ p, sgLoss a (f q) p ∂P) / 2 :=
    (continuous_const.mul h0).div_const 2
  have h2 (i : Fin n) : Continuous fun q ↦ sgLoss a (f q) (g q i) :=
    continuous_sgLoss a hf ((continuous_apply i).comp hg)
  have h3 : Continuous fun q ↦ ∑ i, sgLoss a (f q) (g q i) :=
    continuous_finsetSum _ fun i _ ↦ h2 i
  exact h1.sub h3

/-- A sample on which the bound fails has a large average exponent under the posterior. -/
lemma lt_posterior_pacExp {d n : ℕ} (hn : 0 < n) (P : Measure (H × ℝ)) [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, ‖p.2 • p.1‖ ≤ 1) (A : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H) (a : ℝ) {δ : ℝ}
    (θ : EuclideanSpace ℝ (Fin d)) {S : Fin n → H × ℝ} (hS : ∀ i, ‖(S i).2 • (S i).1‖ ≤ 1)
    (hbad : S ∈ badSet P a δ n (A θ)) :
    ‖θ‖ ^ 2 / 2 + log (1 / δ) < ∫ v, pacExp P a (A (θ + (1 : ℝ) • v)) S
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hmi, hpop⟩ := posterior_pop A a θ P hP
  have hsi (i : Fin n) := (posterior_emp A a θ (hS i)).1
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (posterior_emp A a θ (hS i)).2.2
  rw [← Finset.mul_sum] at hsum
  unfold pacExp
  rw [integral_sub ((hmi.const_mul _).div_const 2) (integrable_finsetSum _ fun i _ ↦ hsi i),
    integral_div, integral_const_mul, integral_finsetSum _ fun i _ ↦ hsi i]
  have hbad' : 24 * ((1 / n) * ∑ i, sgLoss a (A θ) (S i)) +
      (4 * ‖A θ‖ ^ 2 + 8 * log (1 / δ)) / n < ∫ p, sgLoss a (A θ) p ∂P := hbad
  rw [A.norm_map] at hbad'
  have h1 := mul_lt_mul_of_pos_left hbad' hn0
  have e : (n : ℝ) * (24 * ((1 / n) * ∑ i, sgLoss a (A θ) (S i)) +
      (4 * ‖θ‖ ^ 2 + 8 * log (1 / δ)) / n) =
      24 * ∑ i, sgLoss a (A θ) (S i) + (4 * ‖θ‖ ^ 2 + 8 * log (1 / δ)) := by field_simp
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left hpop hn0.le
  linarith

/-- PAC-Bayes with prior `N(0, I)` and posteriors `N(θ, I)`. -/
lemma gaussian_pac {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hf : Measurable (Function.uncurry f))
    (hmom : ∀ θ, ∫⁻ ω, ENNReal.ofReal (exp (f θ ω)) ∂μ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ θ, ‖θ‖ ^ 2 / 2 + log (1 / δ) < ∫ v, f (θ + (1 : ℝ) • v) ω
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans (TauCeti.measure_exists_integral_gt_klDiv_add_log_le μ
    (TauCeti.gaussianLocationKernel (EuclideanSpace ℝ (Fin d)) 1 0) hf (ae_of_all _ hmom) hδ)
  rintro ω ⟨θ, hθ⟩
  have hkl : klDiv (TauCeti.gaussianLocationKernel (EuclideanSpace ℝ (Fin d)) 1 θ)
      (TauCeti.gaussianLocationKernel (EuclideanSpace ℝ (Fin d)) 1 0) =
      ENNReal.ofReal (‖θ‖ ^ 2 / 2) := by
    rw [TauCeti.klDiv_gaussianLocationKernel one_ne_zero, sub_zero]; norm_num
  refine ⟨TauCeti.gaussianLocationKernel (EuclideanSpace ℝ (Fin d)) 1 θ, inferInstance,
    by rw [hkl]; exact ENNReal.ofReal_ne_top, ?_⟩
  have hfS : Measurable fun θ' : EuclideanSpace ℝ (Fin d) ↦ f θ' ω :=
    hf.comp measurable_prodMk_right
  have hT : AEMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦ θ + (1 : ℝ) • v)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by fun_prop
  rw [hkl, ENNReal.toReal_ofReal (by positivity), TauCeti.gaussianLocationKernel_apply,
    integral_map hT hfS.aestronglyMeasurable]
  exact hθ

omit [SecondCountableTopology H] in
lemma lintegral_pacExp_le_one (P : Measure (H × ℝ)) [IsProbabilityMeasure P] (a : ℝ) (n : ℕ)
    (w : H) : ∫⁻ S : Fin n → H × ℝ, ENNReal.ofReal (exp (pacExp P a w S))
      ∂Measure.pi (fun _ ↦ P) ≤ 1 :=
  lintegral_exp_le_one P n (g := sgLoss a w) (continuous_sgLoss_right a w).measurable
    (fun _ ↦ (sg_pos _).le) fun _ ↦ sg_le_one _

lemma measurable_pacExp (P : Measure (H × ℝ)) [IsProbabilityMeasure P] (a : ℝ) {d n : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H) :
    Measurable (Function.uncurry fun (θ : EuclideanSpace ℝ (Fin d)) (S : Fin n → H × ℝ) ↦
      pacExp P a (A θ) S) := by
  have h : Continuous fun q : EuclideanSpace ℝ (Fin d) × (Fin n → H × ℝ) ↦
      pacExp P a (A q.1) q.2 :=
    continuous_pacExp P a (A.continuous.comp continuous_fst) continuous_snd
  exact h.measurable

/-- The bound on the range of an isometric embedding of a Euclidean space. -/
lemma measure_bad_finite {d n : ℕ} (hn : 0 < n) (P : Measure (H × ℝ)) [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, ‖p.2 • p.1‖ ≤ 1) (A : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H) (a : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) (⋃ θ, badSet P a δ n (A θ)) ≤ ENNReal.ofReal δ := by
  have hgood : ∀ᵐ S : Fin n → H × ℝ ∂Measure.pi (fun _ ↦ P), ∀ i, ‖(S i).2 • (S i).1‖ ≤ 1 :=
    ae_all_iff.2 fun i ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ P) i).ae hP
  refine le_trans (measure_mono_ae ?_) (gaussian_pac (Measure.pi fun _ : Fin n ↦ P)
    (measurable_pacExp P a A) (fun θ ↦ lintegral_pacExp_le_one P a n (A θ)) hδ)
  filter_upwards [hgood] with S hS hbad
  obtain ⟨θ, hθ⟩ := Set.mem_iUnion.1 hbad
  exact ⟨θ, lt_posterior_pacExp hn P hP A a θ hS hθ⟩

/-- The uniform bound over the whole Hilbert space. -/
theorem measure_bad_le [CompleteSpace H] {n : ℕ} (hn : 0 < n) (P : Measure (H × ℝ))
    [IsProbabilityMeasure P] (hP : ∀ᵐ p ∂P, ‖p.2 • p.1‖ ≤ 1) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) (⋃ w, badSet P a δ n w) ≤ ENNReal.ofReal δ := by
  -- finite-dimensional subspaces that exhaust `H`
  set V : ℕ → Submodule ℝ H := fun k ↦
    Submodule.span ℝ (TopologicalSpace.denseSeq H '' Set.Iio k) with hV
  have hfin (k : ℕ) : FiniteDimensional ℝ (V k) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio k).image _)
  have hmono : Monotone V := fun k l hkl ↦
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hkl))
  have hdense : ⊤ ≤ (⨆ k, V k).topologicalClosure := by
    have h1 : Set.range (TopologicalSpace.denseSeq H) ⊆ (⨆ k, V k : Submodule ℝ H) := by
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_iSup_of_mem (k + 1)
        (Submodule.subset_span ⟨k, Set.mem_Iio.2 k.lt_succ_self, rfl⟩)
    intro w _
    exact closure_mono h1 (TopologicalSpace.denseRange_denseSeq H w)
  set A : (k : ℕ) → EuclideanSpace ℝ (Fin (Module.finrank ℝ (V k))) →ₗᵢ[ℝ] H := fun k ↦
    (V k).subtypeₗᵢ.comp (stdOrthonormalBasis ℝ (V k)).repr.symm.toLinearIsometry with hA
  have hrange (k : ℕ) (w : H) : ∃ θ, A k θ = (V k).starProjection w :=
    ⟨(stdOrthonormalBasis ℝ (V k)).repr ((V k).orthogonalProjectionOnto w), by simp [hA]⟩
  set B : ℕ → Set (Fin n → H × ℝ) := fun k ↦ ⋃ θ, badSet P a δ n (A k θ) with hB
  have hsub : ⋃ w, badSet P a δ n w ⊆ ⋃ N, ⋂ k ≥ N, B k := by
    intro S hS
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hS
    have hlim := Submodule.starProjection_tendsto_self V hmono w hdense
    have hlc : Continuous fun w : H ↦ 24 * ((1 / n) * ∑ i, sgLoss a w (S i)) +
        (4 * ‖w‖ ^ 2 + 8 * log (1 / δ)) / n := by
      have h1 : Continuous fun w : H ↦ ∑ i, sgLoss a w (S i) :=
        continuous_finsetSum _ fun i _ ↦ continuous_sgLoss_left a (S i)
      have h2 : Continuous fun w : H ↦ (4 * ‖w‖ ^ 2 + 8 * log (1 / δ)) / n := by fun_prop
      exact (continuous_const.mul (continuous_const.mul h1)).add h2
    have hopen := isOpen_lt hlc (continuous_integral_sgLoss P a)
    have hev := hlim.eventually (hopen.mem_nhds hw)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun k hk ↦ ?_⟩
    obtain ⟨θ, hθ⟩ := hrange k w
    refine Set.mem_iUnion.2 ⟨θ, ?_⟩
    rw [hθ]
    exact hN k hk
  have hinc : Monotone fun N ↦ ⋂ k ≥ N, B k := fun N M hNM ↦
    Set.subset_iInter₂ fun k hk ↦ Set.iInter₂_subset k (hNM.trans hk)
  refine (measure_mono hsub).trans ?_
  rw [hinc.measure_iUnion]
  exact iSup_le fun N ↦ (measure_mono (Set.iInter₂_subset N le_rfl)).trans
    (measure_bad_finite hn P hP (A N) a hδ)

end LargeStepsizes
