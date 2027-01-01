import LargeStepsizes.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Topology
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# One step of GD pulls null sets back to null sets

The Jacobian determinant of `w ↦ w - η ∇L̃(w)` vanishes only on a null set. The paper says that the
zeros of a nonzero analytic function have no accumulation point, which fails in dimension two or
more. We use one-variable analyticity along the lines parallel to a separating direction, and Fubini.
-/

open Real MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace LargeStepsizes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {x : Fin n → E} {y : Fin n → ℝ} {lam η : ℝ}

/-- One step of GD. -/
noncomputable def gdMap (x : Fin n → E) (y : Fin n → ℝ) (lam η : ℝ) (w : E) : E :=
  w - η • (gradEmp x y w + lam • w)

/-- `ℓ''(yᵢxᵢᵀw) yᵢ²`. -/
noncomputable def curv (x : Fin n → E) (y : Fin n → ℝ) (w : E) (i : Fin n) : ℝ :=
  1 / (1 + exp (y i * ⟪x i, w⟫_ℝ)) * (1 - 1 / (1 + exp (y i * ⟪x i, w⟫_ℝ))) * (y i * y i)

/-- The derivative of `gdMap`. -/
noncomputable def gdDeriv (x : Fin n → E) (y : Fin n → ℝ) (lam η : ℝ) (w : E) : E →L[ℝ] E :=
  (1 - η * lam) • ContinuousLinearMap.id ℝ E -
    (η * (1 / n)) • ∑ i, curv x y w i • (innerSL ℝ (x i)).smulRight (x i)

lemma gdDeriv_apply (w v : E) : gdDeriv x y lam η w v =
    (1 - η * lam) • v - (η * (1 / n)) • ∑ i, (curv x y w i * ⟪x i, v⟫_ℝ) • x i := by
  simp [gdDeriv, sum_apply, smul_smul]

lemma hasFDerivAt_gdMap (w : E) : HasFDerivAt (gdMap x y lam η) (gdDeriv x y lam η w) w := by
  have h₁ (i : Fin n) : HasFDerivAt
      (fun w ↦ (-(1 / (1 + exp (y i * ⟪x i, w⟫_ℝ))) * y i) • x i)
      ((curv x y w i • innerSL ℝ (x i)).smulRight (x i)) w := by
    refine HasFDerivAt.smul_const ?_ (x i)
    have h := ((hasDerivAt_sig (y i * ⟪x i, w⟫_ℝ)).comp_hasFDerivAt w
      ((innerSL ℝ (x i)).hasFDerivAt.const_mul (y i))).neg.mul_const (y i)
    refine h.congr_fderiv ?_
    ext v
    simp [curv]
    ring
  have h₂ := (hasFDerivAt_id w).sub ((((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    h₁ i).const_smul (1 / n : ℝ)).add ((hasFDerivAt_id w).const_smul lam)).const_smul η)
  refine h₂.congr_fderiv ?_
  ext v
  simp only [gdDeriv_apply, sub_apply, smul_apply,
    add_apply, sum_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  module

section Measure

variable [FiniteDimensional ℝ E]

/-- The matrix of `gdDeriv` in an orthonormal basis. -/
noncomputable def gdMatrix (x : Fin n → E) (y : Fin n → ℝ) (lam η : ℝ) (w : E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun j k ↦
  (1 - η * lam) * (if j = k then 1 else 0) - η * (1 / n) * ∑ i, curv x y w i *
    (⟪x i, stdOrthonormalBasis ℝ E k⟫_ℝ * ⟪stdOrthonormalBasis ℝ E j, x i⟫_ℝ)

lemma det_gdDeriv (w : E) : (gdDeriv x y lam η w).det = (gdMatrix x y lam η w).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (stdOrthonormalBasis ℝ E).toBasis]
  congr 1
  ext j k
  rw [LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe, gdDeriv_apply, gdMatrix,
    inner_sub_right, real_inner_smul_right, inner_sum,
    (stdOrthonormalBasis ℝ E).inner_eq_ite, mul_assoc]

lemma analyticAt_det_line (w v : E) (s : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ (gdMatrix x y lam η (w + s • v)).det) s := by
  have hσ (i : Fin n) : AnalyticAt ℝ (fun s : ℝ ↦ 1 / (1 + exp (y i * ⟪x i, w + s • v⟫_ℝ))) s := by
    simp only [inner_add_right, real_inner_smul_right]
    exact analyticAt_const.fun_div (analyticAt_const.fun_add (AnalyticAt.rexp
      (analyticAt_const.fun_mul (analyticAt_const.fun_add
        (analyticAt_id.fun_mul analyticAt_const))))) (by positivity)
  have hentry (j k : Fin (Module.finrank ℝ E)) :
      AnalyticAt ℝ (fun s : ℝ ↦ gdMatrix x y lam η (w + s • v) j k) s := by
    unfold gdMatrix curv
    exact analyticAt_const.fun_sub (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _
      fun i _ ↦ (((hσ i).fun_mul (analyticAt_const.fun_sub (hσ i))).fun_mul
        analyticAt_const).fun_mul analyticAt_const))
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun j _ ↦ hentry (σ j) j)

/-- Every line parallel to a separating direction contains a point with nonzero Jacobian. -/
lemma exists_det_ne_zero {v : E} (hv : ∀ i, 0 < y i * ⟪x i, v⟫_ℝ) (hn : 0 < n) (hη : 0 < η)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤) (w : E) :
    ∃ s : ℝ, (gdMatrix x y lam η (w + s • v)).det ≠ 0 := by
  by_cases hηl : η * lam = 1
  · -- the Jacobian is a multiple of a positive definite operator
    refine ⟨0, ?_⟩
    rw [zero_smul, add_zero, ← det_gdDeriv, ContinuousLinearMap.det, Ne,
      LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : gdDeriv x y lam η w u = 0 := hu
    have h1 := congrArg (⟪u, ·⟫_ℝ) hu'
    simp only [gdDeriv_apply, hηl, sub_self, zero_smul, zero_sub, inner_neg_right,
      real_inner_smul_right, inner_sum, inner_zero_right, neg_eq_zero, mul_eq_zero] at h1
    have hn' : (1 / n : ℝ) ≠ 0 := by positivity
    have h2 := (h1.resolve_left (by simp [hη.ne', hn.ne']))
    have hcurv (i : Fin n) : 0 < curv x y w i := by
      have hy : y i ≠ 0 := by rintro h0; simpa [h0] using hv i
      have : 1 / (1 + exp (y i * ⟪x i, w⟫_ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [exp_pos (y i * ⟪x i, w⟫_ℝ)]
      exact mul_pos (mul_pos (by positivity) (by linarith)) (mul_self_pos.2 hy)
    have h3 (i : Fin n) : ⟪x i, u⟫_ℝ = 0 := by
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ by
        rw [real_inner_comm (x i) u, mul_assoc]
        exact mul_nonneg (hcurv i).le (mul_self_nonneg _))).1 h2 i (Finset.mem_univ i)
      rw [real_inner_comm (x i) u, mul_assoc] at h4
      exact mul_self_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (hcurv i).ne')
    have h5 : u ∈ (Submodule.span ℝ (Set.range x))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact h3 i
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
    simpa [hspan] using h5
  · -- at infinity the Jacobian tends to `(1 - ηλ) I`
    have hlim : Tendsto (fun s : ℝ ↦ (gdMatrix x y lam η (w + s • v)).det) atTop
        (𝓝 ((1 - η * lam) • (1 : Matrix (Fin (Module.finrank ℝ E)) _ ℝ)).det) := by
      refine ((continuous_id.matrix_det).tendsto _).comp ?_
      refine tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun k ↦ ?_
      have hσ (i : Fin n) : Tendsto (fun s : ℝ ↦
          1 / (1 + exp (y i * ⟪x i, w + s • v⟫_ℝ))) atTop (𝓝 0) := by
        simp only [one_div]
        refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
          (tendsto_exp_atTop.comp ?_))
        have e (s : ℝ) : y i * ⟪x i, w + s • v⟫_ℝ =
            y i * ⟪x i, w⟫_ℝ + s * (y i * ⟪x i, v⟫_ℝ) := by
          rw [inner_add_right, real_inner_smul_right]; ring
        simp only [e]
        exact tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const (hv i))
      have hc (i : Fin n) : Tendsto (fun s : ℝ ↦ curv x y (w + s • v) i) atTop (𝓝 0) := by
        have := ((hσ i).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hσ i))).mul_const (y i * y i)
        simpa [curv] using this
      have := (tendsto_const_nhds (x := (1 - η * lam) * (if j = k then (1 : ℝ) else 0))).sub
        ((tendsto_finsetSum Finset.univ fun i _ ↦ (hc i).mul_const
          (⟪x i, stdOrthonormalBasis ℝ E k⟫_ℝ * ⟪stdOrthonormalBasis ℝ E j, x i⟫_ℝ)).const_mul
            (η * (1 / n)))
      simpa [gdMatrix, Matrix.one_apply] using this
    have hne : ((1 - η * lam) • (1 : Matrix (Fin (Module.finrank ℝ E)) _ ℝ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hηl))
    exact (hlim.eventually_ne hne).exists

variable [MeasurableSpace E] [BorelSpace E]

/-- One step of GD is quasi-measure-preserving when the data span the space. -/
theorem quasiMeasurePreserving_gdMap {v : E} (hv : ∀ i, 0 < y i * ⟪x i, v⟫_ℝ) (hn : 0 < n)
    (hη : 0 < η) (hspan : Submodule.span ℝ (Set.range x) = ⊤) :
    QuasiMeasurePreserving (gdMap x y lam η) (volume : Measure E) volume := by
  have hfd (w : E) : fderiv ℝ (gdMap x y lam η) w = gdDeriv x y lam η w :=
    (hasFDerivAt_gdMap w).fderiv
  set s : Set E := {w | (fderiv ℝ (gdMap x y lam η) w).det ≠ 0} with hs
  have hsm : MeasurableSet s :=
    (TauCeti.measurable_det_fderiv ℝ (gdMap x y lam η)) (measurableSet_singleton 0).compl
  have hae : ∀ᵐ w : E, w ∈ s := by
    refine ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ E v) (volume : Measure ℝ)
      volume hsm fun w ↦ ?_
    obtain ⟨s₀, hs₀⟩ := exists_det_ne_zero (lam := lam) hv hn hη hspan w
    have hcod := AnalyticOnNhd.preimage_zero_mem_codiscrete
      (f := fun s : ℝ ↦ (gdMatrix x y lam η (w + s • v)).det)
      (fun s _ ↦ analyticAt_det_line w v s) hs₀
    have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ hcod
    rw [Measure.restrict_univ] at this
    filter_upwards [this] with r hr
    simpa [hs, hfd, det_gdDeriv, LinearMap.toSpanSingleton_apply] using hr
  have := TauCeti.quasiMeasurePreserving_volume_restrict_of_det_fderiv_ne_zero
    (f := gdMap x y lam η) (s := s) hsm.nullMeasurableSet fun w hw ↦ hw
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at this

end Measure

end LargeStepsizes
