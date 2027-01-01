import LargeStepsizes.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Basic facts (Lemmas 2, 4 and 5 of the paper)

`gradEmp x y w` is `∇L(w)` and `gradPot x y w` is the gradient potential `G(w)`.
-/

open Real
open scoped InnerProductSpace Gradient

namespace LargeStepsizes

lemma hasDerivAt_logisticLoss (z : ℝ) : HasDerivAt logisticLoss (-(1 / (1 + exp z))) z := by
  have h : HasDerivAt logisticLoss (exp (-z) * -1 / (1 + exp (-z))) z :=
    (((hasDerivAt_neg z).exp).const_add 1).log (by positivity)
  refine h.congr_deriv ?_
  rw [exp_neg]
  field_simp
  ring

section Gradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ}

/-- `∇L̃(w) = -(1/n) ∑ᵢ yᵢxᵢ / (1 + exp(yᵢxᵢᵀw)) + λw`. -/
theorem hasGradientAt_regRisk (x : Fin n → H) (y : Fin n → ℝ) (lam : ℝ) (w : H) :
    HasGradientAt (regRisk x y lam)
      ((1 / n : ℝ) • ∑ i, (-(1 / (1 + exp (y i * ⟪x i, w⟫_ℝ))) * y i) • x i + lam • w) w := by
  have h₁ (i : Fin n) : HasFDerivAt (fun w ↦ logisticLoss (y i * ⟪x i, w⟫_ℝ))
      ((-(1 / (1 + exp (y i * ⟪x i, w⟫_ℝ)))) • y i • innerSL ℝ (x i)) w :=
    (hasDerivAt_logisticLoss _).comp_hasFDerivAt w
      ((innerSL ℝ (x i)).hasFDerivAt.const_mul (y i))
  have h₂ := ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h₁ i).const_mul (1 / n : ℝ)).add
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (lam / 2))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h₂.congr_fderiv ?_
  ext v
  simp [Finset.mul_sum, mul_assoc]
  ring

/-- The explicit form of (GD). -/
theorem gd_succ (x : Fin n → H) (y : Fin n → ℝ) (lam η : ℝ) (w₀ : H) (t : ℕ) :
    gd x y lam η w₀ (t + 1) = gd x y lam η w₀ t -
      η • ((1 / n : ℝ) • ∑ i, (-(1 / (1 + exp (y i * ⟪x i, gd x y lam η w₀ t⟫_ℝ))) * y i) • x i +
        lam • gd x y lam η w₀ t) := by
  rw [gd, TauCeti.gradientDescent_succ, TauCeti.gradientStep_def,
    (hasGradientAt_regRisk x y lam _).gradient, gd]

end Gradient


/-! ### Scalar facts on the logistic loss -/

lemma logisticLoss_nonneg (z : ℝ) : 0 ≤ logisticLoss z :=
  log_nonneg (by linarith [exp_pos (-z)])

lemma logisticLoss_le_exp (z : ℝ) : logisticLoss z ≤ exp (-z) := by
  have := log_le_sub_one_of_pos (show 0 < 1 + exp (-z) by positivity)
  unfold logisticLoss
  linarith

/-- Lemma 2: `|ℓ'(z)| ≤ ℓ(z)`. -/
lemma sig_le_logisticLoss (z : ℝ) : 1 / (1 + exp z) ≤ logisticLoss z := by
  have h := one_sub_inv_le_log_of_pos (show 0 < 1 + exp (-z) by positivity)
  refine le_trans (le_of_eq ?_) h
  rw [exp_neg]
  field_simp
  ring

lemma logisticLoss_le_two_sig {z : ℝ} (hz : 0 ≤ z) : logisticLoss z ≤ 2 * (1 / (1 + exp z)) := by
  refine (logisticLoss_le_exp z).trans ?_
  have : 1 ≤ exp z := one_le_exp hz
  rw [exp_neg, mul_one_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- A function with second derivative at most `M` on `[0, 1]`. -/
lemma le_of_second_deriv_le {f f' f'' : ℝ → ℝ} {M : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : ∀ s, HasDerivAt f' (f'' s) s) (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, f'' s ≤ M) :
    f 1 ≤ f 0 + f' 0 + M / 2 := by
  have h₁ (s : ℝ) : HasDerivAt (fun s ↦ f' s - M * s) (f'' s - M) s :=
    ((hf' s).fun_sub ((hasDerivAt_id' s).const_mul M)).congr_deriv (by ring)
  have a₁ : AntitoneOn (fun s ↦ f' s - M * s) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (h₁ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (h₁ s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(h₁ s).deriv]
    linarith [hM s (interior_subset hs)]
  have h₂ (s : ℝ) : HasDerivAt (fun s ↦ f s - f' 0 * s - M / 2 * s ^ 2)
      (f' s - f' 0 - M * s) s :=
    (((hf s).fun_sub ((hasDerivAt_id' s).const_mul (f' 0))).fun_sub
      ((hasDerivAt_pow 2 s).const_mul (M / 2))).congr_deriv (by push_cast; ring)
  have a₂ : AntitoneOn (fun s ↦ f s - f' 0 * s - M / 2 * s ^ 2) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (h₂ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (h₂ s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(h₂ s).deriv]
    have := a₁ (Set.left_mem_Icc.2 zero_le_one) (interior_subset hs) (interior_subset hs).1
    simp only at this
    linarith
  have := a₂ (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only at this
  linarith

/-- `-ℓ'` has derivative `-ℓ''`, written so that `ℓ'' = σ(1 - σ)` with `σ = 1/(1 + exp z)`. -/
lemma hasDerivAt_sig (z : ℝ) : HasDerivAt (fun z ↦ 1 / (1 + exp z))
    (-(1 / (1 + exp z) * (1 - 1 / (1 + exp z)))) z := by
  have h := ((hasDerivAt_exp z).const_add 1).inv (by positivity)
  simp only [one_div]
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Convexity of the logistic loss. -/
lemma logisticLoss_tangent (a b : ℝ) :
    logisticLoss a - 1 / (1 + exp a) * (b - a) ≤ logisticLoss b := by
  -- `f s = -ℓ(a + s (b - a))` has nonpositive second derivative
  have h₀ (s : ℝ) : HasDerivAt (fun s ↦ a + s * (b - a)) (b - a) s := by
    simpa using ((hasDerivAt_id s).mul_const (b - a)).const_add a
  have := le_of_second_deriv_le (f := fun s ↦ -logisticLoss (a + s * (b - a)))
    (f' := fun s ↦ 1 / (1 + exp (a + s * (b - a))) * (b - a))
    (f'' := fun s ↦ -(1 / (1 + exp (a + s * (b - a))) *
      (1 - 1 / (1 + exp (a + s * (b - a))))) * (b - a) * (b - a)) (M := 0)
    (fun s ↦ (((hasDerivAt_logisticLoss _).comp s (h₀ s)).neg).congr_deriv (by ring))
    (fun s ↦ ((hasDerivAt_sig _).comp s (h₀ s)).mul_const (b - a)) fun s _ ↦ by
      have h1 : 0 ≤ 1 / (1 + exp (a + s * (b - a))) := by positivity
      have h2 : 1 / (1 + exp (a + s * (b - a))) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [exp_pos (a + s * (b - a))]
      nlinarith [mul_nonneg (mul_nonneg h1 (sub_nonneg.2 h2)) (mul_self_nonneg (b - a))]
  simp only [one_mul, zero_mul, add_zero, zero_div, add_sub_cancel] at this
  linarith

/-! ### The empirical risk -/

section Emp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
  {x : Fin n → H} {y : Fin n → ℝ} {γ : ℝ} {wStar : H}

/-- `∇L(w)`. -/
noncomputable def gradEmp (x : Fin n → H) (y : Fin n → ℝ) (w : H) : H :=
  (1 / n : ℝ) • ∑ i, (-(1 / (1 + exp (y i * ⟪x i, w⟫_ℝ))) * y i) • x i

/-- The gradient potential `G(w) = (1/n) ∑ᵢ 1 / (1 + exp(yᵢxᵢᵀw))`. -/
noncomputable def gradPot (x : Fin n → H) (y : Fin n → ℝ) (w : H) : ℝ :=
  (1 / n) * ∑ i, 1 / (1 + exp (y i * ⟪x i, w⟫_ℝ))

lemma avg_le_avg {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) :
    (1 / n : ℝ) * ∑ i, f i ≤ (1 / n : ℝ) * ∑ i, g i :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (by positivity)

lemma avg_const (hn : 0 < n) (c : ℝ) : (1 / n : ℝ) * ∑ _i : Fin n, c = c := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp
  field_simp

lemma inner_gradEmp (w u : H) : ⟪gradEmp x y w, u⟫_ℝ =
    (1 / n) * ∑ i, -(1 / (1 + exp (y i * ⟪x i, w⟫_ℝ))) * (y i * ⟪x i, u⟫_ℝ) := by
  simp only [gradEmp, real_inner_smul_left, sum_inner, mul_assoc]

lemma BoundedSeparable.abs_margin_le (h : BoundedSeparable x y γ wStar) (i : Fin n) (u : H) :
    |y i * ⟪x i, u⟫_ℝ| ≤ ‖u‖ := by
  have hy : |y i| = 1 := by rcases h.label i with h | h <;> simp [h]
  rw [abs_mul, hy, one_mul]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h.norm_le i))

lemma empRisk_nonneg (w : H) : 0 ≤ empRisk x y w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ logisticLoss_nonneg _)

lemma gradPot_nonneg (w : H) : 0 ≤ gradPot x y w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Lemma 4, part 3 (second inequality). -/
lemma gradPot_le_empRisk (w : H) : gradPot x y w ≤ empRisk x y w :=
  avg_le_avg fun _ ↦ sig_le_logisticLoss _

lemma gradPot_le_one (hn : 0 < n) (w : H) : gradPot x y w ≤ 1 := by
  rw [← avg_const hn 1]
  refine avg_le_avg fun i ↦ ?_
  rw [div_le_one (by positivity)]
  linarith [exp_pos (y i * ⟪x i, w⟫_ℝ)]

/-- Lemma 4, part 1 (first inequality). -/
lemma BoundedSeparable.gradPot_le_inner (h : BoundedSeparable x y γ wStar) (w : H) :
    γ * gradPot x y w ≤ -⟪gradEmp x y w, wStar⟫_ℝ := by
  rw [inner_gradEmp, gradPot, mul_left_comm, ← mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine avg_le_avg fun i ↦ ?_
  have : 0 ≤ 1 / (1 + exp (y i * ⟪x i, w⟫_ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (h.margin i) this]

/-- Lemma 4, part 2 (second inequality). -/
lemma BoundedSeparable.norm_gradEmp_le (h : BoundedSeparable x y γ wStar) (w : H) :
    ‖gradEmp x y w‖ ≤ gradPot x y w := by
  rw [gradEmp, norm_smul, gradPot, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
  have hy : |y i| = 1 := by rcases h.label i with h | h <;> simp [h]
  rw [norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hy,
    mul_one]
  exact mul_le_of_le_one_right (by positivity) (h.norm_le i)

/-- Lemma 4, part 2 (first inequality). -/
lemma BoundedSeparable.gradPot_le_norm (h : BoundedSeparable x y γ wStar) (w : H) :
    γ * gradPot x y w ≤ ‖gradEmp x y w‖ := by
  refine (h.gradPot_le_inner w).trans ?_
  have := abs_real_inner_le_norm (gradEmp x y w) wStar
  rw [h.norm_wStar, mul_one] at this
  exact (neg_le_abs _).trans this

/-- Lemma 4, part 4: correct classification makes `L` and `G` comparable. -/
lemma empRisk_le_two_gradPot {w : H} (h : ∀ i, 0 ≤ y i * ⟪x i, w⟫_ℝ) :
    empRisk x y w ≤ 2 * gradPot x y w := by
  rw [gradPot, mul_left_comm, Finset.mul_sum]
  exact avg_le_avg fun i ↦ logisticLoss_le_two_sig (h i)

lemma empRisk_convex (w u : H) :
    empRisk x y w + ⟪gradEmp x y w, u - w⟫_ℝ ≤ empRisk x y u := by
  rw [inner_gradEmp, empRisk, empRisk, ← mul_add, ← Finset.sum_add_distrib]
  refine avg_le_avg fun i ↦ ?_
  have := logisticLoss_tangent (y i * ⟪x i, w⟫_ℝ) (y i * ⟪x i, u⟫_ℝ)
  rw [inner_sub_right]
  linarith

lemma BoundedSeparable.empRisk_smul_le (h : BoundedSeparable x y γ wStar) (hn : 0 < n) {c : ℝ}
    (hc : 0 ≤ c) : empRisk x y (c • wStar) ≤ exp (-(γ * c)) := by
  rw [← avg_const hn (exp (-(γ * c)))]
  refine avg_le_avg fun i ↦ (logisticLoss_le_exp _).trans (exp_le_exp.2 ?_)
  rw [real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left (h.margin i) hc]

/-- Second-order upper bound along a segment on which `G ≤ M` (replaces the Hessian bound of
Lemma 4, part 3). -/
lemma BoundedSeparable.empRisk_add_le (h : BoundedSeparable x y γ wStar) (w d : H) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, gradPot x y (w + s • d) ≤ M) :
    empRisk x y (w + d) ≤ empRisk x y w + ⟪gradEmp x y w, d⟫_ℝ + M / 2 * ‖d‖ ^ 2 := by
  let a (i : Fin n) : ℝ := y i * ⟪x i, w⟫_ℝ
  let b (i : Fin n) : ℝ := y i * ⟪x i, d⟫_ℝ
  have hz (i : Fin n) (s : ℝ) : y i * ⟪x i, w + s • d⟫_ℝ = a i + s * b i := by
    simp only [a, b, inner_add_right, real_inner_smul_right]; ring
  have h₀ (i : Fin n) (s : ℝ) : HasDerivAt (fun s ↦ a i + s * b i) (b i) s := by
    simpa using ((hasDerivAt_id s).mul_const (b i)).const_add (a i)
  have key := le_of_second_deriv_le
    (f := fun s ↦ (1 / n : ℝ) * ∑ i, logisticLoss (a i + s * b i))
    (f' := fun s ↦ (1 / n : ℝ) * ∑ i, -(1 / (1 + exp (a i + s * b i))) * b i)
    (f'' := fun s ↦ (1 / n : ℝ) * ∑ i, 1 / (1 + exp (a i + s * b i)) *
      (1 - 1 / (1 + exp (a i + s * b i))) * b i * b i) (M := M * ‖d‖ ^ 2)
    (fun s ↦ (HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_logisticLoss _).comp s (h₀ i s)).const_mul _)
    (fun s ↦ (HasDerivAt.fun_sum fun i _ ↦
      (((hasDerivAt_sig _).comp s (h₀ i s)).neg.mul_const (b i)).congr_deriv
        (by ring)).const_mul _)
    fun s hs ↦ by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hM s hs) (sq_nonneg _))
      rw [gradPot, mul_assoc, Finset.sum_mul]
      refine avg_le_avg fun i ↦ ?_
      rw [hz]
      have h1 : 0 ≤ 1 / (1 + exp (a i + s * b i)) := by positivity
      have h2 : b i * b i ≤ ‖d‖ ^ 2 := by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_margin_le i d) 2
      nlinarith [mul_le_mul_of_nonneg_left h2 h1,
        mul_nonneg (mul_nonneg h1 h1) (mul_self_nonneg (b i))]
  have e₀ : empRisk x y w = (1 / n : ℝ) * ∑ i, logisticLoss (a i + 0 * b i) := by
    simp [empRisk, a]
  have e₁ : empRisk x y (w + d) = (1 / n : ℝ) * ∑ i, logisticLoss (a i + 1 * b i) := by
    simp only [empRisk]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hz, one_smul]
  rw [inner_gradEmp, e₀, e₁]
  simp only [zero_mul, add_zero] at key ⊢
  linarith

end Emp

/-! ### The regularized risk -/

section Reg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
  {x : Fin n → H} {y : Fin n → ℝ} {γ lam η : ℝ} {wStar : H}

/-- Strong convexity of `L̃`, as a quadratic lower bound. -/
lemma regRisk_strong (lam : ℝ) (w u : H) :
    regRisk x y lam w + ⟪gradEmp x y w + lam • w, u - w⟫_ℝ + lam / 2 * ‖u - w‖ ^ 2 ≤
      regRisk x y lam u := by
  have h := empRisk_convex (x := x) (y := y) w u
  have e : ‖u‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, u - w⟫_ℝ + ‖u - w‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  rw [regRisk, regRisk, inner_add_left, real_inner_smul_left, e]
  linarith

/-- The Polyak–Łojasiewicz inequality. -/
lemma regRisk_pl (hl : 0 < lam) (w u : H) :
    2 * lam * (regRisk x y lam w - regRisk x y lam u) ≤ ‖gradEmp x y w + lam • w‖ ^ 2 := by
  have h := regRisk_strong (x := x) (y := y) lam w u
  have e := norm_add_sq_real (gradEmp x y w + lam • w) (lam • (u - w))
  rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at e
  nlinarith [sq_nonneg ‖gradEmp x y w + lam • w + lam • (u - w)‖,
    mul_le_mul_of_nonneg_left h hl.le]

lemma empRisk_le_regRisk (hl : 0 ≤ lam) (w : H) : empRisk x y w ≤ regRisk x y lam w := by
  unfold regRisk
  have : 0 ≤ lam / 2 * ‖w‖ ^ 2 := by positivity
  linarith

lemma gd_zero [CompleteSpace H] (w₀ : H) : gd x y lam η w₀ 0 = w₀ :=
  TauCeti.gradientDescent_zero _ _ _

lemma gd_step [CompleteSpace H] (w₀ : H) (t : ℕ) : gd x y lam η w₀ (t + 1) =
    gd x y lam η w₀ t - η • (gradEmp x y (gd x y lam η w₀ t) + lam • gd x y lam η w₀ t) :=
  gd_succ x y lam η w₀ t

/-- **Lemma 5** (Parameter angle), in the nonstrict form that also covers `t = 0`. -/
lemma BoundedSeparable.inner_gd_nonneg [CompleteSpace H] (h : BoundedSeparable x y γ wStar)
    (hη : 0 < η) (hle : η * lam ≤ 1) (t : ℕ) : 0 ≤ ⟪gd x y lam η 0 t, wStar⟫_ℝ := by
  induction t with
  | zero => simp [gd_zero]
  | succ t ih =>
    rw [gd_step, inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left]
    have h₁ := h.gradPot_le_inner (gd x y lam η 0 t)
    have h₂ := mul_nonneg h.margin_pos.le (gradPot_nonneg (x := x) (y := y) (gd x y lam η 0 t))
    nlinarith [mul_nonneg (sub_nonneg.2 hle) ih, mul_nonneg hη.le (h₂.trans h₁)]

end Reg

/-- The dataset of Theorem 3 satisfies Assumption 1, as the paper claims. -/
theorem hardData_boundedSeparable {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ < 1 / 10) :
    BoundedSeparable (hardData γ) 1 γ !₂[1, 0] where
  norm_le i := by
    rw [EuclideanSpace.norm_eq]
    refine sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    fin_cases i <;> simp [hardData, Fin.sum_univ_two] <;> nlinarith
  label i := by simp
  margin_pos := h₀
  margin_le_one := by linarith
  norm_wStar := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  margin i := by fin_cases i <;> simp [hardData, PiLp.inner_apply, Fin.sum_univ_two]

end LargeStepsizes
