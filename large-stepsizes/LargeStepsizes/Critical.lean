import LargeStepsizes.NullPreimage
import LargeStepsizes.OneDim
import LargeStepsizes.SmallReg
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Theorem 7: the critical stepsize

The paper derives the Hessian at `w_λ` from an asymptotic expansion (Lemma D.2 of its reference
[wu2025benefits] and the Lambert W function). Only a lower bound on the curvature along the support
vectors is needed. It follows from the KKT conditions and `‖w_λ‖² ≤ 2 ln(1/λ) + ℓ²‖ŵ‖²`, where
`ℓ = ln(1/(λ ln(1/λ)))` and `ŵ` is the hard-margin solution.
-/

open Real MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
  {x : Fin n → H} {y : Fin n → ℝ} {γ lam η : ℝ} {wStar wMin : H}

/-! ### KKT conditions -/

/-- The hard-margin solution `ŵ` and the multipliers `qᵢ = yᵢβᵢ`. -/
lemma BoundedSeparable.kkt (h : BoundedSeparable x y γ wStar) (hs : SupportVectorsSpan x y) :
    ∃ (q : Fin n → ℝ) (w : H), (∀ i, 0 ≤ q i) ∧ (∀ i, 1 ≤ y i * ⟪x i, w⟫_ℝ) ∧
      (∀ u, ⟪w, u⟫_ℝ = ∑ i, q i * (y i * ⟪x i, u⟫_ℝ)) ∧ ‖w‖ ^ 2 = ∑ i, q i ∧
      Submodule.span ℝ (x '' {i | 0 < q i}) = Submodule.span ℝ (Set.range x) := by
  classical
  obtain ⟨β, hβ, hmax, hspan⟩ := hs
  have hy (i : Fin n) : y i * y i = 1 := by rcases h.label i with h | h <;> simp [h]
  set w := ∑ i, β i • x i with hw
  -- moving the `i`-th multiplier by `t`
  have hmove (i : Fin n) (t : ℝ) (ht : 0 ≤ y i * β i + t) :
      t * (1 - y i * ⟪x i, w⟫_ℝ) ≤ t ^ 2 / 2 := by
    have hfeas : β + Pi.single i (t * y i) ∈ dualFeasible y := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Pi.add_apply, Pi.single_eq_same]
        have : y j * (β j + t * y j) = y j * β j + t := by linear_combination t * hy j
        rw [this]; exact ht
      · simpa [Pi.single_eq_of_ne hj] using hβ j
    have h1 := isMaxOn_iff.1 hmax _ hfeas
    have e₁ : ∑ j, (β + Pi.single i (t * y i) : Fin n → ℝ) j • x j = w + (t * y i) • x i := by
      simp [add_smul, Finset.sum_add_distrib, hw, Pi.single_apply, ite_smul]
    have e₂ : ∑ j, (β + Pi.single i (t * y i) : Fin n → ℝ) j * y j = ∑ j, β j * y j + t := by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [mul_assoc, hy, mul_one]
    unfold dualObjective at h1
    rw [e₁, e₂, ← hw, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_comm] at h1
    have h2 : ‖x i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (h.norm_le i)
    have h3 : (t * y i) ^ 2 * ‖x i‖ ^ 2 ≤ t ^ 2 := by
      have : (t * y i) ^ 2 = t ^ 2 := by linear_combination t ^ 2 * hy i
      rw [this]; exact mul_le_of_le_one_right (sq_nonneg _) h2
    linarith
  have hge (i : Fin n) : 1 ≤ y i * ⟪x i, w⟫_ℝ := by
    by_contra! hc
    have := hmove i (1 - y i * ⟪x i, w⟫_ℝ) (by linarith [hβ i])
    nlinarith
  have heq (i : Fin n) : y i * β i * (y i * ⟪x i, w⟫_ℝ) = y i * β i := by
    rcases (hβ i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have : y i * ⟪x i, w⟫_ℝ = 1 := by
        by_contra hne
        have hgt : 0 < y i * ⟪x i, w⟫_ℝ - 1 := sub_pos.2 (lt_of_le_of_ne (hge i) (Ne.symm hne))
        set s := min (y i * β i) (y i * ⟪x i, w⟫_ℝ - 1)
        have hs0 : 0 < s := lt_min hpos hgt
        have h1 := hmove i (-s) (by linarith [min_le_left (y i * β i) (y i * ⟪x i, w⟫_ℝ - 1)])
        have h2 : s ≤ y i * ⟪x i, w⟫_ℝ - 1 := min_le_right _ _
        nlinarith
      rw [this, mul_one]
  have hinner (u : H) : ⟪w, u⟫_ℝ = ∑ i, y i * β i * (y i * ⟪x i, u⟫_ℝ) := by
    rw [hw, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
    linear_combination (-(β i * ⟪x i, u⟫_ℝ)) * hy i
  refine ⟨fun i ↦ y i * β i, w, hβ, hge, hinner, ?_, hspan⟩
  rw [← real_inner_self_eq_norm_sq, hinner]
  exact Finset.sum_congr rfl fun i _ ↦ heq i

/-! ### Curvature along the support vectors -/

/-- At the minimizer, the support vectors have a margin of at most `ℓ + O(1)`. -/
lemma BoundedSeparable.support_margin_le (h : BoundedSeparable x y γ wStar) (hn : 0 < n)
    (hl : 0 < lam) (hL : 1 ≤ log (1 / lam))
    (hsmall : lam * log (1 / lam) ^ 2 ≤ γ ^ 2 / (4 * n))
    (hmin : IsMinOn (regRisk x y lam) Set.univ wMin) {q : Fin n → ℝ} {w : H}
    (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, 1 ≤ y i * ⟪x i, w⟫_ℝ)
    (hinner : ∀ u, ⟪w, u⟫_ℝ = ∑ i, q i * (y i * ⟪x i, u⟫_ℝ)) (hnorm : ‖w‖ ^ 2 = ∑ i, q i)
    (i : Fin n) : 0 ≤ y i * ⟪x i, wMin⟫_ℝ ∧ (0 < q i →
      lam * log (1 / lam) * exp (-((2 + ‖w‖ ^ 2 * log (4 * n / γ ^ 2)) / q i)) ≤
        exp (-(y i * ⟪x i, wMin⟫_ℝ))) := by
  have hγ := h.margin_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hγ2 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le h.margin_le_one
  have hmle := h.min_le hn hl hL hmin
  have hnmin := h.norm_min_le hn hl hL hmin
  have hgrad := h.grad_min hn hl hmin
  set Λ := log (1 / lam) with hΛdef
  have hΛ0 : 0 < Λ := by linarith
  set z : Fin n → ℝ := fun j ↦ y j * ⟪x j, wMin⟫_ℝ with hz
  have hz0 (j : Fin n) : 0 ≤ z j := by
    refine margin_nonneg_of_empRisk hn ((empRisk_le_regRisk hl.le wMin).trans (hmle.trans ?_)) j
    have h1 : 2 * (lam * Λ ^ 2) / γ ^ 2 ≤ 2 * (γ ^ 2 / (4 * n)) / γ ^ 2 := by gcongr
    have h2 : 2 * (γ ^ 2 / (4 * n)) / γ ^ 2 = 1 / 2 / n := by field_simp; norm_num
    rw [h2] at h1
    refine h1.trans ?_
    gcongr
    linarith [log_two_gt_d9]
  refine ⟨hz0 i, fun hqi ↦ ?_⟩
  set a := lam * Λ with ha
  have ha0 : 0 < a := by positivity
  set ℓ := -log a with hℓ
  have hexpℓ : exp (-ℓ) = a := by rw [hℓ, neg_neg, exp_log ha0]
  -- `Λ ≤ 2 ℓ`
  have hΛℓ : Λ ≤ 2 * ℓ := by
    have h1 : log lam = -Λ := by rw [hΛdef, one_div, log_inv, neg_neg]
    have h2 : ℓ = Λ - log Λ := by rw [hℓ, ha, log_mul hl.ne' hΛ0.ne', h1]; ring
    have h3 := log_le_sub_one_of_pos (show 0 < Λ / 2 by positivity)
    rw [log_div hΛ0.ne' (by norm_num)] at h3
    linarith [log_two_lt_d9]
  have hℓ0 : 0 ≤ ℓ := by linarith
  -- a lower bound on every margin
  set C := log (4 * n / γ ^ 2) with hC
  have hlow (j : Fin n) : ℓ - C ≤ z j := by
    have h1 : gradPot x y wMin ≤ 2 * a / γ ^ 2 := by
      have h2 := h.gradPot_le_norm wMin
      rw [eq_neg_of_add_eq_zero_left hgrad, norm_neg, norm_smul, Real.norm_of_nonneg hl.le] at h2
      rw [le_div_iff₀ (by positivity)]
      have h3 : lam * ‖wMin‖ ≤ lam * (2 * (Λ / γ)) := by gcongr
      have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) hγ.le
      have h5 : lam * (2 * (Λ / γ)) * γ = 2 * a := by rw [ha]; field_simp
      linarith
    have h2 : (1 / n : ℝ) * (1 / (1 + exp (z j))) ≤ gradPot x y wMin := by
      rw [gradPot]
      gcongr
      exact Finset.single_le_sum
        (f := fun j ↦ 1 / (1 + exp (y j * ⟪x j, wMin⟫_ℝ))) (fun _ _ ↦ by positivity)
        (Finset.mem_univ j)
    have h3 : exp (-z j) / 2 ≤ 1 / (1 + exp (z j)) := by
      rw [exp_neg, div_le_div_iff₀ (by norm_num) (by positivity)]
      have := one_le_exp (hz0 j)
      have h4 : (exp (z j))⁻¹ * exp (z j) = 1 := inv_mul_cancel₀ (exp_pos _).ne'
      have h5 : (exp (z j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    have h4 : exp (-z j) ≤ exp (C - ℓ) := by
      rw [sub_eq_add_neg, exp_add, hexpℓ, hC, exp_log (by positivity)]
      have h5 : (1 / n : ℝ) * (exp (-z j) / 2) ≤ 2 * a / γ ^ 2 :=
        (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (h2.trans h1)
      have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 * n by positivity)
      have e₁ : 2 * (n : ℝ) * ((1 / n : ℝ) * (exp (-z j) / 2)) = exp (-z j) := by field_simp
      have e₂ : 2 * (n : ℝ) * (2 * a / γ ^ 2) = 4 * n / γ ^ 2 * a := by ring
      rwa [e₁, e₂] at h6
    linarith [exp_le_exp.1 h4]
  -- an upper bound on the projection of `w_λ` onto `ŵ`
  set b := ‖w‖ ^ 2 with hb
  have hb0 : 0 ≤ b := sq_nonneg _
  have hup : ⟪w, wMin⟫_ℝ ≤ b * ℓ + 2 := by
    have h1 := isMinOn_iff.1 hmin (ℓ • w) (Set.mem_univ _)
    have h2 : empRisk x y (ℓ • w) ≤ a := by
      rw [← hexpℓ, ← avg_const hn (exp (-ℓ))]
      refine avg_le_avg fun j ↦ (logisticLoss_le_exp _).trans (exp_le_exp.2 ?_)
      rw [real_inner_smul_right]
      nlinarith [mul_le_mul_of_nonneg_left (hw j) hℓ0]
    have h3 := empRisk_nonneg (x := x) (y := y) wMin
    rw [regRisk, regRisk, norm_smul, Real.norm_of_nonneg hℓ0, mul_pow, ← hb] at h1
    have h4 : lam / 2 * ‖wMin‖ ^ 2 ≤ lam / 2 * (2 * Λ + ℓ ^ 2 * b) := by
      have : lam / 2 * (2 * Λ) = a := by rw [ha]; ring
      linarith
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    refine (real_inner_le_norm _ _).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, ← hb]
    have h6 := mul_le_mul_of_nonneg_left h5 hb0
    have h7 := mul_le_mul_of_nonneg_left hΛℓ hb0
    linarith
  -- isolate the `i`-th term
  have hsum : q i * (z i - ℓ + C) ≤ 2 + b * C := by
    have h1 := Finset.single_le_sum (f := fun j ↦ q j * (z j - ℓ + C))
      (fun j _ ↦ mul_nonneg (hq j) (by linarith [hlow j])) (Finset.mem_univ i)
    refine h1.trans ?_
    have h2 : ∑ j, q j * (z j - ℓ + C) = ⟪w, wMin⟫_ℝ - b * ℓ + b * C := by
      rw [hinner, hnorm, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hz]; ring
    linarith
  have hC0 : 0 ≤ C := by
    refine log_nonneg ?_
    rw [le_div_iff₀ (by positivity)]; linarith
  have hfin : z i ≤ ℓ + (2 + b * C) / q i := by
    have : z i - ℓ + C ≤ (2 + b * C) / q i := by rw [le_div_iff₀ hqi]; linarith
    linarith
  calc a * exp (-((2 + b * C) / q i)) = exp (-(ℓ + (2 + b * C) / q i)) := by
        rw [neg_add, exp_add, hexpℓ]
    _ ≤ exp (-z i) := exp_le_exp.2 (neg_le_neg hfin)

/-- Strong monotonicity of `-ℓ'`-differences, for margins that are nonnegative at the start. -/
lemma sig_diff_mul_ge {z s : ℝ} (hz : 0 ≤ z) (hs : |s| ≤ 1) :
    exp (-z) / 24 * s ^ 2 ≤ (1 / (1 + exp z) - 1 / (1 + exp (z + s))) * s := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have he := exp_one_lt_d9
  set Z := exp z with hZ
  have hZ1 : 1 ≤ Z := one_le_exp hz
  have hZ0 : 0 < Z := by linarith
  set S := exp s with hS
  have hS0 : 0 < S := exp_pos _
  have hS1 : S ≤ exp 1 := exp_le_exp.2 hs2
  -- `s (e^s - 1) ≥ s² / e`
  have h1 : s ^ 2 / 2.72 ≤ s * (S - 1) := by
    rcases le_total 0 s with h | h
    · have := mul_le_mul_of_nonneg_left (add_one_le_exp s) h
      have h2 : s ^ 2 / 2.72 ≤ s ^ 2 := div_le_self (sq_nonneg _) (by norm_num)
      linarith
    · -- `1 - e^s ≥ -s e^s ≥ -s / e`
      have h2 := add_one_le_exp (-s)
      have h3 : S * exp (-s) = 1 := by rw [hS, ← exp_add, add_neg_cancel, exp_zero]
      have h4 : S * (-s + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h2 hS0.le).trans_eq h3
      have h5 : 1 / 2.72 ≤ S := by
        have h6 : exp (-1) ≤ S := exp_le_exp.2 hs1
        refine le_trans ?_ h6
        rw [exp_neg, ← one_div]
        gcongr
        linarith
      have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg s)
      have h8 := mul_le_mul_of_nonneg_left h4 (neg_nonneg.2 h)
      have : s ^ 2 / 2.72 = s ^ 2 * (1 / 2.72) := by ring
      linarith
  have e : (1 / (1 + Z) - 1 / (1 + exp (z + s))) * s =
      Z * (s * (S - 1)) / ((1 + Z) * (1 + Z * S)) := by
    rw [exp_add, ← hZ, ← hS]; field_simp; ring
  rw [e, exp_neg, ← hZ, le_div_iff₀ (by positivity)]
  have h2 : (1 + Z) * (1 + Z * S) ≤ 2 * Z * (3.72 * Z) := by
    have : Z * S ≤ Z * 2.72 := by gcongr; linarith
    gcongr <;> linarith
  calc Z⁻¹ / 24 * s ^ 2 * ((1 + Z) * (1 + Z * S))
      ≤ Z⁻¹ / 24 * s ^ 2 * (2 * Z * (3.72 * Z)) := by gcongr
    _ = Z * (s ^ 2 * (7.44 / 24)) := by field_simp; ring
    _ ≤ Z * (s ^ 2 / 2.72) := by
        rw [div_eq_mul_one_div (s ^ 2) 2.72]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg s)) hZ0.le
    _ ≤ _ := by gcongr

/-- A positive weighted sum of squares controls the norm on the span. -/
lemma exists_frame_bound [FiniteDimensional ℝ H] (x : Fin n → H) (k : Fin n → ℝ)
    (hk : ∀ i, 0 ≤ k i) : ∃ c > 0, ∀ u ∈ Submodule.span ℝ (x '' {i | 0 < k i}),
      c * ‖u‖ ^ 2 ≤ ∑ i, k i * ⟪x i, u⟫_ℝ ^ 2 := by
  set V := Submodule.span ℝ (x '' {i | 0 < k i}) with hV
  set f : H → ℝ := fun u ↦ ∑ i, k i * ⟪x i, u⟫_ℝ ^ 2 with hf
  have hfc : Continuous f := by fun_prop
  have hpos (u : H) (hu : u ∈ V) (hu0 : u ≠ 0) : 0 < f u := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i) (sq_nonneg _)) ?_
    intro h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hk i) (sq_nonneg _))).1 h0.symm
    have h2 : ∀ z ∈ V, ⟪z, u⟫_ℝ = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, hi, rfl⟩ := hz
        exact pow_eq_zero_iff two_ne_zero |>.1
          ((mul_eq_zero.1 (h1 i (Finset.mem_univ i))).resolve_left (ne_of_gt hi))
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
    exact hu0 (inner_self_eq_zero.1 (h2 u hu))
  have hK : IsCompact (Metric.sphere (0 : H) 1 ∩ V) :=
    (isCompact_sphere _ _).inter_right V.isClosed_of_finiteDimensional
  rcases (Metric.sphere (0 : H) 1 ∩ V).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun u hu ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · exfalso
      have : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : H) 1 ∩ V :=
        ⟨by simp [norm_smul, hu0], V.smul_mem _ hu⟩
      rw [hemp] at this
      exact this
  · obtain ⟨u₀, ⟨hu₀, hu₀V⟩, hmin⟩ := hK.exists_isMinOn hne hfc.continuousOn
    have hu₀0 : u₀ ≠ 0 := by rintro rfl; simp at hu₀
    refine ⟨f u₀, hpos u₀ hu₀V hu₀0, fun u hu ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have h1 := isMinOn_iff.1 hmin (‖u‖⁻¹ • u) ⟨by simp [norm_smul, hu0], V.smul_mem _ hu⟩
      have h2 : f (‖u‖⁻¹ • u) * ‖u‖ ^ 2 = f u := by
        simp only [hf, real_inner_smul_right, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
        field_simp
      calc f u₀ * ‖u‖ ^ 2 ≤ f (‖u‖⁻¹ • u) * ‖u‖ ^ 2 := by gcongr
        _ = f u := h2

/-- The gradient of `L` is strongly monotone around `w_λ`, along the data span, with modulus of
order `λ ln(1/λ)`. -/
lemma BoundedSeparable.exists_expansion [FiniteDimensional ℝ H]
    (h : BoundedSeparable x y γ wStar) (hn : 0 < n) (hs : SupportVectorsSpan x y) :
    ∃ c > 0, ∀ (lam : ℝ) (wMin : H), 0 < lam → 1 ≤ log (1 / lam) →
      lam * log (1 / lam) ^ 2 ≤ γ ^ 2 / (4 * n) → IsMinOn (regRisk x y lam) Set.univ wMin →
      ∀ e ∈ Submodule.span ℝ (Set.range x), ‖e‖ ≤ 1 →
        c * (lam * log (1 / lam)) * ‖e‖ ^ 2 ≤ ⟪gradEmp x y (wMin + e) - gradEmp x y wMin, e⟫_ℝ := by
  obtain ⟨q, w, hq, hw, hinner, hnorm, hspan⟩ := h.kkt hs
  set k : Fin n → ℝ := fun i ↦
    if 0 < q i then exp (-((2 + ‖w‖ ^ 2 * log (4 * n / γ ^ 2)) / q i)) else 0 with hk
  have hk0 (i : Fin n) : 0 ≤ k i := by
    simp only [hk]; split_ifs
    · exact (exp_pos _).le
    · exact le_rfl
  have hset : {i | 0 < k i} = {i | 0 < q i} := by
    ext i
    simp only [hk, Set.mem_ofPred_eq]
    split_ifs with hi
    · simp [hi, exp_pos]
    · simp [hi]
  obtain ⟨c, hc, hframe⟩ := exists_frame_bound x k hk0
  rw [hset, hspan] at hframe
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨c / (24 * n), by positivity, ?_⟩
  intro lam wMin hl hL hsmall hmin e he he1
  have hmarg := h.support_margin_le hn hl hL hsmall hmin hq hw hinner hnorm
  have ha0 : 0 < lam * log (1 / lam) := by positivity
  have hy2 (i : Fin n) : (y i * ⟪x i, e⟫_ℝ) ^ 2 = ⟪x i, e⟫_ℝ ^ 2 := by
    rcases h.label i with h | h <;> simp [h]
  calc c / (24 * n) * (lam * log (1 / lam)) * ‖e‖ ^ 2
      = (1 / n) * (lam * log (1 / lam) / 24 * (c * ‖e‖ ^ 2)) := by field_simp
    _ ≤ (1 / n) * (lam * log (1 / lam) / 24 * ∑ i, k i * ⟪x i, e⟫_ℝ ^ 2) := by
        gcongr; exact hframe e he
    _ = (1 / n) * ∑ i, lam * log (1 / lam) / 24 * (k i * ⟪x i, e⟫_ℝ ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / n) * ∑ i, (1 / (1 + exp (y i * ⟪x i, wMin⟫_ℝ)) -
          1 / (1 + exp (y i * ⟪x i, wMin⟫_ℝ + y i * ⟪x i, e⟫_ℝ))) * (y i * ⟪x i, e⟫_ℝ) := by
        refine avg_le_avg fun i ↦ ?_
        refine le_trans ?_ (sig_diff_mul_ge (hmarg i).1 ((h.abs_margin_le i e).trans he1))
        rw [hy2]
        have h1 : lam * log (1 / lam) * k i ≤ exp (-(y i * ⟪x i, wMin⟫_ℝ)) := by
          simp only [hk]; split_ifs with hi
          · exact (hmarg i).2 hi
          · rw [mul_zero]; exact (exp_pos _).le
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ⟪x i, e⟫_ℝ ^ 2 / 24 by positivity)
        linarith
    _ = _ := by
        rw [inner_sub_left, inner_gradEmp, inner_gradEmp, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_add_right, mul_add]
        ring

/-! ### The theorem -/

lemma gradEmp_mem_span (w : H) : gradEmp x y w ∈ Submodule.span ℝ (Set.range x) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))

section Project

variable [FiniteDimensional ℝ H]

/-- The data seen as vectors of their span. -/
def spanData (x : Fin n → H) (i : Fin n) : Submodule.span ℝ (Set.range x) :=
  ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩

omit [FiniteDimensional ℝ H] in
lemma coe_gdMap_spanData (v : Submodule.span ℝ (Set.range x)) :
    ((gdMap (spanData x) y lam η v : Submodule.span ℝ (Set.range x)) : H) =
      gdMap x y lam η (v : H) := by
  simp [gdMap, gradEmp, spanData, Submodule.coe_inner]

/-- The projection of GD onto the data span is GD in the span. -/
lemma proj_gdMap (w : H) :
    (Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto (gdMap x y lam η w) =
      gdMap (spanData x) y lam η
        ((Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto w) := by
  have h1 (i : Fin n) : ⟪spanData x i, (Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto w⟫_ℝ = ⟪x i, w⟫_ℝ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (spanData x i) w
  have h2 : (Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto (gradEmp x y w) =
      gradEmp (spanData x) y ((Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto w) := by
    have h3 (i : Fin n) : (Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto (x i) = spanData x i :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (spanData x i)
    simp only [gradEmp, map_smul, map_sum, h1, h3]
  simp only [gdMap, map_sub, map_smul, map_add]
  rw [h2]

variable [MeasurableSpace H] [BorelSpace H]

/-- Almost no initialization ever has its projection land on the minimizer. -/
lemma BoundedSeparable.ae_ne (h : BoundedSeparable x y γ wStar) (hn : 0 < n) (hη : 0 < η)
    (m : Submodule.span ℝ (Set.range x)) : ∀ᵐ w : H, ∀ t : ℕ,
      (Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto ((gdMap x y lam η)^[t] w) ≠ m := by
  have hsep (i : Fin n) : 0 < y i * ⟪spanData x i, (Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto wStar⟫_ℝ := by
    have : ⟪spanData x i, (Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto wStar⟫_ℝ = ⟪x i, wStar⟫_ℝ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (spanData x i) wStar
    rw [this]
    exact h.margin_pos.trans_le (h.margin i)
  have hspan : Submodule.span ℝ (Set.range (spanData x)) = ⊤ := by
    have : Set.range (spanData x) = ((↑) : Submodule.span ℝ (Set.range x) → H) ⁻¹' Set.range x := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
    rw [this]
    exact Submodule.span_span_coe_preimage
  have hq := quasiMeasurePreserving_gdMap (lam := lam) hsep hn hη hspan
  have : Nontrivial (Submodule.span ℝ (Set.range x)) := by
    refine ⟨spanData x ⟨0, hn⟩, 0, fun h0 ↦ ?_⟩
    simpa [h0] using hsep ⟨0, hn⟩
  have hcont : Continuous (gdMap (spanData x) y lam η) :=
    continuous_iff_continuousAt.2 fun w ↦ (hasFDerivAt_gdMap w).continuousAt
  have hsing : ∀ᵐ v : Submodule.span ℝ (Set.range x), v ≠ m := by simp [ae_iff, measure_singleton]
  have hall : ∀ᵐ v : Submodule.span ℝ (Set.range x), v ∈ {v | ∀ t : ℕ, (gdMap (spanData x) y lam η)^[t] v ≠ m} :=
    ae_all_iff.2 fun t ↦ (hq.iterate t).ae hsing
  have hmeas : MeasurableSet {v | ∀ t : ℕ, (gdMap (spanData x) y lam η)^[t] v ≠ m} := by
    have : {v | ∀ t : ℕ, (gdMap (spanData x) y lam η)^[t] v ≠ m} =
        ⋂ t : ℕ, (gdMap (spanData x) y lam η)^[t] ⁻¹' {m}ᶜ := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun t ↦
      (hcont.iterate t).measurable (measurableSet_singleton m).compl
  have hsurj : Function.Surjective ((Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto : H →ₗ[ℝ] Submodule.span ℝ (Set.range x)) := fun v ↦
    ⟨v, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
  have hback := (ae_comp_linearMap_mem_iff ((Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto : H →ₗ[ℝ] Submodule.span ℝ (Set.range x))
    (volume : Measure H) (volume : Measure (Submodule.span ℝ (Set.range x))) hsurj hmeas).2 hall
  filter_upwards [hback] with w hw t
  have hiter : (Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto ((gdMap x y lam η)^[t] w) =
      (gdMap (spanData x) y lam η)^[t] ((Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto w) :=
    (Function.Semiconj.iterate_right (f := (Submodule.span ℝ (Set.range x)).orthogonalProjectionOnto)
      (ga := gdMap x y lam η) (gb := gdMap (spanData x) y lam η) (fun w ↦ proj_gdMap w) t) w
  rw [hiter]
  exact hw t

end Project

lemma gd_eq_iterate [CompleteSpace H] (w₀ : H) (t : ℕ) :
    gd x y lam η w₀ t = (gdMap x y lam η)^[t] w₀ := by
  induction t with
  | zero => rw [gd_zero]; rfl
  | succ t ih => rw [gd_step, ih, Function.iterate_succ_apply']; rfl

theorem theorem7 : Theorem7.{u} := by
  intro H _ _ _ _ _ _ n x y γ wStar hn h hs
  obtain ⟨c, hc, hexpand⟩ := h.exists_expansion hn hs
  have hγ := h.margin_pos
  have hγ1 := h.margin_le_one
  have hγ2 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set κ := γ ^ 2 / (4 * n) with hκ
  have hκ0 : 0 < κ := by positivity
  have h256 : 0 < 256 / κ ^ 2 := by positivity
  have h100 : 100 ≤ 100 / γ ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3c : 0 < 3 / c := by positivity
  refine ⟨256 / κ ^ 2 + 3, by linarith, 100 / γ ^ 2 + 3 / c, by linarith, ?_⟩
  intro lam wMin hl hlam hmin
  have hC : 256 / κ ^ 2 + 3 ≤ 1 / lam := by rwa [le_one_div (by positivity) hl]
  have h3 : 3 ≤ 1 / lam := by linarith
  have hΛ : 1 ≤ log (1 / lam) := by
    rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_d9]
  have hsq := lam_log_sq_le hl hκ0 h3 (by linarith)
  have hgrad0 := h.grad_min hn hl hmin
  have hnmin := h.norm_min_le hn hl hΛ hmin
  have hexp := hexpand lam wMin hl hΛ hsq hmin
  unfold etaCrit
  set Λ := log (1 / lam)
  set a := lam * Λ with ha
  have ha0 : 0 < a := by positivity
  have hla : lam ≤ a := le_mul_of_one_le_right hl.le hΛ
  constructor
  · -- small stepsizes
    refine ⟨1, one_pos, fun η w₀ hη hηle hw₀ ↦ ?_⟩
    have hηa : η * a * (100 / γ ^ 2) ≤ 1 := by
      rw [div_div, le_div_iff₀ (by positivity)] at hηle
      have : 0 ≤ η * a * (3 / c) := by positivity
      linarith
    have hηa' : η * a ≤ γ ^ 2 / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_right hηa (sq_nonneg γ)
      have e : η * a * (100 / γ ^ 2) * γ ^ 2 = η * a * 100 := by field_simp
      linarith
    have hηl : η * lam ≤ η * a := by gcongr
    have hle : η * lam ≤ 1 / 2 := by linarith
    -- the conditions of the contraction lemma hold on the ball
    have hball (w : H) (hw : ‖w - wMin‖ ≤ 1) :
        η * lam * ‖w‖ ≤ 1 ∧ gradPot x y w ≤ 1 / (2 * exp 2 * η) := by
      constructor
      · have h1 : ‖w‖ ≤ 1 + 2 * (Λ / γ) := by
          have := norm_le_norm_sub_add w wMin; linarith
        have h2 : 1 ≤ Λ / γ := by rw [le_div_iff₀ hγ]; linarith
        calc η * lam * ‖w‖ ≤ η * lam * (3 * (Λ / γ)) := by gcongr; linarith
          _ = 3 * (η * a) / γ := by rw [ha]; ring
          _ ≤ 3 * (γ ^ 2 / 100) / γ := by gcongr
          _ = 3 * γ / 100 := by field_simp
          _ ≤ 1 := by linarith
      · have h1 : gradPot x y wMin ≤ 2 * a / γ ^ 2 := by
          have h2 := h.gradPot_le_norm wMin
          rw [eq_neg_of_add_eq_zero_left hgrad0, norm_neg, norm_smul,
            Real.norm_of_nonneg hl.le] at h2
          rw [le_div_iff₀ (by positivity)]
          have h3 : lam * ‖wMin‖ ≤ lam * (2 * (Λ / γ)) := by gcongr
          have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) hγ.le
          have h5 : lam * (2 * (Λ / γ)) * γ = 2 * a := by rw [ha]; field_simp
          linarith
        have h2 : gradPot x y w ≤ exp 1 * gradPot x y wMin := by
          rw [gradPot, gradPot, mul_left_comm (exp 1), Finset.mul_sum _ _ (exp 1)]
          refine avg_le_avg fun i ↦ le_trans ?_ (sig_shift _ 1 one_pos.le)
          have h3 := (abs_le.1 (h.abs_margin_le i (w - wMin))).1
          rw [inner_sub_right, mul_sub] at h3
          gcongr
          linarith
        rw [le_div_iff₀ (by positivity)]
        have he1 := exp_one_lt_d9
        have he2 := exp_two_lt
        calc gradPot x y w * (2 * exp 2 * η)
            ≤ (2.72 * (2 * a / γ ^ 2)) * (2 * 7.39 * η) := by
              gcongr
              exact h2.trans (mul_le_mul (by linarith) h1 (gradPot_nonneg _) (by norm_num))
          _ = 0.804032 * (η * a * (100 / γ ^ 2)) := by ring
          _ ≤ 1 := by linarith
    have hin (t : ℕ) : ‖gd x y lam η w₀ t - wMin‖ ≤ 1 := by
      induction t with
      | zero => rw [gd_zero]; exact hw₀.le
      | succ t ih =>
        have h1 := (h.contraction hη hl hle (hball _ ih).1 (hball _ ih).2 hmin).2
        rw [gd_step]
        refine le_of_sq_le_sq (h1.trans ?_) zero_le_one
        have h2 : ‖gd x y lam η w₀ t - wMin‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ih
        have h3 : 0 ≤ η * lam := by positivity
        nlinarith [sq_nonneg ‖gd x y lam η w₀ t - wMin‖]
    have hgap (t : ℕ) : regRisk x y lam (gd x y lam η w₀ t) - regRisk x y lam wMin ≤
        (1 - η * lam) ^ t * (regRisk x y lam w₀ - regRisk x y lam wMin) := by
      induction t with
      | zero => simp [gd_zero]
      | succ t ih =>
        have h1 := (h.contraction hη hl hle (hball _ (hin t)).1 (hball _ (hin t)).2 hmin).1
        rw [gd_step, pow_succ', mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left ih (by linarith))
    have hlim : Tendsto (fun t : ℕ ↦
        (1 - η * lam) ^ t * (regRisk x y lam w₀ - regRisk x y lam wMin)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - η * lam) (by linarith)
        (by linarith [mul_pos hη hl])).mul_const (regRisk x y lam w₀ - regRisk x y lam wMin)
      rwa [zero_mul] at this
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero
      (fun t ↦ sub_nonneg.2 (isMinOn_iff.1 hmin _ (Set.mem_univ _))) hgap hlim)
  · -- large stepsizes
    refine ⟨lam / 2, by positivity, fun η hηge ↦ ?_⟩
    have hηa : 3 ≤ η * a * c := by
      rw [mul_one_div, div_le_iff₀ ha0] at hηge
      have h1 : 3 / c ≤ η * a := by linarith
      rwa [div_le_iff₀ hc] at h1
    have hη : 0 < η := by
      by_contra! h0
      have : η * a * c ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 ha0.le) hc.le
      linarith
    set V := Submodule.span ℝ (Set.range x) with hV
    have hminV : wMin ∈ V := by
      have h1 : wMin = lam⁻¹ • -gradEmp x y wMin := by
        rw [eq_neg_of_add_eq_zero_left hgrad0, neg_neg, smul_smul, inv_mul_cancel₀ hl.ne',
          one_smul]
      rw [h1]
      exact V.smul_mem _ (V.neg_mem (gradEmp_mem_span _))
    filter_upwards [h.ae_ne (lam := lam) hn hη ⟨wMin, hminV⟩] with w₀ hne
    -- the distance to `w_λ` inside the span
    set e : ℕ → H := fun t ↦ (V.orthogonalProjectionOnto (gd x y lam η w₀ t) : H) - wMin with he
    have heV (t : ℕ) : e t ∈ V := V.sub_mem (Subtype.coe_prop _) hminV
    have he0 (t : ℕ) : 0 < ‖e t‖ := by
      rw [norm_pos_iff, he, sub_ne_zero]
      intro h0
      refine hne t (Subtype.ext ?_)
      rw [← gd_eq_iterate]
      exact h0
    have hstep (t : ℕ) (ht : ‖e t‖ ≤ 1) : 2 * ‖e t‖ ≤ ‖e (t + 1)‖ := by
      have h1 : e (t + 1) = e t - η • ((gradEmp x y (wMin + e t) - gradEmp x y wMin) +
          lam • e t) := by
        have h2 : (V.orthogonalProjectionOnto (gd x y lam η w₀ (t + 1)) : H) =
            gdMap x y lam η (V.orthogonalProjectionOnto (gd x y lam η w₀ t) : H) := by
          rw [gd_eq_iterate, Function.iterate_succ_apply', ← gd_eq_iterate, proj_gdMap,
            coe_gdMap_spanData]
        have h3 : (V.orthogonalProjectionOnto (gd x y lam η w₀ t) : H) = wMin + e t := by
          simp [he]
        have h4 : e (t + 1) = gdMap x y lam η (wMin + e t) - wMin := by
          rw [← h3, ← h2]
        rw [h4, gdMap, eq_neg_of_add_eq_zero_left hgrad0]
        module
      set D := (gradEmp x y (wMin + e t) - gradEmp x y wMin) + lam • e t with hD
      have h2 : c * a * ‖e t‖ ^ 2 ≤ ⟪D, e t⟫_ℝ := by
        rw [hD, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have := hexp (e t) (heV t) ht
        have : 0 ≤ lam * ‖e t‖ ^ 2 := by positivity
        linarith
      have h3 : c * a * ‖e t‖ ≤ ‖D‖ := by
        refine le_of_mul_le_mul_right ?_ (he0 t)
        have := h2.trans (real_inner_le_norm D (e t))
        linarith
      have h4 : ‖η • D‖ - ‖e t‖ ≤ ‖e (t + 1)‖ := by
        rw [h1, norm_sub_rev (e t)]; exact norm_sub_norm_le _ _
      rw [norm_smul, Real.norm_of_nonneg hη.le] at h4
      have h5 := mul_le_mul_of_nonneg_left h3 hη.le
      have h6 := mul_le_mul_of_nonneg_right hηa (he0 t).le
      linarith
    have hfreq : ∃ᶠ t in atTop, 1 < ‖e t‖ := by
      rw [frequently_atTop]
      intro T
      by_contra! hcon
      have hgrow (k : ℕ) : 2 ^ k * ‖e T‖ ≤ ‖e (T + k)‖ := by
        induction k with
        | zero => simp
        | succ k ih =>
          have := hstep (T + k) (hcon _ (by omega))
          rw [pow_succ', mul_assoc, ← add_assoc]
          linarith
      have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖e T‖) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (he0 T)
      obtain ⟨k, hk⟩ := (hlim.eventually_gt_atTop 1).exists
      exact absurd ((hk.trans_le (hgrow k))) (not_lt.2 (hcon _ (by omega)))
    refine hfreq.mono fun t ht ↦ ?_
    have h1 := regRisk_strong (x := x) (y := y) lam wMin (gd x y lam η w₀ t)
    rw [hgrad0, inner_zero_left, add_zero] at h1
    have h2 : ‖e t‖ ≤ ‖gd x y lam η w₀ t - wMin‖ := by
      have h3 : e t = (V.orthogonalProjectionOnto (gd x y lam η w₀ t - wMin) : H) := by
        rw [map_sub, Submodule.coe_sub,
          show V.orthogonalProjectionOnto wMin = ⟨wMin, hminV⟩ from
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨wMin, hminV⟩]
      rw [h3]
      exact V.norm_orthogonalProjectionOnto_apply_le _
    have h3 : 1 < ‖gd x y lam η w₀ t - wMin‖ ^ 2 := one_lt_pow₀ (ht.trans_le h2) two_ne_zero
    have h4 : lam / 2 * 1 < lam / 2 * ‖gd x y lam η w₀ t - wMin‖ ^ 2 := by gcongr
    linarith

end LargeStepsizes
