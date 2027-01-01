import LargeStepsizes.Basic
import LargeStepsizes.Statements
import TauCeti.Analysis.Convex.Function.Minimizer

/-!
# Bounds valid at every step, and one step of the stable phase (Lemmas 1, 3, 6–12)

Two proofs are simpler than in the paper. The norm bound (Lemma 8) uses an invariant that avoids
both the parameter angle lemma and geometric sums. The small-gradient lemma (Lemma 11) assumes
`ηλ‖w‖ ≤ 1` instead of `λ ≤ 1 / (3η ln(e + η))`, which avoids the power-mean inequality.
-/

open Real
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
  {x : Fin n → H} {y : Fin n → ℝ} {γ lam η : ℝ} {wStar : H}

/-! ### The minimizer -/

lemma strongConvexOn_regRisk (lam : ℝ) : StrongConvexOn Set.univ lam (regRisk x y lam) := by
  rw [strongConvexOn_iff_convex]
  have e : (fun w ↦ regRisk x y lam w - lam / 2 * ‖w‖ ^ 2) = empRisk x y := by
    ext w; simp [regRisk]
  rw [e]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hu := mul_le_mul_of_nonneg_left (empRisk_convex (x := x) (y := y) (a • u + b • v) u) ha
  have hv := mul_le_mul_of_nonneg_left (empRisk_convex (x := x) (y := y) (a • u + b • v) v) hb
  have h0 : a * ⟪gradEmp x y (a • u + b • v), u - (a • u + b • v)⟫_ℝ +
      b * ⟪gradEmp x y (a • u + b • v), v - (a • u + b • v)⟫_ℝ = 0 := by
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    linear_combination (-(a * ⟪gradEmp x y (a • u + b • v), u⟫_ℝ) -
      b * ⟪gradEmp x y (a • u + b • v), v⟫_ℝ) * hab
  simp only [smul_eq_mul]
  have h1 : a * empRisk x y (a • u + b • v) + b * empRisk x y (a • u + b • v) =
    empRisk x y (a • u + b • v) := by rw [← add_mul, hab, one_mul]
  linarith

theorem existsUniqueMinimizer : ExistsUniqueMinimizer.{u} := by
  intro H _ _ _ n x y lam hl
  have hc : Continuous (regRisk x y lam) :=
    continuous_iff_continuousAt.2 fun w ↦ (hasGradientAt_regRisk x y lam w).continuousAt
  simpa using (strongConvexOn_regRisk (x := x) (y := y) lam).existsUnique_isMinOn hl
    isComplete_univ Set.univ_nonempty hc.continuousOn.lowerSemicontinuousOn

/-! ### Split optimization -/

/-- The common expansion behind Lemmas 6 and 7. -/
lemma norm_step_sub_sq (g w : H) (hw : ‖wStar‖ = 1) (c : ℝ) :
    ‖w - η • (g + lam • w) - c • wStar‖ ^ 2 =
      (1 - η * lam) ^ 2 * ‖w‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 + c ^ 2 - 2 * η * (1 - η * lam) * ⟪g, w⟫_ℝ -
        2 * c * (1 - η * lam) * ⟪w, wStar⟫_ℝ + 2 * c * η * ⟪g, wStar⟫_ℝ := by
  have e : w - η • (g + lam • w) - c • wStar = (1 - η * lam) • w - η • g - c • wStar := by
    module
  rw [e, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, hw, real_inner_comm g w]
  ring

lemma norm_sub_smul_sq (w : H) (hw : ‖wStar‖ = 1) (c : ℝ) :
    ‖w - c • wStar‖ ^ 2 = ‖w‖ ^ 2 - 2 * c * ⟪w, wStar⟫_ℝ + c ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hw]
  ring

section Bounds

variable [CompleteSpace H]

/-- **Lemma 7** (Split optimization, version 2), as an invariant. -/
lemma BoundedSeparable.norm_gd_sub_sq_le (h : BoundedSeparable x y γ wStar) (hn : 0 < n)
    (hl : 0 < lam) (hη : 0 < η) (hle : η * lam ≤ 1) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (t : ℕ) :
    ‖gd x y lam η 0 t - (c₁ + η / γ) • wStar‖ ^ 2 ≤
      2 * min (η * t) (1 / lam) * exp (-(γ * c₁)) + 2 * (c₁ + η / γ) ^ 2 := by
  have hγ := h.margin_pos
  have hc₂ : 0 < η / γ := by positivity
  have hγc : γ * (η / γ) = η := by field_simp
  induction t with
  | zero =>
    rw [gd_zero, norm_sub_smul_sq _ h.norm_wStar]
    have : (0 : ℝ) ≤ min (η * (0 : ℕ)) (1 / lam) := by simp [hl.le]
    simp only [norm_zero, inner_zero_left]
    nlinarith [mul_nonneg this (exp_pos (-(γ * c₁))).le, sq_nonneg (c₁ + η / γ)]
  | succ t ih =>
    set w := gd x y lam η 0 t
    set c₂ := η / γ
    set c := c₁ + c₂
    set E := exp (-(γ * c₁))
    have step : ‖gd x y lam η 0 (t + 1) - c • wStar‖ ^ 2 ≤
        (1 - η * lam) * ‖w - c • wStar‖ ^ 2 + 2 * η * E + 2 * (η * lam) * c ^ 2 := by
      rw [gd_step, norm_step_sub_sq _ _ h.norm_wStar, norm_sub_smul_sq _ h.norm_wStar]
      have hconv := empRisk_convex (x := x) (y := y) w (c₁ • wStar)
      rw [inner_sub_right, real_inner_smul_right] at hconv
      have hL := empRisk_nonneg (x := x) (y := y) w
      have hE := h.empRisk_smul_le hn hc₁
      have hP := h.gradPot_le_inner w
      have hG := gradPot_nonneg (x := x) (y := y) w
      have hR : ‖gradEmp x y w‖ ^ 2 ≤ gradPot x y w := by
        nlinarith [h.norm_gradEmp_le w, gradPot_le_one (x := x) (y := y) hn w,
          norm_nonneg (gradEmp x y w)]
      have hP' : 0 ≤ -⟪gradEmp x y w, wStar⟫_ℝ := (mul_nonneg hγ.le hG).trans hP
      have ha : 0 ≤ 1 - η * lam := sub_nonneg.2 hle
      have ha' : 0 < η * lam := by positivity
      have f₁ : 0 ≤ 2 * η * (1 - η * lam) * (E - c₁ * ⟪gradEmp x y w, wStar⟫_ℝ +
          ⟪gradEmp x y w, w⟫_ℝ) := mul_nonneg (by positivity) (by linarith)
      have f₂ : 0 ≤ 2 * (η * lam) * (η * E) := by positivity
      have f₃ : 0 ≤ (η * lam) * (1 - η * lam) * ‖w‖ ^ 2 := by positivity
      have f₄ : 0 ≤ 2 * η * (η * lam) * c₁ * (-⟪gradEmp x y w, wStar⟫_ℝ) := by positivity
      have f₅ := mul_le_mul_of_nonneg_left hP (show 0 ≤ 2 * η * c₂ by positivity)
      have f₆ := mul_le_mul_of_nonneg_left hR (sq_nonneg η)
      have f₇ : 2 * η * c₂ * (γ * gradPot x y w) = 2 * η ^ 2 * gradPot x y w := by
        linear_combination (2 * η * gradPot x y w) * hγc
      have f₈ : 0 ≤ η ^ 2 * gradPot x y w := by positivity
      have f₉ : 0 ≤ (η * lam) * c ^ 2 := by positivity
      simp only [c] at *
      nlinarith
    have hm : (1 - η * lam) * min (η * t) (1 / lam) + η ≤ min (η * (t + 1 : ℕ)) (1 / lam) := by
      have ha : 0 ≤ 1 - η * lam := sub_nonneg.2 hle
      have hm0 : 0 ≤ min (η * t) (1 / lam) := by positivity
      refine le_min ?_ ?_
      · push_cast
        nlinarith [min_le_left (η * t) (1 / lam), mul_nonneg (mul_pos hη hl).le hm0]
      · have := mul_le_mul_of_nonneg_left (min_le_right (η * t) (1 / lam)) ha
        have e : (1 - η * lam) * (1 / lam) = 1 / lam - η := by field_simp
        linarith
    have hE : 0 < E := exp_pos _
    have := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hle)
    nlinarith [mul_le_mul_of_nonneg_right hm hE.le]

/-- **Lemma 6** (Split optimization, version 1), telescoped. -/
lemma BoundedSeparable.split_sum (h : BoundedSeparable x y γ wStar) (hn : 0 < n)
    (hl : 0 < lam) (hη : 0 < η) (hle : η * lam ≤ 1) {c₁ c₃ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₃ : 0 ≤ c₃) (t : ℕ) :
    ‖gd x y lam η 0 t - (c₁ + η / γ + c₃) • wStar‖ ^ 2 +
        ∑ k ∈ Finset.range t, (2 * η * empRisk x y (gd x y lam η 0 k) +
          2 * η * γ * c₃ * gradPot x y (gd x y lam η 0 k)) ≤
      (c₁ + η / γ + c₃) ^ 2 + ∑ k ∈ Finset.range t, (2 * η * exp (-(γ * c₁)) +
        2 * η * lam * (c₁ + η / γ + c₃) * ‖gd x y lam η 0 k‖) := by
  have hγ := h.margin_pos
  have hc₂ : 0 < η / γ := by positivity
  have hγc : γ * (η / γ) = η := by field_simp
  induction t with
  | zero => simp [gd_zero, norm_smul, h.norm_wStar]
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set w := gd x y lam η 0 t
    set c₂ := η / γ
    set c := c₁ + c₂ + c₃
    set E := exp (-(γ * c₁))
    have step : ‖gd x y lam η 0 (t + 1) - c • wStar‖ ^ 2 + (2 * η * empRisk x y w +
        2 * η * γ * c₃ * gradPot x y w) ≤ ‖w - c • wStar‖ ^ 2 +
          (2 * η * E + 2 * η * lam * c * ‖w‖) := by
      rw [gd_step, norm_step_sub_sq _ _ h.norm_wStar, norm_sub_smul_sq _ h.norm_wStar]
      have hconv := empRisk_convex (x := x) (y := y) w (c₁ • wStar)
      rw [inner_sub_right, real_inner_smul_right] at hconv
      have hE := h.empRisk_smul_le hn hc₁
      have hP := h.gradPot_le_inner w
      have hG := gradPot_nonneg (x := x) (y := y) w
      have hR : ‖gradEmp x y w‖ ^ 2 ≤ gradPot x y w := by
        nlinarith [h.norm_gradEmp_le w, gradPot_le_one (x := x) (y := y) hn w,
          norm_nonneg (gradEmp x y w)]
      have ha : 0 ≤ 1 - η * lam := sub_nonneg.2 hle
      have ha' : 0 < η * lam := by positivity
      have hI : ⟪w, wStar⟫_ℝ ≤ ‖w‖ := by
        simpa [h.norm_wStar] using real_inner_le_norm w wStar
      have hS := sq_nonneg ‖(η * lam) • w - η • gradEmp x y w‖
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_comm] at hS
      have f₁ := mul_le_mul_of_nonneg_left (hconv.trans hE) (show 0 ≤ 2 * η by positivity)
      have f₂ := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * η * lam * c by positivity)
      have f₃ : 0 ≤ (η * lam) * (1 - η * lam) * ‖w‖ ^ 2 := by positivity
      have f₅ := mul_le_mul_of_nonneg_left hP (show 0 ≤ 2 * η * (c₂ + c₃) by positivity)
      have f₆ := mul_le_mul_of_nonneg_left hR (sq_nonneg η)
      have f₇ : 2 * η * (c₂ + c₃) * (γ * gradPot x y w) =
          2 * η ^ 2 * gradPot x y w + 2 * η * γ * c₃ * gradPot x y w := by
        linear_combination (2 * η * gradPot x y w) * hγc
      simp only [c] at *
      nlinarith
    linarith

/-- The logarithm in the bounds of Lemmas 8–10. -/
noncomputable def logTerm (γ lam η : ℝ) (t : ℕ) : ℝ :=
  log (exp 1 + γ ^ 2 * min (η * t) (1 / lam))

lemma one_le_logTerm (hl : 0 < lam) (hη : 0 < η) (t : ℕ) : 1 ≤ logTerm γ lam η t := by
  rw [logTerm, le_log_iff_exp_le (by positivity)]
  have : 0 ≤ γ ^ 2 * min (η * t) (1 / lam) := by positivity
  linarith

lemma logTerm_mono (hl : 0 < lam) (hη : 0 < η) {s t : ℕ} (hst : s ≤ t) :
    logTerm γ lam η s ≤ logTerm γ lam η t := by
  have : (s : ℝ) ≤ t := by exact_mod_cast hst
  exact log_le_log (by positivity) (by gcongr)

lemma exp_neg_logTerm (hγ : 0 < γ) (hl : 0 < lam) (hη : 0 < η) (t : ℕ) :
    min (η * t) (1 / lam) * exp (-(γ * (logTerm γ lam η t / γ))) ≤ 1 / γ ^ 2 := by
  have hm : 0 ≤ min (η * t) (1 / lam) := by positivity
  rw [mul_div_cancel₀ _ hγ.ne', logTerm, exp_neg, exp_log (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [exp_pos 1]

/-- **Lemma 8** (A parameter bound). -/
lemma BoundedSeparable.norm_gd_le (h : BoundedSeparable x y γ wStar) (hn : 0 < n)
    (hl : 0 < lam) (hη : 0 < η) (hle : η * lam ≤ 1) (t : ℕ) :
    ‖gd x y lam η 0 t‖ ≤ 4 * ((η + logTerm γ lam η t) / γ) := by
  have hγ := h.margin_pos
  have hA := one_le_logTerm (γ := γ) hl hη t
  set A := logTerm γ lam η t with hAdef
  have key := h.norm_gd_sub_sq_le hn hl hη hle (c₁ := A / γ) (by positivity) t
  have hE := exp_neg_logTerm hγ hl hη t
  rw [← hAdef] at hE
  set U := A / γ + η / γ with hU
  have hU' : (η + A) / γ = U := by rw [hU]; ring
  have hUγ : 1 / γ ≤ U := by
    rw [← hU']; gcongr; linarith
  have h1 : 1 / γ ^ 2 ≤ U ^ 2 := by
    rw [← one_div_pow]; gcongr
  have h2 : ‖gd x y lam η 0 t - U • wStar‖ ≤ 2 * U :=
    le_of_sq_le_sq (by nlinarith) (by positivity)
  have h3 := norm_le_norm_sub_add (gd x y lam η 0 t) (U • wStar)
  rw [norm_smul, h.norm_wStar, mul_one, Real.norm_of_nonneg (by positivity)] at h3
  rw [hU']
  linarith [show (0 : ℝ) ≤ U by positivity]

lemma min_facts (hl : 0 < lam) (hη : 0 < η) {t : ℕ} (ht : 1 ≤ t) :
    0 < min (η * t) (1 / lam) ∧ min (η * t) (1 / lam) ≤ η * t ∧
      lam * min (η * t) (1 / lam) ≤ 1 := by
  have : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨by positivity, min_le_left _ _, ?_⟩
  have := mul_le_mul_of_nonneg_left (min_le_right (η * t) (1 / lam)) hl.le
  rwa [mul_one_div_cancel hl.ne'] at this

/-- **Lemma 9** (A gradient potential bound). -/
lemma BoundedSeparable.avg_gradPot_le (h : BoundedSeparable x y γ wStar) (hn : 0 < n)
    (hl : 0 < lam) (hη : 0 < η) (hle : η * lam ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    (1 / t) * ∑ k ∈ Finset.range t, gradPot x y (gd x y lam η 0 k) ≤
      11 * ((η + logTerm γ lam η t) / (γ ^ 2 * min (η * t) (1 / lam))) := by
  have hγ := h.margin_pos
  have hA := one_le_logTerm (γ := γ) hl hη t
  have hE := exp_neg_logTerm hγ hl hη t
  obtain ⟨hm, hm₁, hm₂⟩ := min_facts hl hη ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hw (k : ℕ) (hk : k ∈ Finset.range t) :
      ‖gd x y lam η 0 k‖ ≤ 4 * ((η + logTerm γ lam η t) / γ) :=
    (h.norm_gd_le hn hl hη hle k).trans (by
      gcongr; exact logTerm_mono hl hη (Finset.mem_range.1 hk).le)
  set A := logTerm γ lam η t
  set m := min (η * t) (1 / lam)
  set U := (η + A) / γ with hU
  have hUpos : 0 < U := by positivity
  have hUγ : 1 / γ ≤ U := by rw [hU]; gcongr; linarith
  have h1 : 1 / γ ^ 2 ≤ U ^ 2 := by rw [← one_div_pow]; gcongr
  have key := h.split_sum hn hl hη hle (c₁ := A / γ) (c₃ := U) (by positivity) hUpos.le t
  have hc : A / γ + η / γ + U = 2 * U := by rw [hU]; ring
  rw [hc] at key
  set E := exp (-(γ * (A / γ)))
  set S := ∑ k ∈ Finset.range t, gradPot x y (gd x y lam η 0 k) with hS
  have lower : 2 * η * γ * U * S ≤ ∑ k ∈ Finset.range t,
      (2 * η * empRisk x y (gd x y lam η 0 k) +
        2 * η * γ * U * gradPot x y (gd x y lam η 0 k)) := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have := empRisk_nonneg (x := x) (y := y) (gd x y lam η 0 k)
    have : 0 ≤ 2 * η * empRisk x y (gd x y lam η 0 k) := by positivity
    linarith
  have upper : ∑ k ∈ Finset.range t,
      (2 * η * E + 2 * η * lam * (2 * U) * ‖gd x y lam η 0 k‖) ≤
        t * (2 * η * E + 2 * η * lam * (2 * U) * (4 * U)) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * η * E + 2 * η * lam * (2 * U) * (4 * U))
      fun k hk ↦ ?_).trans_eq (by simp; ring)
    have := hw k hk
    gcongr
  have total : 2 * η * γ * U * S ≤ (2 * U) ^ 2 +
      t * (2 * η * E + 2 * η * lam * (2 * U) * (4 * U)) := by
    linarith [sq_nonneg ‖gd x y lam η 0 t - (2 * U) • wStar‖]
  -- multiply by `m`
  have hηt : 0 < η * t := by positivity
  have t₁ : m * (2 * U) ^ 2 ≤ η * t * (4 * U ^ 2) := by nlinarith [sq_nonneg U]
  have t₂ : m * (t * (2 * η * E)) ≤ η * t * (2 * U ^ 2) := by
    have := mul_le_mul_of_nonneg_left (hE.trans h1) hηt.le
    nlinarith
  have t₃ : m * (t * (2 * η * lam * (2 * U) * (4 * U))) ≤ η * t * (16 * U ^ 2) := by
    have := mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ η * t * (16 * U ^ 2) by positivity)
    nlinarith
  have fin : m * (γ * S) ≤ t * (11 * U) := by
    have := mul_le_mul_of_nonneg_left total hm.le
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * η * U by positivity)
    nlinarith
  have e : 11 * ((η + A) / (γ ^ 2 * m)) = 11 * U / (γ * m) := by
    rw [hU]; field_simp
  rw [e, one_div, inv_mul_eq_div, div_le_div_iff₀ ht' (by positivity)]
  linarith

/-- **Lemma 1** (EoS bounds); its two parts are Lemmas 10 and 8. -/
theorem lemma1 : Lemma1.{u} := by
  intro H _ _ _ n x y γ wStar lam η hn h hl hη hle' t ht
  have hle : η * lam ≤ 1 := by linarith
  refine ⟨?_, h.norm_gd_le hn hl hη hle t⟩
  change _ ≤ 10 * ((η ^ 2 + logTerm γ lam η t ^ 2) / _)
  have hγ := h.margin_pos
  have hA := one_le_logTerm (γ := γ) hl hη t
  have hE := exp_neg_logTerm hγ hl hη t
  obtain ⟨hm, hm₁, hm₂⟩ := min_facts hl hη ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hw (k : ℕ) (hk : k ∈ Finset.range t) :
      ‖gd x y lam η 0 k‖ ≤ 4 * ((η + logTerm γ lam η t) / γ) :=
    (h.norm_gd_le hn hl hη hle k).trans (by
      gcongr; exact logTerm_mono hl hη (Finset.mem_range.1 hk).le)
  set A := logTerm γ lam η t
  set m := min (η * t) (1 / lam)
  set U := (η + A) / γ with hU
  have hUpos : 0 < U := by positivity
  have key := h.split_sum hn hl hη hle (c₁ := A / γ) (c₃ := 0) (by positivity) le_rfl t
  have hc : A / γ + η / γ + 0 = U := by rw [hU]; ring
  rw [hc] at key
  set E := exp (-(γ * (A / γ)))
  set S := ∑ k ∈ Finset.range t, empRisk x y (gd x y lam η 0 k) with hS
  have lower : ∑ k ∈ Finset.range t, (2 * η * empRisk x y (gd x y lam η 0 k) +
      2 * η * γ * 0 * gradPot x y (gd x y lam η 0 k)) = 2 * η * S := by
    simp [hS, Finset.mul_sum]
  have upper : ∑ k ∈ Finset.range t,
      (2 * η * E + 2 * η * lam * U * ‖gd x y lam η 0 k‖) ≤
        t * (2 * η * E + 2 * η * lam * U * (4 * U)) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * η * E + 2 * η * lam * U * (4 * U))
      fun k hk ↦ ?_).trans_eq (by simp; ring)
    have := hw k hk
    gcongr
  have total : 2 * η * S ≤ U ^ 2 + t * (2 * η * E + 2 * η * lam * U * (4 * U)) := by
    linarith [sq_nonneg ‖gd x y lam η 0 t - U • wStar‖]
  have hηt : 0 < η * t := by positivity
  have t₁ : m * U ^ 2 ≤ η * t * U ^ 2 := by gcongr
  have t₂ : m * (t * (2 * η * E)) ≤ η * t * (2 * (1 / γ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hE hηt.le
    nlinarith
  have t₃ : m * (t * (2 * η * lam * U * (4 * U))) ≤ η * t * (8 * U ^ 2) := by
    have := mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ η * t * (8 * U ^ 2) by positivity)
    nlinarith
  have hU2 : U ^ 2 ≤ 2 * (η ^ 2 + A ^ 2) / γ ^ 2 := by
    rw [hU, div_pow]; gcongr; nlinarith [sq_nonneg (η - A)]
  have hone : 1 / γ ^ 2 ≤ (η ^ 2 + A ^ 2) / γ ^ 2 := by gcongr; nlinarith [sq_nonneg η]
  have fin : m * S ≤ t * (10 * ((η ^ 2 + A ^ 2) / γ ^ 2)) := by
    have h₀ := mul_le_mul_of_nonneg_left total hm.le
    have h₁ : m * (2 * η * S) ≤ η * t * (2 * (1 / γ ^ 2) + 9 * U ^ 2) := by linarith
    have h₂ : 2 * (1 / γ ^ 2) + 9 * U ^ 2 ≤ 20 * ((η ^ 2 + A ^ 2) / γ ^ 2) := by
      have : 2 * (η ^ 2 + A ^ 2) / γ ^ 2 = 2 * ((η ^ 2 + A ^ 2) / γ ^ 2) := by ring
      linarith
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ hηt.le)
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * η by positivity)
    linarith
  have e : 10 * ((η ^ 2 + A ^ 2) / (γ ^ 2 * m)) = 10 * ((η ^ 2 + A ^ 2) / γ ^ 2) / m := by
    field_simp
  rw [e, one_div, inv_mul_eq_div, div_le_div_iff₀ ht' hm]
  linarith

/-! ### One step of the stable phase -/

lemma sig_shift (z a : ℝ) (ha : 0 ≤ a) :
    1 / (1 + exp (z - a)) ≤ exp a * (1 / (1 + exp z)) := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := one_le_exp ha
  have h2 : exp a * exp (z - a) = exp z := by rw [← exp_add]; ring_nf
  nlinarith

omit [CompleteSpace H] in
/-- **Lemma 11** (Small gradient potential): `G ≤ 1/(2η)` along the next step. -/
lemma BoundedSeparable.gradPot_segment (h : BoundedSeparable x y γ wStar) (hη : 0 < η)
    (hl : 0 < lam) {w : H} (hw : η * lam * ‖w‖ ≤ 1) (hG : gradPot x y w ≤ 1 / (2 * exp 2 * η))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    gradPot x y (w + s • (-(η • (gradEmp x y w + lam • w)))) ≤ 1 / (2 * η) := by
  have hg : η * ‖gradEmp x y w‖ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left ((h.norm_gradEmp_le w).trans hG) hη.le
    have h2 : η * (1 / (2 * exp 2 * η)) = 1 / (2 * exp 2) := by field_simp
    have h3 : 1 / (2 * exp 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hd : ‖s • (-(η • (gradEmp x y w + lam • w)))‖ ≤ 2 := by
    rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hη.le]
    have h1 : ‖gradEmp x y w + lam • w‖ ≤ ‖gradEmp x y w‖ + lam * ‖w‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hl.le])
    have h2 : η * ‖gradEmp x y w + lam • w‖ ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hη.le]
    nlinarith [hs.1, hs.2, mul_nonneg hη.le (norm_nonneg (gradEmp x y w + lam • w))]
  calc _ ≤ exp 2 * gradPot x y w := by
        have e : exp 2 * gradPot x y w =
            (1 / n : ℝ) * ∑ i, exp 2 * (1 / (1 + exp (y i * ⟪x i, w⟫_ℝ))) := by
          rw [gradPot, mul_left_comm, Finset.mul_sum]
        rw [e, gradPot]
        refine avg_le_avg fun i ↦ le_trans ?_ (sig_shift _ 2 (by norm_num))
        have := (abs_le.1 (h.abs_margin_le i (s • (-(η • (gradEmp x y w + lam • w)))))).1
        rw [inner_add_right, mul_add]
        gcongr
        linarith
    _ ≤ exp 2 * (1 / (2 * exp 2 * η)) := by gcongr
    _ = 1 / (2 * η) := by field_simp

omit [CompleteSpace H] in
/-- **Lemma 12** (One contraction step), first claim. -/
lemma BoundedSeparable.descent (h : BoundedSeparable x y γ wStar) (hη : 0 < η) (hl : 0 < lam)
    (hle : η * lam ≤ 1 / 2) {w : H} (hw : η * lam * ‖w‖ ≤ 1)
    (hG : gradPot x y w ≤ 1 / (2 * exp 2 * η)) :
    regRisk x y lam (w - η • (gradEmp x y w + lam • w)) ≤
      regRisk x y lam w - η / 2 * ‖gradEmp x y w + lam • w‖ ^ 2 := by
  have key := h.empRisk_add_le w (-(η • (gradEmp x y w + lam • w)))
    fun s hs ↦ h.gradPot_segment hη hl hw hG hs
  rw [← sub_eq_add_neg] at key
  set g := gradEmp x y w
  set D := g + lam • w with hD
  have e₁ : ‖w - η • D‖ ^ 2 = ‖w‖ ^ 2 - 2 * η * ⟪w, D⟫_ℝ + η ^ 2 * ‖D‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have e₂ : ⟪g, D⟫_ℝ + lam * ⟪w, D⟫_ℝ = ‖D‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← inner_add_left]
  rw [inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at key
  have e₃ : 1 / (2 * η) / 2 * (η ^ 2 * ‖D‖ ^ 2) = η / 4 * ‖D‖ ^ 2 := by field_simp; ring
  rw [e₃] at key
  rw [regRisk, regRisk, e₁]
  have := mul_le_mul_of_nonneg_right hle (show 0 ≤ η * ‖D‖ ^ 2 by positivity)
  have e₄ : η * (⟪g, D⟫_ℝ + lam * ⟪w, D⟫_ℝ) = η * ‖D‖ ^ 2 := by rw [e₂]
  nlinarith

omit [CompleteSpace H] in
/-- **Lemma 12**, contraction of the risk and of the distance to the minimizer. -/
lemma BoundedSeparable.contraction (h : BoundedSeparable x y γ wStar) (hη : 0 < η)
    (hl : 0 < lam) (hle : η * lam ≤ 1 / 2) {w wMin : H} (hw : η * lam * ‖w‖ ≤ 1)
    (hG : gradPot x y w ≤ 1 / (2 * exp 2 * η))
    (hmin : IsMinOn (regRisk x y lam) Set.univ wMin) :
    regRisk x y lam (w - η • (gradEmp x y w + lam • w)) - regRisk x y lam wMin ≤
        (1 - η * lam) * (regRisk x y lam w - regRisk x y lam wMin) ∧
      ‖w - η • (gradEmp x y w + lam • w) - wMin‖ ^ 2 ≤ (1 - η * lam) * ‖w - wMin‖ ^ 2 := by
  have hd := h.descent hη hl hle hw hG
  have hpl := regRisk_pl (x := x) (y := y) hl w wMin
  have hsc := regRisk_strong (x := x) (y := y) lam w wMin
  have hm := isMinOn_iff.1 hmin (w - η • (gradEmp x y w + lam • w)) (Set.mem_univ _)
  set D := gradEmp x y w + lam • w
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hpl (show 0 ≤ η / 2 by positivity)]
  · have e : w - η • D - wMin = (w - wMin) - η • D := by abel
    rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have e₂ : ⟪D, wMin - w⟫_ℝ = -⟪w - wMin, D⟫_ℝ := by
      rw [real_inner_comm, ← neg_sub, inner_neg_left]
    rw [e₂, norm_sub_rev wMin w] at hsc
    have h1 := mul_le_mul_of_nonneg_left hsc (show 0 ≤ 2 * η by positivity)
    have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * η by positivity)
    have h3 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * η by positivity)
    nlinarith

end Bounds

end LargeStepsizes
