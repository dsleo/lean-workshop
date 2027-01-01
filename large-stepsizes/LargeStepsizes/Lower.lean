import LargeStepsizes.Upper

/-!
# The lower bound: Theorem 3

The proof is shorter than the paper's. Write `g` for the gap and `a = λ ln²(1/λ)`. One step of GD
gives `g' ≥ g (1 - D (g + a))`, hence `1 + a/g' ≤ (1 + a/g)(1 + 2Da)`. So `ln (1 + a/g)` grows at
most linearly, with slope of order `a`. The paper's two-sided rate for the risk is not needed. The
only property specific to the dataset is that a monotone run has a bounded stepsize.
-/

open Real
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

lemma logisticLoss_antitone : Antitone logisticLoss := fun a b hab ↦
  log_le_log (by positivity) (by gcongr)

lemma neg_le_logisticLoss (z : ℝ) : -z ≤ logisticLoss z := by
  rw [logisticLoss, le_log_iff_exp_le (by positivity)]
  linarith

/-- Shifting the margin by `b` divides the loss by at most `exp b`. -/
lemma logisticLoss_add_ge (z : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    exp (-b) * logisticLoss z ≤ logisticLoss (z + b) := by
  have h1 : exp (-b) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.2 one_pos)
    (show 1 + exp (-z) ∈ Set.Ioi 0 from Set.mem_Ioi.2 (by positivity))
    (show 0 ≤ 1 - exp (-b) by linarith) (exp_pos (-b)).le (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add] at this
  refine this.trans_eq ?_
  rw [logisticLoss, neg_add, exp_add]
  ring_nf

section Core

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
  {x : Fin n → H} {y : Fin n → ℝ} {γ lam η : ℝ} {wStar wMin : H}

lemma BoundedSeparable.empRisk_add_ge (h : BoundedSeparable x y γ wStar) (w d : H) {b : ℝ}
    (hd : ‖d‖ ≤ b) : exp (-b) * empRisk x y w ≤ empRisk x y (w + d) := by
  rw [empRisk, mul_left_comm, Finset.mul_sum]
  refine avg_le_avg fun i ↦
    (logisticLoss_add_ge _ ((norm_nonneg d).trans hd)).trans (logisticLoss_antitone ?_)
  rw [inner_add_right, mul_add]
  linarith [(abs_le.1 (h.abs_margin_le i d)).2]

/-- The minimum of `L̃` is of order `λ ln²(1/λ)`. -/
lemma BoundedSeparable.min_le (h : BoundedSeparable x y γ wStar) (hn : 0 < n) (hl : 0 < lam)
    (hL : 1 ≤ log (1 / lam)) (hmin : IsMinOn (regRisk x y lam) Set.univ wMin) :
    regRisk x y lam wMin ≤ 2 * (lam * log (1 / lam) ^ 2) / γ ^ 2 := by
  have hγ := h.margin_pos
  have h1 := isMinOn_iff.1 hmin ((log (1 / lam) / γ) • wStar) (Set.mem_univ _)
  have h2 := h.empRisk_smul_le hn (c := log (1 / lam) / γ) (by positivity)
  rw [mul_div_cancel₀ _ hγ.ne', exp_neg, exp_log (by positivity), one_div, inv_inv] at h2
  refine h1.trans ?_
  rw [regRisk, norm_smul, h.norm_wStar, mul_one, Real.norm_of_nonneg (by positivity)]
  rw [← one_div] at h2
  set Λ := log (1 / lam)
  have h3 : lam ≤ lam * Λ ^ 2 / γ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : γ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hγ.le (h.margin_le_one.trans hL) 2
    gcongr
  have h4 : lam / 2 * (Λ / γ) ^ 2 = lam * Λ ^ 2 / γ ^ 2 / 2 := by ring
  have h5 : 2 * (lam * Λ ^ 2) / γ ^ 2 = 2 * (lam * Λ ^ 2 / γ ^ 2) := by ring
  have h6 : 0 ≤ lam * Λ ^ 2 / γ ^ 2 := by positivity
  rw [h4, h5]
  have h2' : empRisk x y ((Λ / γ) • wStar) ≤ lam := by simpa [Λ] using h2
  linarith

/-- A sharp gradient makes the gap large: `s/2 ‖∇L̃(w)‖² ≤ L̃(w) - min L̃` for small steps `s`. -/
lemma BoundedSeparable.grad_sq_le (h : BoundedSeparable x y γ wStar) (hl : 0 < lam)
    (hmin : IsMinOn (regRisk x y lam) Set.univ wMin) (w : H) {β : ℝ} (hβ : 0 < β)
    (h₁ : 2 * lam ≤ β) (h₂ : lam * ‖w‖ ≤ β) (h₃ : 2 * exp 2 * gradPot x y w ≤ β) :
    ‖gradEmp x y w + lam • w‖ ^ 2 ≤ 2 * β * (regRisk x y lam w - regRisk x y lam wMin) := by
  have hd := h.descent (η := 1 / β) (by positivity) hl
    (by rw [one_div_mul_eq_div, div_le_div_iff₀ hβ (by norm_num)]; linarith)
    (w := w) (by rw [mul_assoc, one_div_mul_eq_div, div_le_one hβ]; exact h₂)
    (by
      rw [mul_one_div, one_div_div, le_div_iff₀ (by positivity)]
      linarith)
  have hm := isMinOn_iff.1 hmin (w - (1 / β) • (gradEmp x y w + lam • w)) (Set.mem_univ _)
  have h4 : 1 / β / 2 * ‖gradEmp x y w + lam • w‖ ^ 2 ≤
      regRisk x y lam w - regRisk x y lam wMin := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * β by positivity)
  have h6 : 2 * β * (1 / β / 2 * ‖gradEmp x y w + lam • w‖ ^ 2) =
      ‖gradEmp x y w + lam • w‖ ^ 2 := by field_simp
  linarith

/-- The recursion behind the lower bound, on real numbers. -/
lemma recursion_step {a g g' D : ℝ} (ha : 0 < a) (hg : 0 < g) (hD : 0 < D)
    (hsmall : D * (g + a) ≤ 1 / 2) (hstep : g * (1 - D * (g + a)) ≤ g') :
    0 < g' ∧ 1 + a / g' ≤ (1 + a / g) * exp (2 * D * a) := by
  have hr : 0 < D * (g + a) := by positivity
  have hg' : 0 < g' := lt_of_lt_of_le (mul_pos hg (by linarith)) hstep
  refine ⟨hg', ?_⟩
  have h1 : 1 / g' ≤ 1 / g * (1 + 2 * (D * (g + a))) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ hg' hg]
    have := mul_le_mul_of_nonneg_right hstep (show 0 ≤ 1 + 2 * (D * (g + a)) by positivity)
    have h2 : 0 ≤ g * (D * (g + a)) * (1 - 2 * (D * (g + a))) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 ha.le
  have h4 : a * (1 / g * (1 + 2 * (D * (g + a)))) = a / g + (1 + a / g) * (2 * D * a) := by
    field_simp
  calc 1 + a / g' = 1 + a * (1 / g') := by ring
    _ ≤ 1 + (a / g + (1 + a / g) * (2 * D * a)) := by linarith
    _ = (1 + a / g) * (2 * D * a + 1) := by ring
    _ ≤ (1 + a / g) * exp (2 * D * a) := by gcongr; exact add_one_le_exp _

variable [CompleteSpace H]

/-- The main estimate, for any separable dataset and any stepsize at most `40`. -/
lemma BoundedSeparable.gap_lower (h : BoundedSeparable x y γ wStar) (hn : 0 < n) (hl : 0 < lam)
    (hL : 3 ≤ 1 / lam) (hη : 0 < η) (hη40 : η ≤ 40)
    (ha : lam * log (1 / lam) ^ 2 ≤ exp (-41) * (γ ^ 2 / 64000) * γ ^ 2 / 60000)
    (hmin : IsMinOn (regRisk x y lam) Set.univ wMin) (t : ℕ) :
    0 < regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin ∧
      1 + lam * log (1 / lam) ^ 2 / (regRisk x y lam (gd x y lam η 0 t) - regRisk x y lam wMin) ≤
        exp (lam * log (1 / lam) ^ 2 / (exp (-41) * (γ ^ 2 / 64000) / 4) +
          2 * (16000 / γ ^ 2) * (lam * log (1 / lam) ^ 2) * t) := by
  have hγ := h.margin_pos
  have hγ1 := h.margin_le_one
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hΛ : 1 ≤ log (1 / lam) := by
    rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_d9]
  have hmle := h.min_le hn hl hΛ hmin
  have hm0 : 0 ≤ regRisk x y lam wMin :=
    (empRisk_nonneg (x := x) (y := y) wMin).trans (empRisk_le_regRisk hl.le wMin)
  have hlog : log (exp 1 + γ ^ 2 / lam) ≤ 2 * log (1 / lam) := by
    have e : 2 * log (1 / lam) = log ((1 / lam) ^ 2) := by rw [log_pow]; norm_num
    rw [e]
    refine log_le_log (by positivity) ?_
    have : γ ^ 2 / lam ≤ 1 / lam := by gcongr
    nlinarith [exp_one_lt_d9]
  set Λ := log (1 / lam)
  set a := lam * Λ ^ 2 with hadef
  have ha0 : 0 < a := by positivity
  have hla : lam ≤ a := by rw [hadef]; nlinarith [one_le_pow₀ (n := 2) hΛ]
  set E := exp (-41) with hE
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := exp_le_one_iff.2 (by norm_num)
  set δ := γ ^ 2 / 64000 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 64000 := by rw [hδ]; gcongr
  -- consequences of the smallness of `a`
  have hA : a / γ ^ 2 ≤ E * δ / 60000 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hEδ : E * δ ≤ δ := mul_le_of_le_one_left hδ0.le hE1
  have haγ : a ≤ a / γ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have haγ1 : a / γ ≤ a / γ ^ 2 := by gcongr; nlinarith
  have hle : η * lam ≤ 1 := by nlinarith
  have hw (t : ℕ) : ‖gd x y lam η 0 t‖ ≤ 168 * (Λ / γ) := by
    refine (h.norm_gd_le' hn hl hη hle t).trans ?_
    calc _ ≤ 4 * ((40 * Λ + 2 * Λ) / γ) := by gcongr; linarith
      _ = _ := by ring
  have hw1 (t : ℕ) : lam * ‖gd x y lam η 0 t‖ ≤ 168 * (a / γ) := by
    calc _ ≤ lam * (168 * (Λ / γ)) := by gcongr; exact hw t
      _ = 168 * (lam * (Λ * 1) / γ) := by ring
      _ ≤ 168 * (lam * (Λ * Λ) / γ) := by gcongr
      _ = _ := by rw [hadef]; ring
  have hw2 (t : ℕ) : lam / 2 * ‖gd x y lam η 0 t‖ ^ 2 ≤ 14112 * (a / γ ^ 2) := by
    calc _ ≤ lam / 2 * (168 * (Λ / γ)) ^ 2 := by gcongr; exact hw t
      _ = _ := by rw [hadef]; ring
  have hmA : regRisk x y lam wMin ≤ 2 * (a / γ ^ 2) := by
    rw [mul_div_assoc'] ; exact hmle
  have hδ'0 : 0 < E * δ / 4 := by positivity
  have hfirst {g : ℝ} (hg : E * δ / 4 ≤ g) (s : ℕ) : 0 < g ∧ 1 + a / g ≤
      exp (a / (E * δ / 4) + 2 * (16000 / γ ^ 2) * a * s) := by
    refine ⟨hδ'0.trans_le hg, ?_⟩
    calc 1 + a / g ≤ 1 + a / (E * δ / 4) := by gcongr
      _ ≤ exp (a / (E * δ / 4)) := by linarith [add_one_le_exp (a / (E * δ / 4))]
      _ ≤ _ := exp_le_exp.2 (le_add_of_nonneg_right (by positivity))
  induction t with
  | zero =>
    refine hfirst ?_ 0
    have h1 : regRisk x y lam (0 : H) = log 2 := by
      rw [← avg_const hn (log 2)]
      simp [regRisk, empRisk, logisticLoss, one_add_one_eq_two]
    rw [gd_zero, h1]
    linarith [log_two_gt_d9]
  | succ t ih =>
    set w := gd x y lam η 0 t with hwdef
    set g := regRisk x y lam w - regRisk x y lam wMin with hgdef
    rcases le_or_gt δ g with hδg | hδg
    · -- a large gap: one step loses at most a constant factor
      refine hfirst ?_ _
      have hstep : ‖-(η • (gradEmp x y w + lam • w))‖ ≤ 41 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
        have h1 : ‖gradEmp x y w + lam • w‖ ≤ 1 + 168 * (a / γ) := by
          refine (norm_add_le _ _).trans (add_le_add
            ((h.norm_gradEmp_le w).trans (gradPot_le_one hn w)) ?_)
          rw [norm_smul, Real.norm_of_nonneg hl.le]; exact hw1 t
        calc _ ≤ 40 * (1 + 168 * (a / γ)) := by gcongr
          _ ≤ 41 := by linarith
      have h1 := h.empRisk_add_ge w _ hstep
      rw [← sub_eq_add_neg, ← gd_step, ← hE] at h1
      have h2 := empRisk_le_regRisk (x := x) (y := y) hl.le (gd x y lam η 0 (t + 1))
      have h3 : δ - 14112 * (a / γ ^ 2) ≤ empRisk x y w := by
        have : regRisk x y lam w = empRisk x y w + lam / 2 * ‖w‖ ^ 2 := rfl
        linarith [hw2 t]
      have h4 := mul_le_mul_of_nonneg_left h3 hE0.le
      have h5 : E * (14112 * (a / γ ^ 2)) ≤ E * (δ / 4) := by gcongr; linarith
      linarith
    · -- a small gap: the smoothness estimate
      obtain ⟨hg0, hgt⟩ := ih
      have hγ3 : 1 ≤ 1 / γ ^ 2 := by rw [one_le_div (by positivity)]; exact hγ2
      have hsum : 0 < g + a := by positivity
      have hβ1 : 170 * (a / γ ^ 2) ≤ 200 / γ ^ 2 * (g + a) := by
        have : 200 / γ ^ 2 * (g + a) = 200 * (g / γ ^ 2) + 200 * (a / γ ^ 2) := by ring
        have : 0 ≤ g / γ ^ 2 := by positivity
        have : 0 ≤ a / γ ^ 2 := by positivity
        linarith
      have hgrad := h.grad_sq_le hl hmin w (β := 200 / γ ^ 2 * (g + a)) (by positivity)
        (by linarith) (by linarith [hw1 t]) (by
          have h1 : gradPot x y w ≤ g + 2 * (a / γ ^ 2) := by
            linarith [gradPot_le_empRisk (x := x) (y := y) w,
              empRisk_le_regRisk (x := x) (y := y) hl.le w]
          have h2 : g ≤ g / γ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
          calc 2 * exp 2 * gradPot x y w ≤ 2 * 7.39 * (g + 2 * (a / γ ^ 2)) := by
                gcongr
                · exact gradPot_nonneg w
                · exact exp_two_lt.le
            _ ≤ 200 * (g / γ ^ 2) + 200 * (a / γ ^ 2) := by
                have : 0 ≤ a / γ ^ 2 := by positivity
                linarith
            _ = _ := by ring)
      have hsc := regRisk_strong (x := x) (y := y) lam w (gd x y lam η 0 (t + 1))
      rw [gd_step, ← hwdef, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at hsc
      have hlow : g * (1 - 16000 / γ ^ 2 * (g + a)) ≤
          regRisk x y lam (gd x y lam η 0 (t + 1)) - regRisk x y lam wMin := by
        rw [gd_step, ← hwdef]
        have h0 : 0 ≤ lam / 2 * ‖-(η • (gradEmp x y w + lam • w))‖ ^ 2 := by positivity
        have h1 : η * ‖gradEmp x y w + lam • w‖ ^ 2 ≤ 40 * (2 * (200 / γ ^ 2 * (g + a)) * g) :=
          mul_le_mul hη40 hgrad (by positivity) (by norm_num)
        have h2 : 40 * (2 * (200 / γ ^ 2 * (g + a)) * g) = g * (16000 / γ ^ 2 * (g + a)) := by
          ring
        linarith
      obtain ⟨r₁, r₂⟩ := recursion_step ha0 hg0 (show 0 < 16000 / γ ^ 2 by positivity) (by
        calc 16000 / γ ^ 2 * (g + a) ≤ 16000 / γ ^ 2 * (δ + δ) := by gcongr; linarith
          _ = 1 / 2 := by rw [hδ]; field_simp; norm_num) hlow
      refine ⟨r₁, r₂.trans ?_⟩
      calc _ ≤ exp (a / (E * δ / 4) + 2 * (16000 / γ ^ 2) * a * t) *
            exp (2 * (16000 / γ ^ 2) * a) := by gcongr
        _ = _ := by rw [← exp_add]; push_cast; ring_nf

end Core

/-! ### The hard dataset -/

/-- Lemma 17 (A stepsize bound), with `40` in place of the paper's `20`. -/
lemma eta_le_of_antitone {γ lam η : ℝ} (h₀ : 0 < γ) (h₁ : γ < 1 / 10) (hl : 0 < lam) (hη : 0 < η)
    (h : regRisk (hardData γ) 1 lam (gd (hardData γ) 1 lam η 0 1) ≤
      regRisk (hardData γ) 1 lam (gd (hardData γ) 1 lam η 0 0)) : η ≤ 40 := by
  have e0 : regRisk (hardData γ) 1 lam 0 = log 2 := by
    rw [← avg_const (n := 2) (by norm_num) (log 2)]
    simp [regRisk, empRisk, logisticLoss, one_add_one_eq_two]
  rw [gd_zero, e0] at h
  have h1 := (empRisk_le_regRisk (x := hardData γ) (y := 1) hl.le
    (gd (hardData γ) 1 lam η 0 1)).trans h
  have hz : ⟪hardData γ 1, gd (hardData γ) 1 lam η 0 1⟫_ℝ = η / 4 * (2 * γ ^ 2 - 1 / 5) := by
    have e1 := gd_step (x := hardData γ) (y := 1) (lam := lam) (η := η) 0 0
    rw [gd_zero, zero_add (1 : ℕ)] at e1
    rw [e1]
    simp [gradEmp, hardData, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [empRisk, Fin.sum_univ_two] at h1
  simp only [Pi.one_apply, one_mul, hz] at h1
  have h2 := logisticLoss_nonneg ⟪hardData γ 0, gd (hardData γ) 1 lam η 0 1⟫_ℝ
  have h3 := neg_le_logisticLoss (η / 4 * (2 * γ ^ 2 - 1 / 5))
  have h4 := log_two_lt_d9
  push_cast at h1
  have h5 : γ ^ 2 ≤ 1 / 100 := by nlinarith
  nlinarith

/-- `λ ln²(1/λ)` is as small as we like. -/
lemma lam_log_sq_le {lam κ : ℝ} (hl : 0 < lam) (hκ : 0 < κ) (h3 : 3 ≤ 1 / lam)
    (h : 256 / κ ^ 2 ≤ 1 / lam) : lam * log (1 / lam) ^ 2 ≤ κ := by
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ m ^ 4 = 1 / lam :=
    ⟨√√(1 / lam), by positivity, by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (by positivity),
        sq_sqrt (by positivity)]⟩
  have hL0 : 0 ≤ log (1 / lam) := log_nonneg (by linarith)
  have hL : log (1 / lam) ≤ 4 * m := by
    rw [← hm, log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos hm0]
  have hm2 : 16 / κ ≤ m ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, show 2 * 2 = 4 by norm_num, hm, div_pow]
    norm_num
    simpa using h
  have hlm : lam * m ^ 4 = 1 := by rw [hm]; field_simp
  rw [div_le_iff₀ hκ] at hm2
  calc lam * log (1 / lam) ^ 2 ≤ lam * (4 * m) ^ 2 := by gcongr
    _ = lam * m ^ 2 * 16 := by ring
    _ ≤ lam * m ^ 2 * (m ^ 2 * κ) := by gcongr
    _ = κ := by linear_combination κ * hlm

theorem theorem3 : Theorem3 := by
  intro γ h₀ h₁
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hγ3 : γ ^ 2 ≤ 1 := by nlinarith
  set κ := exp (-41) * (γ ^ 2 / 64000) * γ ^ 2 / 60000 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨256 / κ ^ 2 + 3, by linarith [show 0 < 256 / κ ^ 2 by positivity], 2, by norm_num,
    14 * (16000 / γ ^ 2), ?_, ?_⟩
  · have : 1 ≤ 1 / γ ^ 2 := by rw [one_le_div hγ2]; exact hγ3
    have e : 14 * (16000 / γ ^ 2) = 224000 * (1 / γ ^ 2) := by ring
    linarith
  intro lam ε η wMin hl hlam hε hεa hη hmin hanti t ht
  have hC : 256 / κ ^ 2 + 3 ≤ 1 / lam := by
    rw [le_one_div (by positivity) hl]; exact hlam.le
  have h256 : 0 < 256 / κ ^ 2 := by positivity
  have h3 : 3 ≤ 1 / lam := by linarith
  have ha := lam_log_sq_le hl hκ0 h3 (by linarith)
  have hη40 := eta_le_of_antitone h₀ h₁ hl hη (hanti (Nat.zero_le 1))
  obtain ⟨hg0, hg⟩ := (hardData_boundedSeparable h₀ h₁).gap_lower (by norm_num) hl h3 hη hη40 ha
    hmin t
  have hΛ : 0 < log (1 / lam) := log_pos (by linarith)
  rw [mul_assoc 2 lam] at hεa ⊢
  rw [mul_assoc (14 * _) lam]
  set a := lam * log (1 / lam) ^ 2
  have ha0 : 0 < a := by positivity
  set g := regRisk (hardData γ) 1 lam (gd (hardData γ) 1 lam η 0 t) - regRisk (hardData γ) 1 lam wMin
  have h4 : 1 + a / ε ≤ exp (a / (exp (-41) * (γ ^ 2 / 64000) / 4) +
      2 * (16000 / γ ^ 2) * a * t) := by
    refine le_trans ?_ hg
    gcongr
  have h5 : a / (exp (-41) * (γ ^ 2 / 64000) / 4) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    refine ha.trans ?_
    rw [hκ]
    have : 0 < exp (-41) * (γ ^ 2 / 64000) := by positivity
    nlinarith
  have hx : 1 / 2 < a / ε := by rw [div_lt_div_iff₀ (by norm_num) hε]; linarith
  have h6 := (log_le_iff_le_exp (by positivity)).2 h4
  have h7 : 1 / 3 ≤ log (1 + a / ε) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    have : (1 + a / ε)⁻¹ ≤ (3 / 2)⁻¹ := by gcongr; linarith
    linarith
  have h8 : log (2 * a / ε) ≤ log 2 + log (1 + a / ε) := by
    rw [← log_mul (by norm_num) (by positivity)]
    refine log_le_log (by positivity) ?_
    have : 2 * a / ε = 2 * (a / ε) := by ring
    linarith
  rw [div_le_iff₀ (by positivity)]
  have h9 : t * (14 * (16000 / γ ^ 2) * a) = 7 * (2 * (16000 / γ ^ 2) * a * t) := by ring
  rw [h9]
  linarith [log_two_lt_d9]

/-- The printed bound for `ε ≤ λ²` follows from the repaired one. -/
theorem theorem3SmallError : Theorem3SmallError := by
  intro γ h₀ h₁
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, H⟩ := theorem3 γ h₀ h₁
  refine ⟨C₁ + 3, by linarith, 2 * C₃, by linarith, ?_⟩
  intro lam ε η wMin hl hlam hε hεl hη hmin hanti t ht
  have hC : C₁ + 3 < 1 / lam := by rwa [lt_one_div (by linarith) hl]
  have hlam1 : lam < 1 := by
    have h3 : 1 < 1 / lam := by linarith
    rwa [lt_one_div one_pos hl, div_one] at h3
  have hΛ : 1 ≤ log (1 / lam) := by
    rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_d9]
  have hΛ2 : 1 ≤ log (1 / lam) ^ 2 := one_le_pow₀ hΛ
  have hla : lam ≤ C₂ * lam * log (1 / lam) ^ 2 := by
    calc lam = 1 * lam * 1 := by ring
      _ ≤ _ := by gcongr
  have key := H lam ε η wMin hl (by rw [lt_one_div hl (by linarith)]; linarith) hε
    (by nlinarith) hη hmin hanti t ht
  refine le_trans ?_ key
  have h1 : 2 * log (1 / lam) ≤ log (1 / ε) := by
    have e : 2 * log (1 / lam) = log ((1 / lam) ^ 2) := by rw [log_pow]; norm_num
    rw [e, one_div_pow]
    exact log_le_log (by positivity) (by gcongr)
  have h2 : log (1 / ε) - log (1 / lam) ≤ log (C₂ * lam * log (1 / lam) ^ 2 / ε) := by
    rw [← log_div (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    calc 1 / ε / (1 / lam) = lam / ε := by field_simp
      _ ≤ _ := by gcongr
  have e : 2 * C₃ * lam * log (1 / lam) ^ 2 = 2 * (C₃ * lam * log (1 / lam) ^ 2) := by ring
  rw [e, ← div_div]
  gcongr
  linarith

end LargeStepsizes
