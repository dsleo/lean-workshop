import LargeStepsizes.Basic
import LargeStepsizes.Statements
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Proposition 6, from the theorem of Srebro, Sridharan and Tewari

The external theorem is an explicit hypothesis, not an axiom. We apply it to the balls of radius
`2^i` with confidence `δ / 2^(i+1)`, and take a union bound.
-/

open Real MeasureTheory
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

lemma sum_signs_norm_sq (x : Fin n → H) :
    ∑ s : Fin n → Bool, ‖∑ i, (if s i then (1 : ℝ) else -1) • x i‖ ^ 2 =
      2 ^ n * ∑ i, ‖x i‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [← Finset.sum_add_distrib]
    have (v : H) : ‖(1 : ℝ) • x 0 + v‖ ^ 2 + ‖(-1 : ℝ) • x 0 + v‖ ^ 2 =
        2 * ‖x 0‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_add_sq_real]
      simp only [one_smul, neg_smul, norm_neg, inner_neg_left]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, ih fun i ↦ x i.succ]
    simp
    ring

/-- Linear predictors on the unit ball have Rademacher complexity at most `B / √n`. -/
lemma linearRademacher_le {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n) (x : Fin n → H)
    (hx : ∀ i, ‖x i‖ ≤ 1) : linearRademacher B x ≤ B / √n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set N : (Fin n → Bool) → ℝ := fun s ↦ ‖∑ i, (if s i then (1 : ℝ) else -1) • x i‖ with hN
  have h1 (s : Fin n → Bool) : ⨆ w : Metric.closedBall (0 : H) B,
      (1 / n) * |∑ i, (if s i then 1 else -1) * ⟪x i, (w : H)⟫_ℝ| ≤ B / n * N s := by
    have : Nonempty (Metric.closedBall (0 : H) B) := ⟨⟨0, by simpa using hB⟩⟩
    refine ciSup_le fun w ↦ ?_
    have hw : ‖(w : H)‖ ≤ B := mem_closedBall_zero_iff.1 w.2
    have e : ∑ i, (if s i then 1 else -1) * ⟪x i, (w : H)⟫_ℝ =
        ⟪∑ i, (if s i then (1 : ℝ) else -1) • x i, (w : H)⟫_ℝ := by
      simp only [sum_inner, real_inner_smul_left]
    rw [e]
    calc (1 / n : ℝ) * |⟪∑ i, (if s i then (1 : ℝ) else -1) • x i, (w : H)⟫_ℝ|
        ≤ (1 / n) * (N s * B) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      _ = B / n * N s := by ring
  -- Cauchy–Schwarz
  have h2 : ∑ s, N s ≤ 2 ^ n * √n := by
    have h3 : (∑ s, N s) ^ 2 ≤ (2 ^ n * √n) ^ 2 := by
      have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := N)
      have h5 : ∑ i, ‖x i‖ ^ 2 ≤ n := by
        refine (Finset.sum_le_sum fun i _ ↦ pow_le_one₀ (norm_nonneg _) (hx i)).trans ?_
        simp
      rw [hN, sum_signs_norm_sq] at h4
      simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h4
      rw [mul_pow, sq_sqrt hn0.le]
      calc _ ≤ _ := h4
        _ ≤ 2 ^ n * (2 ^ n * (n : ℝ)) := by gcongr
        _ = _ := by ring
    exact le_of_sq_le_sq h3 (by positivity)
  calc linearRademacher B x ≤ (1 / 2 ^ n) * ∑ s, B / n * N s := by
        unfold linearRademacher
        gcongr with s
        exact h1 s
    _ ≤ (1 / 2 ^ n) * (B / n * (2 ^ n * √n)) := by rw [← Finset.mul_sum]; gcongr
    _ = B / √n := by
        have h6 : √(n : ℝ) * √n = n := mul_self_sqrt hn0.le
        have h7 : √(n : ℝ) ≠ 0 := (sqrt_pos.2 hn0).ne'
        field_simp
        rw [sq, h6]

lemma continuous_logisticLoss : Continuous logisticLoss := by
  unfold logisticLoss
  exact Continuous.log (by fun_prop) fun z ↦ by positivity

lemma logisticLoss_le_add {z B : ℝ} (hB : 0 ≤ B) (hz : -z ≤ B) :
    logisticLoss z ≤ log 2 + B := by
  rw [logisticLoss, log_le_iff_le_exp (by positivity), exp_add, exp_log two_pos]
  linarith [exp_le_exp.2 hz, one_le_exp hB]

/-- The logistic loss of a label `±1` is `1`-smooth. -/
lemma smooth_logisticLoss {y : ℝ} (hy : y = 1 ∨ y = -1) :
    Differentiable ℝ (fun s ↦ logisticLoss (y * s)) ∧
      LipschitzWith 1 (deriv fun s ↦ logisticLoss (y * s)) := by
  have h0 (s : ℝ) : HasDerivAt (fun s ↦ y * s) y s := by
    simpa using (hasDerivAt_id s).const_mul y
  have h1 (s : ℝ) := (hasDerivAt_logisticLoss (y * s)).comp s (h0 s)
  have h2 : (deriv fun s ↦ logisticLoss (y * s)) = fun s ↦ -(1 / (1 + exp (y * s))) * y :=
    funext fun s ↦ (h1 s).deriv
  have h3 (s : ℝ) := (((hasDerivAt_sig (y * s)).comp s (h0 s)).neg).mul_const y
  refine ⟨fun s ↦ (h1 s).differentiableAt, ?_⟩
  rw [h2]
  refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (h3 s).differentiableAt) fun s ↦ ?_
  have e := (h3 s).deriv
  have hp : 0 < 1 / (1 + exp (y * s)) := by positivity
  have hp1 : 1 / (1 + exp (y * s)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [exp_pos (y * s)]
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  refine (congrArg norm e).le.trans ?_
  set p := 1 / (1 + exp (y * s))
  have hyy : y * y = 1 := by rcases hy with h | h <;> simp [h]
  have e' : -(-(p * (1 - p)) * y) * y = p * (1 - p) := by linear_combination (p * (1 - p)) * hyy
  rw [e', Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (by linarith))]
  nlinarith

omit [InnerProductSpace ℝ H] in
lemma exists_radius (w : H) : ∃ i : ℕ, ‖w‖ ≤ 2 ^ i ∧ (4 : ℝ) ^ i ≤ 4 * max 1 (‖w‖ ^ 2) := by
  classical
  have hex : ∃ i : ℕ, ‖w‖ ≤ 2 ^ i :=
    (pow_unbounded_of_one_lt ‖w‖ one_lt_two).imp fun _ h ↦ h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have h1 := le_max_left 1 (‖w‖ ^ 2)
  rcases h : Nat.find hex with _ | i
  · rw [pow_zero]; linarith
  · have h2 : (2 : ℝ) ^ i < ‖w‖ := not_le.1 (Nat.find_min hex (by omega))
    have h3 : ((2 : ℝ) ^ i) ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
    have h4 : ((2 : ℝ) ^ i) ^ 2 = 4 ^ i := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pow_succ]
    linarith [le_max_right 1 (‖w‖ ^ 2)]

/-- The arithmetic of the union bound. -/
lemma radius_arith {K L δ : ℝ} {i : ℕ} (hK : 0 < K) (hL : 0 ≤ L) (hn : 2 ≤ n) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    L + K * (√L * (log n ^ (3 / 2 : ℝ) * (2 ^ i / √n) +
        √((log 2 + 2 ^ i) * log (1 / (δ / 2 / 2 ^ i)) / n)) + log n ^ 3 * (2 ^ i / √n) ^ 2 +
        (log 2 + 2 ^ i) * log (1 / (δ / 2 / 2 ^ i)) / n) ≤
      (1 + K) * L + 18 * K * (4 ^ i * (log n ^ 3 + log (1 / δ)) / n) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : log 2 ≤ log n := log_le_log two_pos hn2
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  have hln0 : 0 < log n := by linarith
  have hcube : 1 ≤ 4 * log n ^ 3 := by
    have : (0.69 : ℝ) ^ 3 ≤ log n ^ 3 := by gcongr; linarith
    norm_num at this ⊢; linarith
  have hd : 0 < log (1 / δ) := log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hp1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  have hi : (i : ℝ) + 1 ≤ 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self (n := i)
  have hconf : log (1 / (δ / 2 / 2 ^ i)) = log (1 / δ) + (i + 1) * log 2 := by
    have : 1 / (δ / 2 / 2 ^ i) = 1 / δ * 2 ^ (i + 1) := by field_simp; ring
    rw [this, log_mul (by positivity) (by positivity), log_pow]
    push_cast; ring
  set d := log (1 / δ)
  set T := log n ^ 3 + d with hT
  set β := (log 2 + 2 ^ i) * log (1 / (δ / 2 / 2 ^ i)) / n with hβ
  have hβ0 : 0 ≤ β := by rw [hβ, hconf]; positivity
  have hβle : β ≤ 8 * (4 ^ i * T / n) := by
    have h5 : log (1 / (δ / 2 / 2 ^ i)) ≤ 2 ^ i * (d + 1) := by
      rw [hconf]
      have h6 : (i + 1) * log 2 ≤ 2 ^ i * 1 := by gcongr; linarith
      have h7 : 1 * d ≤ 2 ^ i * d := by gcongr
      linarith
    have h8 : log 2 + 2 ^ i ≤ 2 * 2 ^ i := by linarith
    have h9 : d + 1 ≤ 4 * T := by rw [hT]; linarith
    calc β ≤ 2 * 2 ^ i * (2 ^ i * (4 * T)) / n := by
          rw [hβ]
          have : 0 ≤ log (1 / (δ / 2 / 2 ^ i)) := by rw [hconf]; positivity
          have h10 : 2 ^ i * (d + 1) ≤ 2 ^ i * (4 * T) := by gcongr
          have h11 := mul_le_mul h8 (h5.trans h10) this (by positivity)
          gcongr
      _ = 8 * (4 ^ i * T / n) := by rw [h4]; ring
  have hR : (2 ^ i / √(n : ℝ)) ^ 2 = 4 ^ i / n := by
    rw [div_pow, sq_sqrt hn0.le, h4, sq]
  set ρ := log n ^ 3 * (2 ^ i / √(n : ℝ)) ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρle : ρ ≤ 4 ^ i * T / n := by
    rw [hρ, hR]
    have : log n ^ 3 * (4 ^ i / n) ≤ T * (4 ^ i / n) := by gcongr; rw [hT]; linarith
    refine this.trans_eq (by ring)
  -- AM-GM
  set A := log n ^ (3 / 2 : ℝ) * (2 ^ i / √(n : ℝ)) with hA
  have hA2 : A ^ 2 = ρ := by
    rw [hA, mul_pow, hρ, ← rpow_natCast (log n ^ (3 / 2 : ℝ)) 2, ← rpow_mul hln0.le]
    norm_num
  have hs := sq_sqrt hβ0
  have hsL := sq_sqrt hL
  have ham : √L * (A + √β) ≤ L + (ρ + β) := by
    nlinarith [sq_nonneg (√L - A), sq_nonneg (√L - √β)]
  have hin : √L * (A + √β) + ρ + β ≤ L + 18 * (4 ^ i * T / n) := by linarith
  have := mul_le_mul_of_nonneg_left hin hK.le
  linarith

theorem proposition6OfSrebro : Proposition6OfSrebro.{u} := by
  rintro ⟨K, hK, hS⟩
  refine ⟨1 + 73 * K, by linarith, ?_⟩
  intro H _ _ _ _ _ _ P _ γ wStar δ n hn hP hδ hδ1
  have hn0 : 0 < n := by omega
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hδi (i : ℕ) : 0 < δ / 2 / 2 ^ i := by positivity
  have hδi1 (i : ℕ) : δ / 2 / 2 ^ i < 1 := by
    have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    exact (div_le_self (by positivity) h1).trans_lt (by linarith)
  have hball (i : ℕ) := hS H P (fun s y ↦ logisticLoss (y * s)) 1 (log 2 + 2 ^ i) (2 ^ i)
    (2 ^ i / √n) (δ / 2 / 2 ^ i) n hn (by positivity) (hδi i) (hδi1 i)
    (continuous_logisticLoss.comp (continuous_snd.mul continuous_fst)).measurable hP.norm_le
    (by
      filter_upwards [hP.label] with p hp
      refine ⟨(smooth_logisticLoss hp).1, (smooth_logisticLoss hp).2,
        fun s ↦ logisticLoss_nonneg _, fun s hs ↦ logisticLoss_le_add (by positivity) ?_⟩
      obtain ⟨h1, h2⟩ := abs_le.1 hs
      rcases hp with h | h <;> rw [h] <;> linarith)
    (fun x hx ↦ linearRademacher_le (by positivity) hn0 x hx)
  refine (measure_mono (t := ⋃ i : ℕ, _) ?_).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum hball).trans ?_))
  · intro S hSmem
    simp only [Set.mem_ofPred_eq, not_forall] at hSmem
    obtain ⟨w, hw⟩ := hSmem
    obtain ⟨i, hi, hi4⟩ := exists_radius w
    refine Set.mem_iUnion.2 ⟨i, fun hgood ↦ hw ?_⟩
    refine (hgood w hi).trans ?_
    have hL := empRisk_nonneg (x := fun i ↦ (S i).1) (y := fun i ↦ (S i).2) w
    have harith := radius_arith (i := i) hK hL hn hδ hδ1
    simp only [NNReal.coe_one, sqrt_one, one_mul]
    refine harith.trans ?_
    set L := empRisk (fun i ↦ (S i).1) (fun i ↦ (S i).2) w
    have hT : 0 ≤ log n ^ 3 + log (1 / δ) := by
      have h1 : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
      have h2 : 0 < log (1 / δ) := log_pos (by rw [lt_div_iff₀ hδ]; linarith)
      positivity
    have h1 : 4 ^ i * (log n ^ 3 + log (1 / δ)) / n ≤
        4 * (max 1 (‖w‖ ^ 2) * (log n ^ 3 + log (1 / δ)) / n) := by
      rw [← mul_div_assoc, ← mul_assoc]; gcongr
    have h2 : 0 ≤ max 1 (‖w‖ ^ 2) * (log n ^ 3 + log (1 / δ)) / n := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 18 * K by positivity)
    have h4 := mul_nonneg hK.le hL
    have h5 := mul_nonneg hK.le h2
    linarith
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (hδi i).le) (summable_geometric_two' δ),
      tsum_geometric_two']

end LargeStepsizes
