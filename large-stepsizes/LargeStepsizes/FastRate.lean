import LargeStepsizes.PACBayes
import LargeStepsizes.Population

/-!
# Proposition 6 without the external theorem

The paper deduces Proposition 6 from the theorem of Srebro, Sridharan and Tewari. Here it follows from
the bound of `PACBayes.lean`, applied twice. The first use controls the part of the logistic loss that
is bounded. The second, with predictors `(K / 2^j) w` and shift `K / 2` for `K = 4 ln n`, controls the
events `y xᵀw ≤ -2^j`, whose weighted sum over `j` dominates the linear part.
-/

open Real MeasureTheory
open scoped InnerProductSpace

namespace LargeStepsizes

universe u

lemma sum_two_pow (J : ℕ) : ∑ j ∈ Finset.range J, (2 : ℝ) ^ j = 2 ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

lemma le_dyadic_sum {t : ℝ} {c : ℕ → ℝ} (h0 : ∀ j, 0 ≤ c j) (h1 : ∀ j, 2 ^ j ≤ t → 1 ≤ c j)
    (J : ℕ) (ht : t ≤ 2 ^ J) : t ≤ 1 + ∑ j ∈ Finset.range J, 2 ^ j * c j := by
  induction J with
  | zero => simpa using ht
  | succ J ih =>
    rcases le_total t (2 ^ J) with h | h
    · rw [Finset.sum_range_succ]
      have := mul_nonneg (pow_nonneg zero_le_two J : (0 : ℝ) ≤ 2 ^ J) (h0 J)
      linarith [ih h]
    · have h2 : ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j ≤
          ∑ j ∈ Finset.range (J + 1), 2 ^ j * c j := by
        refine Finset.sum_le_sum fun j hj ↦ le_mul_of_one_le_right (by positivity) (h1 j ?_)
        exact (pow_le_pow_right₀ one_le_two (by simpa using Finset.mem_range_succ_iff.1 hj)).trans h
      rw [sum_two_pow] at h2
      linarith

lemma dyadic_sum_le {u : ℝ} (hu : 0 ≤ u) (J : ℕ) :
    ∑ j ∈ Finset.range J, (if (2 : ℝ) ^ j < u then (2 : ℝ) ^ j else 0) ≤ 2 * u := by
  induction J with
  | zero => simpa using hu
  | succ J ih =>
    by_cases h : (2 : ℝ) ^ J < u
    · have h2 : ∑ j ∈ Finset.range (J + 1), (if (2 : ℝ) ^ j < u then (2 : ℝ) ^ j else 0) ≤
          ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact le_rfl
        · positivity
      rw [sum_two_pow, pow_succ] at h2
      linarith
    · rw [Finset.sum_range_succ, ite_eq_right h, add_zero]; exact ih

/-- The logistic loss is dominated by sigmoid losses at dyadic scales. -/
lemma logisticLoss_le_dyadic {z K : ℝ} (hK : 0 ≤ K) (J : ℕ) (hz : -z ≤ 2 ^ J) :
    logisticLoss z ≤
      4 * sg z + 2 * ∑ j ∈ Finset.range J, 2 ^ j * sg (K / 2 ^ j * z + K / 2) := by
  have hhalf {s : ℝ} (hs : s ≤ 0) : 1 / 2 ≤ sg s := by
    rw [sg]; gcongr; linarith [exp_le_one_iff.2 hs]
  rcases le_total 0 z with h | h
  · have h1 : logisticLoss z ≤ 4 * sg z := by
      refine (logisticLoss_le_exp z).trans ?_
      have h2 := one_le_exp h
      have h3 : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      have h4 : exp (-z) ≤ 1 := exp_le_one_iff.2 (by linarith)
      rw [sg, mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    have h2 : 0 ≤ ∑ j ∈ Finset.range J, 2 ^ j * sg (K / 2 ^ j * z + K / 2) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (sg_pos _).le
    linarith
  · have h1 := logisticLoss_le_add (z := z) (B := -z) (by linarith) le_rfl
    have h2 := le_dyadic_sum (t := -z) (c := fun j ↦ 2 * sg (K / 2 ^ j * z + K / 2))
      (fun j ↦ mul_nonneg zero_le_two (sg_pos _).le) (fun j hj ↦ ?_) J hz
    · have h3 : ∑ j ∈ Finset.range J, 2 ^ j * (2 * sg (K / 2 ^ j * z + K / 2)) =
          2 * ∑ j ∈ Finset.range J, 2 ^ j * sg (K / 2 ^ j * z + K / 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h3] at h2
      linarith [hhalf h, log_two_lt_d9]
    · have h4 : K / 2 ^ j * 2 ^ j = K := by field_simp
      have h5 := mul_le_mul_of_nonneg_left hj (show 0 ≤ K / 2 ^ j by positivity)
      have := hhalf (s := K / 2 ^ j * z + K / 2) (by linarith)
      linarith

/-- Conversely, up to an exponentially small error. -/
lemma dyadic_le_logisticLoss {z K : ℝ} (hK : 0 ≤ K) (J : ℕ) :
    ∑ j ∈ Finset.range J, 2 ^ j * sg (K / 2 ^ j * z + K / 2) ≤
      8 * logisticLoss z + 2 ^ J * exp (-(K / 4)) := by
  have hl := logisticLoss_nonneg z
  have hzl : -z ≤ logisticLoss z := by
    rw [logisticLoss, le_log_iff_exp_le (by positivity)]; linarith
  have h1 (j : ℕ) : 2 ^ j * sg (K / 2 ^ j * z + K / 2) ≤
      (if (2 : ℝ) ^ j < 4 * logisticLoss z then (2 : ℝ) ^ j else 0) +
        2 ^ j * exp (-(K / 4)) := by
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left (sg_le_one (K / 2 ^ j * z + K / 2))
        (show (0 : ℝ) ≤ 2 ^ j by positivity)
      have h2 : 0 ≤ 2 ^ j * exp (-(K / 4)) := by positivity
      linarith
    · rw [zero_add]
      gcongr
      have h2 : -(2 ^ j / 4) ≤ z := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ K / 2 ^ j by positivity)
      have h4 : K / 2 ^ j * -(2 ^ j / 4) = -(K / 4) := by field_simp
      rw [sg, exp_neg, ← one_div]
      gcongr
      have h5 : exp (K / 4) ≤ exp (K / 2 ^ j * z + K / 2) := exp_le_exp.2 (by linarith)
      linarith
  refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_two_pow]
  have h2 := dyadic_sum_le (u := 4 * logisticLoss z) (by linarith) J
  nlinarith [exp_pos (-(K / 4))]

/-- The arithmetic of the final bound. -/
lemma fast_arith {n : ℕ} {L W N d T : ℝ} (hn : 2 ≤ n) (hW : 1 ≤ W) (hNW : N ≤ W)
    (hd : 0 ≤ d) (hT1 : 1 ≤ T) (hTW : T ≤ 4 * W) (hL : 0 ≤ L) :
    4 * (24 * L + (4 * N + 8 * (log 2 + d)) / n) +
      2 * (24 * (8 * L + T * (1 / n)) +
        (8 * (4 * log n) ^ 2 * N + 8 * (log 2 + d) * T) / n) ≤
      2000 * (L + W * (log n ^ 3 + d) / n) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : log 2 ≤ log n := log_le_log two_pos hn2
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  set l := log (n : ℝ)
  have hl : 0.69 ≤ l := by linarith
  have hsq : l ^ 2 ≤ 2 * l ^ 3 := by nlinarith [sq_nonneg l]
  have hcube : 1 ≤ 4 * l ^ 3 := by
    have : (0.69 : ℝ) ^ 3 ≤ l ^ 3 := by gcongr
    norm_num at this ⊢; linarith
  have hD : (log 2 + d) * T ≤ (1 + d) * (4 * W) := by
    have : log 2 + d ≤ 1 + d := by linarith
    exact mul_le_mul this hTW (by linarith) (by linarith)
  have h1 : l ^ 2 * N ≤ 2 * l ^ 3 * W := by
    exact (mul_le_mul_of_nonneg_left hNW (sq_nonneg l)).trans
      (mul_le_mul_of_nonneg_right hsq (by linarith))
  have h2 : W ≤ 4 * l ^ 3 * W := le_mul_of_one_le_left (by linarith) hcube
  have h3 : d ≤ W * d := le_mul_of_one_le_left hd hW
  have key : 4 * (4 * N + 8 * (log 2 + d)) + 48 * T +
      2 * (8 * (4 * l) ^ 2 * N + 8 * (log 2 + d) * T) ≤ 2000 * (W * (l ^ 3 + d)) := by
    have h4 : 0 ≤ W * d := by positivity
    have h5 : 0 ≤ l ^ 3 * W := by positivity
    nlinarith
  have h6 := div_le_div_of_nonneg_right key hn0.le
  have e : 4 * (24 * L + (4 * N + 8 * (log 2 + d)) / n) +
      2 * (24 * (8 * L + T * (1 / n)) + (8 * (4 * l) ^ 2 * N + 8 * (log 2 + d) * T) / n) =
      480 * L + (4 * (4 * N + 8 * (log 2 + d)) + 48 * T +
        2 * (8 * (4 * l) ^ 2 * N + 8 * (log 2 + d) * T)) / n := by ring
  rw [e]
  have h7 : 2000 * (W * (l ^ 3 + d)) / n = 2000 * (W * (l ^ 3 + d) / n) := by ring
  rw [h7] at h6
  linarith

/-- **Proposition 6**, with no external hypothesis. -/
theorem proposition6 : Proposition6.{u} := by
  refine ⟨2000, by norm_num, ?_⟩
  intro H _ _ _ _ _ _ P _ γ wStar δ n hn hP hδ hδ1
  have hn0 : 0 < n := by omega
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hPn : ∀ᵐ p ∂P, ‖p.2 • p.1‖ ≤ 1 := by
    filter_upwards [hP.label, hP.norm_le] with p h1 h2
    rcases h1 with h | h <;> simpa [h] using h2
  set K := 4 * log (n : ℝ) with hK
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (log_natCast_nonneg n)
  have hd : 0 < log (1 / δ) := log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hlogδ : log (1 / (δ / 2)) = log 2 + log (1 / δ) := by
    rw [← log_mul two_ne_zero (by positivity)]; congr 1; field_simp
  have hb₀ := measure_bad_le hn0 P hPn 0 (half_pos hδ)
  have hb₁ := measure_bad_le hn0 P hPn (K / 2) (half_pos hδ)
  refine (measure_mono (t := (⋃ w, badSet P 0 (δ / 2) n w) ∪ ⋃ w, badSet P (K / 2) (δ / 2) n w)
    ?_).trans ((measure_union_le _ _).trans ((add_le_add hb₀ hb₁).trans_eq ?_))
  swap
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  intro S hS
  by_contra hgood
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, badSet, Set.mem_ofPred_eq,
    not_lt, hlogδ] at hgood
  obtain ⟨h₀, h₁⟩ := hgood
  refine hS fun w ↦ ?_
  obtain ⟨J, hJ, hJ4⟩ := exists_radius w
  set L := empRisk (fun i ↦ (S i).1) (fun i ↦ (S i).2) w with hL
  set D := log 2 + log (1 / δ) with hD
  have hexpK : exp (-(K / 4)) = 1 / n := by
    rw [hK, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), exp_neg, exp_log hn0', one_div]
  have hscale (j : ℕ) (p : H × ℝ) : sgLoss (K / 2) ((K / 2 ^ j) • w) p =
      sg (K / 2 ^ j * (p.2 * ⟪p.1, w⟫_ℝ) + K / 2) := by
    rw [sgLoss, real_inner_smul_right, mul_left_comm]
  -- the population risk
  have hint (j : ℕ) := integrable_sgLoss P (K / 2) ((K / 2 ^ j) • w)
  have hsumint : Integrable (fun p ↦ ∑ j ∈ Finset.range J,
      2 ^ j * sgLoss (K / 2) ((K / 2 ^ j) • w) p) P :=
    integrable_finsetSum _ fun j _ ↦ (hint j).const_mul _
  have hpop : popRisk P w ≤ 4 * ∫ p, sgLoss 0 w p ∂P +
      2 * ∑ j ∈ Finset.range J, 2 ^ j * ∫ p, sgLoss (K / 2) ((K / 2 ^ j) • w) p ∂P := by
    have h1 : popRisk P w ≤ ∫ p, (4 * sgLoss 0 w p +
        2 * ∑ j ∈ Finset.range J, 2 ^ j * sgLoss (K / 2) ((K / 2 ^ j) • w) p) ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ fun p ↦ logisticLoss_nonneg _)
        (((integrable_sgLoss P 0 w).const_mul 4).add (hsumint.const_mul 2)) ?_
      filter_upwards [hPn] with p hp
      have h2 : -(p.2 * ⟪p.1, w⟫_ℝ) ≤ 2 ^ J := by
        have h3 := (abs_le.1 (abs_real_inner_le_norm (p.2 • p.1) w)).1
        rw [real_inner_smul_left] at h3
        have h4 := mul_le_mul_of_nonneg_right hp (norm_nonneg w)
        linarith
      have h5 := logisticLoss_le_dyadic hK0 J h2
      simp only [hscale]
      simpa [sgLoss] using h5
    refine h1.trans_eq ?_
    rw [integral_add ((integrable_sgLoss P 0 w).const_mul 4) (hsumint.const_mul 2),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
    simp only [integral_const_mul]
  -- the empirical risks
  have hemp₀ : (1 / n : ℝ) * ∑ i, sgLoss 0 w (S i) ≤ L := by
    rw [hL, empRisk]
    refine avg_le_avg fun i ↦ ?_
    rw [sgLoss, add_zero]
    exact sig_le_logisticLoss _
  have hemp₁ : ∑ j ∈ Finset.range J, 2 ^ j * ((1 / n : ℝ) *
      ∑ i, sgLoss (K / 2) ((K / 2 ^ j) • w) (S i)) ≤ 8 * L + 2 ^ J * (1 / n) := by
    calc _ = (1 / n : ℝ) * ∑ i, ∑ j ∈ Finset.range J,
          2 ^ j * sgLoss (K / 2) ((K / 2 ^ j) • w) (S i) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 / n : ℝ) * ∑ i, (8 * logisticLoss ((S i).2 * ⟪(S i).1, w⟫_ℝ) +
          2 ^ J * (1 / n)) := by
          refine avg_le_avg fun i ↦ ?_
          simp only [hscale]
          rw [← hexpK]
          exact dyadic_le_logisticLoss hK0 J
      _ = 8 * L + 2 ^ J * (1 / n) := by
          rw [Finset.sum_add_distrib, mul_add, avg_const hn0, ← Finset.mul_sum, hL, empRisk]
          ring
  have hterm (j : ℕ) : 2 ^ j * ∫ p, sgLoss (K / 2) ((K / 2 ^ j) • w) p ∂P ≤
      24 * (2 ^ j * ((1 / n : ℝ) * ∑ i, sgLoss (K / 2) ((K / 2 ^ j) • w) (S i))) +
        (4 * K ^ 2 * ‖w‖ ^ 2 / n * (1 / 2) ^ j + 8 * D / n * 2 ^ j) := by
    refine (mul_le_mul_of_nonneg_left (h₁ ((K / 2 ^ j) • w)) (by positivity)).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ K / 2 ^ j by positivity), one_div_pow]
    field_simp
  have hgeo : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
    have := (summable_geometric_two).sum_le_tsum (Finset.range J) fun j _ ↦ by positivity
    rwa [tsum_geometric_two] at this
  have hpop₁ : ∑ j ∈ Finset.range J, 2 ^ j * ∫ p, sgLoss (K / 2) ((K / 2 ^ j) • w) p ∂P ≤
      24 * (8 * L + 2 ^ J * (1 / n)) + (8 * K ^ 2 * ‖w‖ ^ 2 + 8 * D * 2 ^ J) / n := by
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_two_pow]
    have h1 := mul_le_mul_of_nonneg_left hgeo
      (show 0 ≤ 4 * K ^ 2 * ‖w‖ ^ 2 / n by positivity)
    have hD0 : 0 ≤ 8 * D / n := by
      have := log_two_gt_d9
      have : 0 ≤ D := by linarith
      positivity
    have h2 := mul_le_mul_of_nonneg_left (sub_le_self ((2 : ℝ) ^ J) zero_le_one) hD0
    have e : (8 * K ^ 2 * ‖w‖ ^ 2 + 8 * D * 2 ^ J) / n =
        4 * K ^ 2 * ‖w‖ ^ 2 / n * 2 + 8 * D / n * 2 ^ J := by ring
    rw [e]
    linarith
  have hT1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
  have hTW : (2 : ℝ) ^ J ≤ 4 * max 1 (‖w‖ ^ 2) :=
    (pow_le_pow_left₀ zero_le_two (by norm_num) J).trans hJ4
  have hfin := fast_arith hn (le_max_left 1 (‖w‖ ^ 2)) (le_max_right 1 (‖w‖ ^ 2)) hd.le hT1 hTW
    (empRisk_nonneg (x := fun i ↦ (S i).1) (y := fun i ↦ (S i).2) w)
  refine le_trans ?_ hfin
  have h2 := (h₀ w).trans (add_le_add_left (mul_le_mul_of_nonneg_left hemp₀ (by norm_num)) _)
  linarith

end LargeStepsizes
