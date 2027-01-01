import ShallowRelu.Convergence

/-! # Random initialization: Lemmas 5 and 6, Theorem 1 -/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace ShallowRelu

instance {p d : ℕ} {ν : Measure (ℝ × Vec d)} [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (initMeasure p ν) := by unfold initMeasure; infer_instance

theorem measurableSet_pattern {d : ℕ} (v : Vec d) (b : ℝ) :
    MeasurableSet {q : ℝ × Vec d | 0 < ⟪q.2, v⟫_ℝ ∧ 0 < q.1 * b} := by
  have h1 : MeasurableSet {q : ℝ × Vec d | 0 < ⟪q.2, v⟫_ℝ} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {q : ℝ × Vec d | 0 < q.1 * b} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

/-! ### Exponential moments -/

theorem exp_le_quadratic {s z : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hz : 0 ≤ z) :
    Real.exp (s * z) - 1 - s * z ≤ s ^ 2 * (Real.exp z - 1 - z) := by
  set f : ℝ → ℝ := fun z ↦ s ^ 2 * (Real.exp z - 1 - z) - (Real.exp (s * z) - 1 - s * z)
  have hd : ∀ z, HasDerivAt f (s ^ 2 * (Real.exp z - 1) - (Real.exp (s * z) * s - s)) z := by
    intro z
    have h1 := (((Real.hasDerivAt_exp z).sub_const 1).fun_sub (hasDerivAt_id z)).const_mul (s ^ 2)
    have h2 : HasDerivAt (fun z ↦ s * z) s z := by simpa using (hasDerivAt_id z).const_mul s
    exact h1.fun_sub ((h2.exp.sub_const 1).fun_sub h2)
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt) fun z _ ↦ ?_
    rw [(hd z).deriv]
    have hconv := convexOn_exp.2 (mem_univ z) (mem_univ 0) hs (by linarith : 0 ≤ 1 - s) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    nlinarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz
  simp only [f] at this
  norm_num at this
  linarith

theorem exp_sub_le_abs (u : ℝ) : Real.exp u - 1 - u ≤ Real.exp |u| - 1 - |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    have h1 := Real.self_le_sinh_iff.2 (neg_nonneg.2 h)
    rw [Real.sinh_eq, neg_neg] at h1
    linarith

section Chernoff
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {p : ℕ}

theorem chernoff_pi {g : E → ℝ} (hi : Integrable (fun q ↦ Real.exp (g q)) ν) {M : ℝ}
    (hM : ∫ q, Real.exp (g q) ∂ν ≤ M) (c : ℝ) :
    (Measure.pi fun _ : Fin p ↦ ν) {θ | c ≤ ∑ j, g (θ j)} ≤
      ENNReal.ofReal (Real.exp (-c) * M ^ p) := by
  have h1 : Integrable (fun θ : Fin p → E ↦ ∏ j, Real.exp (g (θ j))) (Measure.pi fun _ ↦ ν) :=
    Integrable.fintype_prod (f := fun _ q ↦ Real.exp (g q)) fun _ ↦ hi
  have h2 : ∫ θ : Fin p → E, ∏ j, Real.exp (g (θ j)) ∂(Measure.pi fun _ ↦ ν) ≤ M ^ p := by
    rw [integral_fintype_prod_eq_pow (fun q ↦ Real.exp (g q)), Fintype.card_fin]
    gcongr
  have h3 := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun θ ↦ (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos (g (θ j))).le)) h1
    (Real.exp c)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi fun _ : Fin p ↦ ν) _)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [← Real.exp_sum, Real.exp_le_exp] at h3
  simp_rw [← Real.exp_sum] at h2
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos c), mul_comm]
  exact h3.trans h2

/-- Moment generating function of a centered variable with `𝔼 e^{|f|/κ} ≤ 2`. -/
theorem mgf_le_of_exp {f : E → ℝ} (hf : Measurable f) {κ : ℝ} (hκ : 0 < κ)
    (hi : Integrable (fun q ↦ Real.exp (|f q| / κ)) ν) (h2 : ∫ q, Real.exp (|f q| / κ) ∂ν ≤ 2)
    (h0 : ∫ q, f q ∂ν = 0) {lam : ℝ} (hl : |lam| * κ ≤ 1) :
    Integrable (fun q ↦ Real.exp (lam * f q)) ν ∧
      ∫ q, Real.exp (lam * f q) ∂ν ≤ Real.exp ((lam * κ) ^ 2) := by
  have hb : ∀ q, |lam * f q| = (|lam| * κ) * (|f q| / κ) := fun q ↦ by
    rw [abs_mul]; field_simp
  have hint : Integrable (fun q ↦ Real.exp (lam * f q)) ν := by
    refine hi.mono' (by fun_prop) (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    apply Real.exp_le_exp.2
    refine (le_abs_self _).trans ((hb q).le.trans ?_)
    exact mul_le_of_le_one_left (by positivity) hl
  have hfi : Integrable f ν := by
    refine (hi.const_mul κ).mono' hf.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    have := Real.add_one_le_exp (|f q| / κ)
    calc |f q| = κ * (|f q| / κ) := by field_simp
      _ ≤ _ := by gcongr; linarith
  refine ⟨hint, ?_⟩
  have hpt : ∀ q, Real.exp (lam * f q) ≤
      1 + lam * f q + (lam * κ) ^ 2 * (Real.exp (|f q| / κ) - 1) := by
    intro q
    have h1 := exp_sub_le_abs (lam * f q)
    have h3 := exp_le_quadratic (by positivity) hl (by positivity : 0 ≤ |f q| / κ)
    rw [← hb] at h3
    have h4 : (|lam| * κ) ^ 2 = (lam * κ) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
    rw [h4] at h3
    have h5 : 0 ≤ (lam * κ) ^ 2 * (|f q| / κ) := by positivity
    nlinarith
  calc ∫ q, Real.exp (lam * f q) ∂ν
      ≤ ∫ q, (1 + lam * f q + (lam * κ) ^ 2 * (Real.exp (|f q| / κ) - 1)) ∂ν := by
        refine integral_mono hint ?_ hpt
        exact ((integrable_const _).add (hfi.const_mul _)).add
          ((hi.sub (integrable_const _)).const_mul _)
    _ = 1 + (lam * κ) ^ 2 * (∫ q, Real.exp (|f q| / κ) ∂ν - 1) := by
        have i1 : Integrable (fun q ↦ lam * f q) ν := hfi.const_mul _
        have i2 : Integrable (fun q ↦ 1 + lam * f q) ν := (integrable_const _).add i1
        have i3 : Integrable (fun q ↦ (lam * κ) ^ 2 * (Real.exp (|f q| / κ) - 1)) ν :=
          (hi.sub (integrable_const _)).const_mul _
        rw [integral_add i2 i3, integral_add (integrable_const _) i1, integral_const_mul,
          integral_const_mul, h0, integral_sub hi (integrable_const _)]
        simp
    _ ≤ 1 + (lam * κ) ^ 2 := by nlinarith [sq_nonneg (lam * κ)]
    _ ≤ _ := by linarith [Real.add_one_le_exp ((lam * κ) ^ 2)]

/-- Bernstein's inequality for a mean of independent centered sub-exponential variables. -/
theorem bernstein {f : E → ℝ} (hf : Measurable f) {κ : ℝ} (hκ : 0 < κ)
    (hi : Integrable (fun q ↦ Real.exp (|f q| / κ)) ν) (h2 : ∫ q, Real.exp (|f q| / κ) ∂ν ≤ 2)
    (h0 : ∫ q, f q ∂ν = 0) {t A : ℝ} (ht : 0 < t)
    (hA : A * max ((2 * κ / t) ^ 2) (2 * κ / t) ≤ p) (hA0 : 0 ≤ A) :
    (Measure.pi fun _ : Fin p ↦ ν) {θ | t * p ≤ |∑ j, f (θ j)|} ≤
      ENNReal.ofReal (2 * Real.exp (-A)) := by
  -- the optimal parameter
  set lam := min (1 / κ) (t / (2 * κ ^ 2)) with hlam
  have hl0 : 0 < lam := by positivity
  have hl1 : lam * κ ≤ 1 := by
    calc lam * κ ≤ 1 / κ * κ := by gcongr; exact min_le_left _ _
      _ = 1 := by field_simp
  have hexp : p * (lam * κ) ^ 2 - lam * (t * p) ≤ -A := by
    have hp : (0 : ℝ) ≤ p := p.cast_nonneg
    rcases le_total (1 / κ) (t / (2 * κ ^ 2)) with hc | hc
    · have h3 : lam * κ = 1 := by rw [hlam, min_eq_left hc]; field_simp
      have h4 : 2 * κ ≤ t := by
        rw [div_le_div_iff₀ hκ (by positivity)] at hc; nlinarith
      have h5 : A * (2 * κ / t) ≤ p := (mul_le_mul_of_nonneg_left (le_max_right _ _) hA0).trans hA
      have h6 : lam = 1 / κ := by rw [hlam, min_eq_left hc]
      rw [h3, h6]
      have h7 : A ≤ p * (t / (2 * κ)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        rw [mul_div_assoc', div_le_iff₀ ht] at h5
        linarith
      have h8 : 1 ≤ t / (2 * κ) := (one_le_div (by positivity)).2 h4
      have h9 : 1 / κ * (t * p) = 2 * (p * (t / (2 * κ))) := by field_simp
      rw [h9]
      nlinarith
    · have h6 : lam = t / (2 * κ ^ 2) := by rw [hlam, min_eq_right hc]
      have h5 : A * (2 * κ / t) ^ 2 ≤ p :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hA0).trans hA
      have h7 : A ≤ p * (t / (2 * κ)) ^ 2 := by
        rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at h5
        rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith
      have h8 : p * (lam * κ) ^ 2 - lam * (t * p) = -(p * (t / (2 * κ)) ^ 2) := by
        rw [h6]; field_simp; ring
      linarith
  have side : ∀ l : ℝ, |l| = lam → (Measure.pi fun _ : Fin p ↦ ν)
      {θ | lam * (t * p) ≤ ∑ j, l * f (θ j)} ≤ ENNReal.ofReal (Real.exp (-A)) := by
    intro l hl
    obtain ⟨h3, h4⟩ := mgf_le_of_exp hf hκ hi h2 h0 (lam := l) (by rwa [hl])
    refine (chernoff_pi h3 h4 _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (l * κ) ^ 2 = (lam * κ) ^ 2 := by rw [mul_pow, ← sq_abs l, hl, mul_pow]
    rw [this]; linarith
  have hsub : {θ : Fin p → E | t * p ≤ |∑ j, f (θ j)|} ⊆
      {θ | lam * (t * p) ≤ ∑ j, lam * f (θ j)} ∪ {θ | lam * (t * p) ≤ ∑ j, (-lam) * f (θ j)} := by
    intro θ hθ
    simp only [mem_ofPred_eq, mem_union, ← Finset.mul_sum] at hθ ⊢
    rcases le_abs.1 hθ with h | h
    · left; gcongr
    · right; rw [neg_mul, ← mul_neg]; gcongr
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add (side _ (abs_of_pos hl0)) (side _ (by rw [abs_neg, abs_of_pos hl0]))

end Chernoff

/-! ### One neuron -/

variable {n p d : ℕ} {ν : Measure (ℝ × Vec d)} {K : ℝ}

namespace IsInitLaw
variable (h : IsInitLaw ν K)
include h

theorem exp_int : Integrable (fun q ↦ Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2)) ν ∧
    ∫ q, Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2) ∂ν ≤ 2 := by
  have hm : AEStronglyMeasurable (fun q : ℝ × Vec d ↦ Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2)) ν := by
    fun_prop
  have hnn : 0 ≤ᵐ[ν] fun q : ℝ × Vec d ↦ Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2) :=
    Eventually.of_forall fun q ↦ (Real.exp_pos _).le
  constructor
  · refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact h.subgaussian.trans_lt (by norm_num)
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using h.subgaussian)

/-- Rotation invariance: only the norm of the input matters. -/
theorem measure_eq_of_norm_eq {v v' : Vec d} (hv : ‖v‖ = ‖v'‖) {S : Set (ℝ × ℝ × ℝ)}
    (hS : MeasurableSet S) :
    ν {q | (q.1, ⟪q.2, v⟫_ℝ, ‖q.2‖) ∈ S} = ν {q | (q.1, ⟪q.2, v'⟫_ℝ, ‖q.2‖) ∈ S} := by
  set O := (ℝ ∙ (v - v'))ᗮ.reflection
  have hO : O v = v' := Submodule.reflection_sub hv
  have hm : Measurable fun q : ℝ × Vec d ↦ (q.1, ⟪q.2, v'⟫_ℝ, ‖q.2‖) := by fun_prop
  conv_rhs => rw [← h.rotation O]
  have hm' : MeasurableSet {q : ℝ × Vec d | (q.1, ⟪q.2, v'⟫_ℝ, ‖q.2‖) ∈ S} := hm hS
  rw [Measure.map_apply (by fun_prop) hm']
  congr 1
  ext q
  simp only [mem_ofPred_eq, mem_preimage, ← hO, O.inner_map_map, O.norm_map]

/-- A rotation invariant law without mass at `0` does not charge hyperplanes: on the moment curve
`(1, k, k², …)`, a nonzero vector is orthogonal to at most `d` points. -/
theorem hyperplane_null {v : Vec d} (hv : v ≠ 0) : ν {q | ⟪q.2, v⟫_ℝ = 0} = 0 := by
  have := h.prob
  set u : ℕ → Vec d := fun k ↦ WithLp.toLp 2 fun i ↦ (k : ℝ) ^ (i : ℕ)
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd (Subsingleton.elim v 0) hv
    · exact hd
  have hu : ∀ k, u k ≠ 0 := by
    intro k hk
    have := congrArg (fun z : Vec d ↦ z ⟨0, hd⟩) hk
    simp [u] at this
  set E : ℕ → Set (ℝ × Vec d) := fun k ↦ {q | ⟪q.2, u k⟫_ℝ = 0 ∧ ‖q.2‖ ≠ 0}
  have hEm : ∀ k, MeasurableSet (E k) := fun k ↦
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  have hS : MeasurableSet {z : ℝ × ℝ × ℝ | z.2.1 = 0 ∧ z.2.2 ≠ 0} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  have hEv : ∀ k, ν (E k) = ν {q | ⟪q.2, v⟫_ℝ = 0 ∧ ‖q.2‖ ≠ 0} := by
    intro k
    set c := ‖v‖ / ‖u k‖
    have hc : c ≠ 0 := div_ne_zero (norm_ne_zero_iff.2 hv) (norm_ne_zero_iff.2 (hu k))
    have h1 : ‖c • u k‖ = ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hu k))
    have h2 := h.measure_eq_of_norm_eq h1 hS
    simp only [mem_ofPred_eq] at h2
    rw [← h2]
    congr 1; ext q
    simp [E, inner_smul_right, hc]
  have hcard : ∀ N : ℕ, ∀ q : ℝ × Vec d, ∑ k ∈ Finset.range N, (E k).indicator (1 : ℝ × Vec d → ℝ≥0∞) q ≤ d := by
    intro N q
    classical
    simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
    norm_cast
    rcases eq_or_ne q.2 0 with h0 | h0
    · simp [E, h0]
    set P : Polynomial ℝ := ∑ i : Fin d, Polynomial.monomial (i : ℕ) (q.2 i)
    have hP : P ≠ 0 := by
      intro hP
      apply h0
      ext i
      have := congrArg (fun R : Polynomial ℝ ↦ R.coeff (i : ℕ)) hP
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Fin.val_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left, Polynomial.coeff_zero] at this
      exact this
    have hdeg : P.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_monomial_le _).trans i.2.le
    refine le_trans ?_ ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))
    refine Finset.card_le_card_of_injOn (fun k : ℕ ↦ (k : ℝ)) ?_ (Nat.cast_injective.injOn)
    intro k hk
    simp only [Finset.coe_filter, mem_ofPred_eq, E] at hk
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    rw [← hk.2.1]
    simp [P, u, Polynomial.eval_finsetSum, PiLp.inner_apply, mul_comm]
  have hzero : ν {q | ⟪q.2, v⟫_ℝ = 0 ∧ ‖q.2‖ ≠ 0} = 0 := by
    by_contra hne
    have hb : ∀ N : ℕ, (N : ℝ≥0∞) * ν {q | ⟪q.2, v⟫_ℝ = 0 ∧ ‖q.2‖ ≠ 0} ≤ d := by
      intro N
      calc _ = ∑ k ∈ Finset.range N, ν (E k) := by simp [hEv]
        _ = ∫⁻ q, ∑ k ∈ Finset.range N, (E k).indicator 1 q ∂ν := by
            rw [lintegral_finsetSum _ fun k _ ↦ measurable_one.indicator (hEm k)]
            simp [lintegral_indicator_one (hEm _)]
        _ ≤ ∫⁻ _, d ∂ν := lintegral_mono (hcard N)
        _ = d := by simp
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hne (ENNReal.natCast_ne_top d)
    exact absurd (hb N) (not_le.2 hN)
  refine measure_mono_null (fun q hq ↦ ?_) (measure_union_null hzero (ae_iff.1 h.snd_ne))
  by_cases h0 : q.2 = 0
  · right; simpa using h0
  · left; exact ⟨hq, norm_ne_zero_iff.2 h0⟩

theorem half {v : Vec d} (hv : v ≠ 0) : ν {q | 0 < ⟪q.2, v⟫_ℝ} = 1 / 2 := by
  have := h.prob
  have hS : MeasurableSet {z : ℝ × ℝ × ℝ | 0 < z.2.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h1 := h.measure_eq_of_norm_eq (norm_neg v) hS
  simp only [mem_ofPred_eq, inner_neg_right, Left.neg_pos_iff] at h1
  have m1 : MeasurableSet {q : ℝ × Vec d | 0 < ⟪q.2, v⟫_ℝ} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have m2 : MeasurableSet {q : ℝ × Vec d | ⟪q.2, v⟫_ℝ < 0} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h2 : ν ({q | 0 < ⟪q.2, v⟫_ℝ} ∪ {q | ⟪q.2, v⟫_ℝ < 0}) = 1 := by
    rw [prob_compl_eq_zero_iff (m1.union m2) |>.symm]
    refine measure_mono_null (fun q hq ↦ ?_) (h.hyperplane_null hv)
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt] at hq ⊢
    exact le_antisymm hq.1 hq.2
  rw [measure_union (disjoint_left.2 fun q h3 h4 ↦ by
    simp only [mem_ofPred_eq] at h3 h4; linarith) m2, h1, ← two_mul] at h2
  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  exact h2

theorem quarter {v : Vec d} (hv : v ≠ 0) {b : ℝ} (hb : b ≠ 0) :
    ν {q | 0 < ⟪q.2, v⟫_ℝ ∧ 0 < q.1 * b} = 1 / 4 := by
  have := h.prob
  have m1 : MeasurableSet {q : ℝ × Vec d | 0 < ⟪q.2, v⟫_ℝ ∧ 0 < q.1 * b} :=
    measurableSet_pattern v b
  have m2 : MeasurableSet {q : ℝ × Vec d | 0 < ⟪q.2, v⟫_ℝ ∧ q.1 * b < 0} := by
    simpa only [mul_neg, Left.neg_pos_iff] using measurableSet_pattern v (-b)
  have h1 : ν {q | 0 < ⟪q.2, v⟫_ℝ ∧ 0 < q.1 * b} = ν {q | 0 < ⟪q.2, v⟫_ℝ ∧ q.1 * b < 0} := by
    conv_lhs => rw [← h.sign_symm]
    rw [Measure.map_apply (by fun_prop) m1]
    congr 1; ext q; simp
  have h2 : ν ({q | 0 < ⟪q.2, v⟫_ℝ ∧ 0 < q.1 * b} ∪ {q | 0 < ⟪q.2, v⟫_ℝ ∧ q.1 * b < 0}) = 1 / 2 := by
    rw [← h.half hv]
    apply measure_congr
    filter_upwards [h.fst_ne] with q hq
    change (_ ∧ _) ∨ (_ ∧ _) ↔ _
    rw [← and_or_left]
    exact and_iff_left ((mul_ne_zero hq hb).lt_or_gt.symm)
  rw [measure_union (disjoint_left.2 fun q h3 h4 ↦ by
    simp only [mem_ofPred_eq] at h3 h4; linarith [h3.2, h4.2]) m2, ← h1, ← two_mul] at h2
  have h3 : ν {q | 0 < ⟪q.2, v⟫_ℝ ∧ 0 < q.1 * b} = 1 / 2 / 2 := by
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]; exact h2
  rw [h3, div_eq_mul_inv, div_eq_mul_inv, one_mul, one_div, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- `f(a, w) = a ⟨w, v⟩₊` is centered and sub-exponential. -/
theorem activation {v : Vec d} {Cx : ℝ} (hCx : 0 < Cx) (hv : ‖v‖ ≤ Cx) :
    Integrable (fun q ↦ Real.exp (|q.1 * relu ⟪q.2, v⟫_ℝ| / (K ^ 2 * Cx / 2))) ν ∧
    ∫ q, Real.exp (|q.1 * relu ⟪q.2, v⟫_ℝ| / (K ^ 2 * Cx / 2)) ∂ν ≤ 2 ∧
    ∫ q, q.1 * relu ⟪q.2, v⟫_ℝ ∂ν = 0 := by
  have hr := relu_continuous.measurable
  have hK := h.K_pos
  have hpt : ∀ q : ℝ × Vec d, Real.exp (|q.1 * relu ⟪q.2, v⟫_ℝ| / (K ^ 2 * Cx / 2)) ≤
      Real.exp ((q.1 ^ 2 + ‖q.2‖ ^ 2) / K ^ 2) := by
    intro q
    apply Real.exp_le_exp.2
    have h1 : |q.1 * relu ⟪q.2, v⟫_ℝ| ≤ |q.1| * (‖q.2‖ * Cx) := by
      rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
      gcongr
      exact (relu_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (by gcongr))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : |q.1| * ‖q.2‖ ≤ (q.1 ^ 2 + ‖q.2‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (|q.1| - ‖q.2‖), sq_abs q.1]
    calc _ ≤ |q.1| * (‖q.2‖ * Cx) * K ^ 2 := by gcongr
      _ = |q.1| * ‖q.2‖ * (Cx * K ^ 2) := by ring
      _ ≤ (q.1 ^ 2 + ‖q.2‖ ^ 2) / 2 * (Cx * K ^ 2) := by gcongr
      _ = _ := by ring
  have hi : Integrable (fun q ↦ Real.exp (|q.1 * relu ⟪q.2, v⟫_ℝ| / (K ^ 2 * Cx / 2))) ν := by
    refine h.exp_int.1.mono' (by fun_prop) (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]; exact hpt q
  refine ⟨hi, (integral_mono hi h.exp_int.1 hpt).trans h.exp_int.2, ?_⟩
  have h1 : ∫ q, q.1 * relu ⟪q.2, v⟫_ℝ ∂ν = -∫ q, q.1 * relu ⟪q.2, v⟫_ℝ ∂ν := by
    conv_lhs => rw [← h.sign_symm]
    rw [integral_map (by fun_prop) (by fun_prop), ← integral_neg]
    simp
  linarith

end IsInitLaw

/-! ### Lemma 6 -/

theorem lemma6 : Lemma6 := by
  intro n p d ν K h x y Cx Cy ε hn hε hCx hCy hx hy hp
  have := h.prob
  have hK := h.K_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (2 * n / ε) 1 with hbig | hbig
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_one hε] at hbig
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set A := Real.log (2 * n / ε)
  have hA : 0 < A := Real.log_pos hbig
  have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  have hsub : {θ : Params p d | ¬ loss x y θ ≤ 2 * Cy ^ 2} ⊆
      ⋃ i, {θ | Cy * p ≤ |∑ j, (θ j).1 * relu ⟪(θ j).2, x i⟫_ℝ|} := by
    intro θ hθ
    by_contra hno
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hno
    apply hθ
    have h1 : ∀ i, residual x y θ i ^ 2 ≤ 4 * Cy ^ 2 := by
      intro i
      have h2 : |network θ (x i)| ≤ Cy := by
        rw [network, abs_mul, abs_of_nonneg (by positivity), one_div, ← div_eq_inv_mul,
          div_le_iff₀ hp0]
        exact (hno i).le
      have h3 : |residual x y θ i| ≤ 2 * Cy := by
        rw [residual]; exact (abs_sub _ _).trans (by linarith [hy i])
      have := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
      linarith
    have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
    rw [sum_residual_sq] at h4
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    nlinarith
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  have h1 : ∀ i, initMeasure p ν {θ | Cy * p ≤ |∑ j, (θ j).1 * relu ⟪(θ j).2, x i⟫_ℝ|} ≤
      ENNReal.ofReal (ε / n) := by
    intro i
    obtain ⟨h2, h3, h4⟩ := h.activation hCx (hx i)
    have hr := relu_continuous.measurable
    refine (bernstein (by fun_prop) (by positivity) h2 h3 h4 hCy (A := A) ?_ hA.le).trans ?_
    · convert! hp using 3 <;> field_simp
    · apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      apply le_of_eq; field_simp
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  apply le_of_eq; congr 1; field_simp

/-! ### Lemma 5 -/

theorem lemma5_sufficient (h : IsInitLaw ν K) {x : Fin n → Vec d} {y : Fin n → ℝ} {ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hp : 4 * Real.log (n / ε) ≤ p) :
    initMeasure p ν {θ | ¬ WellInitialized x y θ} ≤ ENNReal.ofReal ε := by
  have := h.prob
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {θ : Params p d | ¬ WellInitialized x y θ} ⊆
      ⋃ i, univ.pi fun _ : Fin p ↦ {q | 0 < ⟪q.2, x i⟫_ℝ ∧ 0 < q.1 * y i}ᶜ := by
    intro θ hθ
    simp only [WellInitialized, mem_ofPred_eq, not_forall, not_exists] at hθ
    obtain ⟨i, hi⟩ := hθ
    exact mem_iUnion.2 ⟨i, fun j _ ↦ hi j⟩
  have h1 : ∀ i, ν {q | 0 < ⟪q.2, x i⟫_ℝ ∧ 0 < q.1 * y i}ᶜ = ENNReal.ofReal (3 / 4) := by
    intro i
    rw [prob_compl_eq_one_sub (measurableSet_pattern _ _), h.quarter (hx i) (hy i)]
    rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  simp_rw [initMeasure, Measure.pi_pi, h1, Finset.prod_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have h2 : (3 / 4 : ℝ) ^ p ≤ ε / n := by
    have h3 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4) : ℝ); linarith
    calc (3 / 4 : ℝ) ^ p ≤ Real.exp (-(1 / 4)) ^ p := by gcongr
      _ = Real.exp (-(p / 4)) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-Real.log (n / ε)) := by gcongr; linarith
      _ = ε / n := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc (n : ℝ) * (3 / 4) ^ p ≤ n * (ε / n) := by gcongr
    _ = ε := by field_simp

/-- For orthogonal inputs the activation patterns of different examples are independent: the
probability that every example has an active neuron is at most `(1 - 2⁻ᵖ)ⁿ`. -/
theorem measure_all_active (h : IsInitLaw ν K) {x : Fin n → Vec d} (hx : ∀ i, x i ≠ 0)
    (ho : OrthogonalInputs x) (S : Finset (Fin n)) :
    (initMeasure p ν).real {θ | ∀ i ∈ S, ∃ j, 0 < ⟪(θ j).2, x i⟫_ℝ} ≤
      (1 - (1 / 2) ^ p) ^ S.card := by
  classical
  have := h.prob
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    set A : Set (Params p d) := {θ | ∀ k ∈ S, ∃ j, 0 < ⟪(θ j).2, x k⟫_ℝ}
    set R := (ℝ ∙ x i)ᗮ.reflection with hR
    have hRi : ∀ w, ⟪R w, x i⟫_ℝ = -⟪w, x i⟫_ℝ := by
      intro w
      have e : R (x i) = -x i := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
      have := R.inner_map_map w (x i)
      rw [e, inner_neg_right] at this; linarith
    have hRk : ∀ w, ∀ k ∈ S, ⟪R w, x k⟫_ℝ = ⟪w, x k⟫_ℝ := by
      intro w k hk
      have hne : i ≠ k := fun h ↦ hi (h ▸ hk)
      have e : R (x k) = x k := Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (ho hne))
      have := R.inner_map_map w (x k)
      rwa [e] at this
    -- flip the sign of example `i` for the neurons of `F`
    set Φ : Finset (Fin p) → Params p d → Params p d := fun F θ j ↦
      if j ∈ F then ((θ j).1, R (θ j).2) else θ j
    have hΦ : ∀ F, MeasurePreserving (Φ F) (initMeasure p ν) (initMeasure p ν) := by
      intro F
      have := measurePreserving_pi (fun _ : Fin p ↦ ν) (fun _ ↦ ν)
        (f := fun j q ↦ if j ∈ F then (q.1, R q.2) else q) (fun j ↦ by
          by_cases hj : j ∈ F
          · simp only [hj, ite_true]; exact ⟨by fun_prop, h.rotation R⟩
          · simp only [hj, ite_false]; exact MeasurePreserving.id ν)
      exact this
    set B : Finset (Fin p) → Set (Params p d) := fun F ↦
      A ∩ {θ | ∀ j, 0 < ⟪(θ j).2, x i⟫_ℝ ↔ j ∈ F}
    have hAm : MeasurableSet A := by
      have : A = ⋂ k ∈ S, ⋃ j, {θ : Params p d | 0 < ⟪(θ j).2, x k⟫_ℝ} := by ext; simp [A]
      rw [this]
      exact Finset.measurableSet_biInter _ fun k _ ↦ MeasurableSet.iUnion fun j ↦
        measurableSet_lt (by fun_prop) (by fun_prop)
    have hBm : ∀ F, MeasurableSet (B F) := by
      intro F
      refine hAm.inter ?_
      have : {θ : Params p d | ∀ j, 0 < ⟪(θ j).2, x i⟫_ℝ ↔ j ∈ F} =
          ⋂ j, {θ | 0 < ⟪(θ j).2, x i⟫_ℝ ↔ j ∈ F} := by ext; simp
      rw [this]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hm : MeasurableSet {θ : Params p d | 0 < ⟪(θ j).2, x i⟫_ℝ} :=
        measurableSet_lt (by fun_prop) (by fun_prop)
      by_cases hj : j ∈ F
      · simpa [hj] using hm
      · simpa [hj, compl_ofPred] using hm.compl
    have hnull : ∀ᵐ θ ∂(initMeasure p ν), ∀ j, ⟪(θ j).2, x i⟫_ℝ ≠ 0 := by
      refine ae_all_iff.2 fun j ↦ ?_
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin p ↦ ν) j).ae
        (show ∀ᵐ q ∂ν, ⟪q.2, x i⟫_ℝ ≠ 0 from
          ae_iff.2 (by simpa using h.hyperplane_null (hx i)))
    have hBeq : ∀ F, (initMeasure p ν).real (B F) = (initMeasure p ν).real (B ∅) := by
      intro F
      rw [measureReal_def, measureReal_def, ← (hΦ F).measure_preimage (hBm F).nullMeasurableSet]
      congr 1
      apply measure_congr
      filter_upwards [hnull] with θ hθ
      change Φ F θ ∈ B F ↔ θ ∈ B ∅
      have hA' : Φ F θ ∈ A ↔ θ ∈ A := by
        simp only [A, mem_ofPred_eq, Φ]
        refine forall₂_congr fun k hk ↦ exists_congr fun j ↦ ?_
        split_ifs
        · simp [hRk _ k hk]
        · rfl
      refine and_congr hA' (forall_congr' fun j ↦ ?_)
      simp only [Φ]
      split_ifs with hj
      · simp only [hRi, hj, iff_true, Finset.notMem_empty, iff_false, not_lt]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith [h.lt_of_ne (hθ j)]⟩
      · simp [hj]
    have hAsum : (initMeasure p ν).real A = 2 ^ p * (initMeasure p ν).real (B ∅) := by
      have hU : A = ⋃ F ∈ (Finset.univ : Finset (Finset (Fin p))), B F := by
        ext θ
        simp only [B, mem_iUnion, mem_inter_iff, mem_ofPred_eq, Finset.mem_univ, exists_prop,
          true_and, exists_and_left]
        exact ⟨fun h ↦ ⟨h, Finset.univ.filter fun j ↦ 0 < ⟪(θ j).2, x i⟫_ℝ, by simp⟩, fun h ↦ h.1⟩
      have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset (Fin p)))) B := by
        intro F _ G _ hFG
        refine disjoint_left.2 fun θ h1 h2 ↦ hFG ?_
        ext j; rw [← h1.2 j, h2.2 j]
      conv_lhs => rw [hU]
      rw [measureReal_biUnion_finset hdis fun F _ ↦ hBm F]
      simp [hBeq]
    have hsub : {θ : Params p d | ∀ k ∈ insert i S, ∃ j, 0 < ⟪(θ j).2, x k⟫_ℝ} ⊆ A \ B ∅ := by
      intro θ hθ
      refine ⟨fun k hk ↦ hθ k (Finset.mem_insert_of_mem hk), fun hB ↦ ?_⟩
      obtain ⟨j, hj⟩ := hθ i (Finset.mem_insert_self _ _)
      simpa using (hB.2 j).1 hj
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_sdiff inter_subset_left (hBm ∅), Finset.card_insert_of_notMem hi, pow_succ]
    have h2 : (initMeasure p ν).real (B ∅) = (1 / 2) ^ p * (initMeasure p ν).real A := by
      rw [hAsum, ← mul_assoc, ← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [h2]
    nlinarith

theorem lemma5 : Lemma5 := by
  intro n p d ν K h x y ε hn hε hx hy
  refine ⟨lemma5_sufficient h hn hε hx hy, fun ho hε2 hp ↦ ?_⟩
  have := h.prob
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := measure_all_active (p := p) h hx ho Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top (initMeasure p ν) _)]
  apply ENNReal.ofReal_le_ofReal
  have hsub : {θ : Params p d | WellInitialized x y θ} ⊆
      {θ | ∀ i ∈ Finset.univ, ∃ j, 0 < ⟪(θ j).2, x i⟫_ℝ} :=
    fun θ hθ i _ ↦ (hθ i).imp fun j hj ↦ hj.1
  refine (measureReal_mono hsub).trans (h1.trans ?_)
  have h2 : 2 * ε / n ≤ (1 / 2 : ℝ) ^ p := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : (p + 1) * Real.log 2 ≤ Real.log (n / ε) := by
      rw [← le_div_iff₀ hl2]; linarith
    have h4 : (2 : ℝ) ^ (p + 1) ≤ n / ε := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
      push_cast; exact h3
    rw [one_div, inv_pow, div_le_iff₀ hn', ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hε, pow_succ] at h4
    linarith
  have h5 : 1 - (1 / 2 : ℝ) ^ p ≤ Real.exp (-(2 * ε / n)) := by
    have := Real.add_one_le_exp (-(2 * ε / n)); linarith
  have h6 : 0 ≤ 1 - (1 / 2 : ℝ) ^ p := by
    have : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  calc (1 - (1 / 2 : ℝ) ^ p) ^ n ≤ Real.exp (-(2 * ε / n)) ^ n := by gcongr
    _ = Real.exp (-(2 * ε)) := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
    _ ≤ 1 - ε := by
        have h7 := convexOn_exp.2 (mem_univ (-1 : ℝ)) (mem_univ 0) (by linarith : 0 ≤ 2 * ε)
          (by linarith : 0 ≤ 1 - 2 * ε) (by ring)
        simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.exp_zero] at h7
        have h8 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        nlinarith

/-! ### Theorem 1 -/

theorem ae_init {ν : Measure (ℝ × Vec d)} [IsProbabilityMeasure ν] {P : ℝ × Vec d → Prop}
    (hP : ∀ᵐ q ∂ν, P q) : initMeasure p ν {θ | ¬ ∀ j, P (θ j)} = 0 := by
  have : ∀ᵐ θ ∂(initMeasure p ν), ∀ j, P (θ j) := ae_all_iff.2 fun j ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin p ↦ ν) j).ae hP
  exact ae_iff.1 this

/-- With enough neurons, the initialization is good for given data. -/
theorem init_good (h : IsInitLaw ν K) {x : Fin n → Vec d} {y : Fin n → ℝ} {cx Cx cy Cy ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hd : DataBounds x y cx Cx cy Cy)
    (hp : 4 * Real.log (4 * n / ε) * (1 + (K ^ 2 / 2 * (Cx / Cy)) ^ 2) ≤ p) :
    initMeasure p ν {θ | ¬ (WellInitialized x y θ ∧ loss x y θ ≤ 2 * Cy ^ 2)} ≤
      ENNReal.ofReal ε := by
  have := h.prob
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have i₀ : Fin n := ⟨0, hn⟩
  have hK := h.K_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCx : 0 < Cx := hd.cx_pos.trans_le ((hd.le_norm i₀).trans (hd.norm_le i₀))
  have hCy : 0 < Cy := hd.cy_pos.trans_le ((hd.le_abs i₀).trans (hd.abs_le i₀))
  rcases le_or_gt (4 * n / ε) 1 with hbig | hbig
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_one hε] at hbig
    linarith
  set A := Real.log (4 * n / ε)
  have hA : 0 < A := Real.log_pos hbig
  set ρ := K ^ 2 / 2 * (Cx / Cy)
  have hρ : 0 < ρ := by positivity
  have hp0 : 0 < p := by
    have : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
    exact_mod_cast this
  have h5 := lemma5_sufficient (p := p) h hn (half_pos hε) (x := x) (y := y)
    (fun i hi ↦ by have := hd.le_norm i; rw [hi, norm_zero] at this; linarith [hd.cx_pos])
    (fun i hi ↦ by have := hd.le_abs i; rw [hi, abs_zero] at this; linarith [hd.cy_pos]) (by
      have h1 : Real.log (n / (ε / 2)) ≤ A := by
        apply Real.log_le_log (by positivity)
        rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hε.le
      nlinarith [mul_nonneg hA.le (sq_nonneg ρ)])
  have h6 := lemma6 n p d ν K h x y Cx Cy (ε / 2) hn (half_pos hε) hCx hCy hd.norm_le hd.abs_le (by
    have h1 : 2 * n / (ε / 2) = 4 * n / ε := by field_simp; norm_num
    have h2 : K ^ 2 * (Cx / Cy) = 2 * ρ := by simp only [ρ]; ring
    rw [h1, h2]
    refine le_trans ?_ hp
    have h3 : max ((2 * ρ) ^ 2) (2 * ρ) ≤ 4 * (1 + ρ ^ 2) :=
      max_le (by nlinarith) (by nlinarith [sq_nonneg (ρ - 1)])
    calc A * max ((2 * ρ) ^ 2) (2 * ρ) ≤ A * (4 * (1 + ρ ^ 2)) := by gcongr
      _ = _ := by ring)
  have hsub : {θ : Params p d | ¬ (WellInitialized x y θ ∧ loss x y θ ≤ 2 * Cy ^ 2)} ⊆
      {θ | ¬ WellInitialized x y θ} ∪ {θ | ¬ loss x y θ ≤ 2 * Cy ^ 2} :=
    fun θ hθ ↦ not_and_or.1 hθ
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h5 h6).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem theorem1 : Theorem1 := by
  intro n p d ν K h hasym x y cx Cx cy Cy ε hn hε hd hl hp
  have := h.prob
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsub : {θ₀ : Params p d | ¬ ConvergesAtRate x y (6 / 5 * (cx ^ 2 / Cx) * cy) θ₀} ⊆
      {θ | ¬ (WellInitialized x y θ ∧ loss x y θ ≤ 2 * Cy ^ 2)} ∪
        {θ | ¬ ∀ j, ‖(θ j).2‖ ≤ |(θ j).1|} := by
    intro θ hθ
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
    exact hθ (converges_of_good (hno.1.1 ⟨0, hn⟩).choose.pos hd hl hno.2 hno.1.1 hno.1.2)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ae_init (P := fun q ↦ ‖q.2‖ ≤ |q.1|) hasym, add_zero]
  exact init_good h hn hε hd hp

end ShallowRelu
