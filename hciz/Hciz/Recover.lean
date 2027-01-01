import Hciz.Interp

/-!
# Proposition 3.3: recovering a trajectory from particles

Particles are interpolated in the mass variable and glued to the quantile functions. The energy of the
resulting trajectory is at most the discrete energy, up to errors that vanish.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

theorem sum_gap (q : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) : ∑ j ∈ Finset.Ico 1 m, (q (j + 1) - q j) = q m - q 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

/-- Interpolated particles stay between their neighbours. -/
theorem interp_mem {N : ℕ} {e : ℝ} {q : ℕ → ℝ} (hq : ∀ i ∈ Finset.Ico 1 N, q i ≤ q (i + 1)) {ω : ℝ}
    (hω : ω ∈ Ioo (0 : ℝ) 1) {i : ℕ} (hi : i ∈ Finset.Ico 1 N) (hs : 1 + (N - 1) * ω - i ∈ Ioc (0 : ℝ) 1) :
    interp N e q ω - e * ω ∈ Icc (q i) (q (i + 1)) := by
  have hi' := Finset.mem_Ico.1 hi
  have hg : ∀ j ∈ Finset.Ico 1 N, 0 ≤ q (j + 1) - q j := fun j hj ↦ sub_nonneg.2 (hq j hj)
  rw [interp_eq (by omega) e q (Ioo_subset_Icc_self hω), add_sub_cancel_right]
  set s := 1 + ((N : ℝ) - 1) * ω
  constructor
  · have h1 : ∑ j ∈ Finset.Ico 1 i, (q (j + 1) - q j) ≤ ∑ j ∈ Finset.Ico 1 N, ramp (s - j) * (q (j + 1) - q j) := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j : ℕ ↦ ramp (s - j) * (q (j + 1) - q j)) (Finset.Ico_subset_Ico_right hi'.2.le)
        fun j hj _ ↦ mul_nonneg (ramp_nonneg _) (hg j hj))
      rw [Finset.mem_Ico] at hj
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj.2
      rw [ramp_of_one_le (by linarith [hs.1]), one_mul]
    rw [sum_gap q hi'.1] at h1; linarith
  · have h1 : ∑ j ∈ Finset.Ico 1 N, ramp (s - j) * (q (j + 1) - q j) ≤ ∑ j ∈ Finset.Ico 1 (i + 1), (q (j + 1) - q j) := by
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega : i + 1 ≤ N)) fun j hj hj' ↦ ?_]
      · refine Finset.sum_le_sum fun j hj ↦ mul_le_of_le_one_left (hg j ?_) (ramp_le_one _)
        rw [Finset.mem_Ico] at hj ⊢; omega
      · rw [Finset.mem_Ico] at hj hj'
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : i + 1 ≤ j)
        rw [ramp_of_nonpos (by linarith [hs.2]), zero_mul]
    rw [sum_gap q (by omega)] at h1; linarith

theorem integrable_cells (N : ℕ) (c : ℕ → ℝ) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * c i) unit :=
  integrable_finsetSum _ fun i _ ↦ by
    have := ((intervalIntegrable_cell (N - 1) i 0 1).mul_const (c i)).1
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at this

namespace Bdy

variable {μ : Measure ℝ} {R : ℝ} {r : ℝ → ℝ} {N : ℕ} {q : ℕ → ℝ}

/-- The quantile function is close to the interpolated quantiles. -/
theorem dist_interp (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) (hN : 2 ≤ N) {e : ℝ} (he : 0 ≤ e) :
    ∃ D : ℝ → ℝ, Integrable D unit ∧ (∀ ω ∈ Ioo (0 : ℝ) 1, (interp N e q ω - qf μ R ω) ^ 2 ≤ D ω) ∧
      ∫ ω, D ω ∂unit ≤ 24 * R ^ 2 / (N - 1) + 2 * e ^ 2 := by
  have hR := h.pos
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (0 : ℝ) < N - 1 := by linarith
  set E : ℕ → ℝ := fun i ↦ ext N R q (i + 2) - ext N R q (i - 1)
  have hint := integrable_cells N fun i ↦ 4 * R * E i
  refine ⟨fun ω ↦ (∑ i ∈ Finset.Ico 1 N, cell (N - 1) i ω * (4 * R * E i)) + 2 * e ^ 2,
    hint.add (integrable_const _), fun ω hω ↦ ?_, ?_⟩
  · obtain ⟨i, hi, hs, hc⟩ := exists_cell hω hN
    have hi' := Finset.mem_Ico.1 hi
    simp only
    rw [hc]
    obtain ⟨m1, m2⟩ := interp_mem (e := e) (fun j hj ↦ (h.grid_cub hq hj).1) hω hi hs
    have hm := h.ext_mono hq
    have k1 := ext_eq (N := N) (R := R) (q := q) i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have k2 := ext_eq (N := N) (R := R) (q := q) (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have a1 : ext N R q (i - 1) ≤ q i := k1 ▸ hm (Nat.sub_le i 1)
    have a2 : q (i + 1) ≤ ext N R q (i + 2) := k2 ▸ hm (Nat.le_succ _)
    have hnn : (0 : ℝ) < N + 1 := by linarith
    have i1 : (1 : ℝ) ≤ i := by exact_mod_cast hi'.1
    have i2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi'.2
    have b1 : ext N R q (i - 1) ≤ qf μ R ω := by
      refine le_of_forall_lt fun x hx ↦ not_le.1 fun c ↦ ?_
      rw [h.qf_le_iff hω.1 hω.2.le] at c
      have := h.cdf_le_of_lt_ext hq (by omega) hx
      rw [Nat.cast_sub hi'.1, Nat.cast_one] at this
      nlinarith [hs.1, mul_le_mul_of_nonneg_left c hnn.le, hω.1]
    have b2 : qf μ R ω ≤ ext N R q (i + 2) := by
      rw [h.qf_le_iff hω.1 hω.2.le]
      have := h.le_cdf_of_ext_le hq (by omega : i + 2 ≤ N + 1) le_rfl
      push_cast at this
      have h3 : (N + 1) * ω ≤ i + 2 := by
        by_contra c
        have c1 := mul_lt_mul_of_pos_left (not_le.1 c) hM
        have c2 := mul_le_mul_of_nonneg_left (show (N - 1) * ω ≤ i by linarith [hs.2]) hnn.le
        nlinarith
      exact le_of_mul_le_mul_left (h3.trans this) hnn
    have c1 := (h.ext_mem hq (i - 1)).1
    have c2 := (h.ext_mem hq (i + 2)).2
    set I := interp N e q ω - e * ω
    have hI : |I - qf μ R ω| ≤ E i := abs_le.2 ⟨by simp only [E]; linarith, by simp only [E]; linarith⟩
    have hI2 : (I - qf μ R ω) ^ 2 ≤ 2 * R * E i := by
      have : E i ≤ 2 * R := by simp only [E]; linarith
      rw [← sq_abs]; nlinarith [abs_nonneg (I - qf μ R ω)]
    have he2 : (e * ω) ^ 2 ≤ e ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg he hω.1.le) ?_ 2
      nlinarith [hω.2]
    have : interp N e q ω - qf μ R ω = (I - qf μ R ω) + e * ω := by simp only [I]; ring
    rw [this]
    nlinarith [sq_nonneg (I - qf μ R ω - e * ω)]
  · rw [integral_add hint (integrable_const _), ← integral_unit, integral_cells hN, ← Finset.mul_sum]
    have h2 : ∀ M : ℕ, 1 ≤ M → ∑ i ∈ Finset.Ico 1 M, E i = ext N R q (M + 1) + ext N R q M + ext N R q (M - 1) -
        ext N R q 2 - ext N R q 1 - ext N R q 0 := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp; ring
      | succ M hM ih => rw [Finset.sum_Ico_succ_top hM, ih]; simp [E]; ring
    have h3 : ∑ i ∈ Finset.Ico 1 N, E i ≤ 6 * R := by
      rw [h2 N (by omega)]
      linarith [(h.ext_mem hq (N + 1)).2, (h.ext_mem hq N).2, (h.ext_mem hq (N - 1)).2, (h.ext_mem hq 2).1,
        (h.ext_mem hq 1).1, (h.ext_mem hq 0).1]
    have h4 : 1 / ((N : ℝ) - 1) * (4 * R * ∑ i ∈ Finset.Ico 1 N, E i) ≤ 24 * R ^ 2 / (N - 1) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hM.le
    simpa using h4

/-- The pressure of the interpolated quantiles. -/
theorem grid_pres_le (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) (hN : 2 ≤ N) {e : ℝ} (he : 0 < e) :
    1 / ((N : ℝ) - 1) * ∑ i ∈ Finset.Ico 1 N, (((N - 1) * (q (i + 1) - q i) + e) ^ 2)⁻¹ ≤ 27 * ∫ x, r x ^ 3 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (0 : ℝ) < N - 1 := by linarith
  have hA : 0 ≤ ∫ x, r x ^ 3 := integral_nonneg fun x ↦ pow_nonneg (h.nonneg x) 3
  have h1 : ∀ i ∈ Finset.Ico 1 N, (((N - 1) * (q (i + 1) - q i) + e) ^ 2)⁻¹ ≤
      ((N : ℝ) + 1) ^ 3 / (N - 1) ^ 2 * ∫ x in (q i)..(q (i + 1)), r x ^ 3 := by
    intro i hi
    obtain ⟨g1, g2⟩ := h.grid_cub hq hi
    have g3 := g2.pow_le (by positivity) (sub_nonneg.2 g1)
    have hr := g2.nonneg
    set g := q (i + 1) - q i
    set ri := ∫ x in (q i)..(q (i + 1)), r x ^ 3
    have hg : 0 ≤ g := sub_nonneg.2 g1
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have e1 : (1 : ℝ) = ((N : ℝ) + 1) ^ 3 * (1 / (N + 1)) ^ 3 := by field_simp
    calc (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 3 * (g ^ 2 * ri) := by
          nth_rewrite 1 [e1]; exact mul_le_mul_of_nonneg_left g3 (by positivity)
      _ = ((N : ℝ) + 1) ^ 3 / (N - 1) ^ 2 * ri * ((N - 1) * g) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
  calc _ ≤ 1 / ((N : ℝ) - 1) * ∑ i ∈ Finset.Ico 1 N, ((N : ℝ) + 1) ^ 3 / (N - 1) ^ 2 * ∫ x in (q i)..(q (i + 1)), r x ^ 3 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by positivity)
    _ = (((N : ℝ) + 1) / (N - 1)) ^ 3 * ∑ i ∈ Finset.Ico 1 N, ∫ x in (q i)..(q (i + 1)), r x ^ 3 := by
        rw [← Finset.mul_sum]; field_simp
    _ ≤ 3 ^ 3 * ∫ x, r x ^ 3 := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ 3) (h.sum_grid_pres_le hq) ?_ (by positivity)
        · rw [div_le_iff₀ hM]; linarith
        · exact Finset.sum_nonneg fun i hi ↦ (h.grid_cub hq hi).2.nonneg
    _ = _ := by norm_num

/-- The quantile function and the interpolated quantiles, with the sum of their pressures. -/
theorem end_spread (h : Bdy μ R r) (hq : IsQuantileGrid μ N q) (hN : 2 ≤ N) {e : ℝ} (he : 0 < e) :
    ∃ g π, Spread (qf μ R) g π ∧ ∃ g' π', Spread (interp N e q) g' π' ∧
      ∫⁻ ω, ENNReal.ofReal (π ω + π' ω) ∂unit ≤ ENNReal.ofReal (28 * ∫ x, r x ^ 3) := by
  have hA : 0 ≤ ∫ x, r x ^ 3 := integral_nonneg fun x ↦ pow_nonneg (h.nonneg x) 3
  refine ⟨_, _, h.spread_qf, _, _, spread_interp hN he fun i hi ↦ (h.grid_cub hq hi).1, ?_⟩
  have h0 : ∀ i ∈ Finset.Ico 1 N, 0 ≤ (((N - 1) * (q (i + 1) - q i) + e) ^ 2)⁻¹ := fun i _ ↦ by positivity
  calc _ = ∫⁻ ω, (ENNReal.ofReal (r (qf μ R ω) ^ 2) + ENNReal.ofReal (∑ i ∈ Finset.Ico 1 N,
        cell (N - 1) i ω * (((N - 1) * (q (i + 1) - q i) + e) ^ 2)⁻¹)) ∂unit :=
        lintegral_congr fun ω ↦ ENNReal.ofReal_add (sq_nonneg _)
          (Finset.sum_nonneg fun i hi ↦ mul_nonneg (cell_nonneg _ _ _) (h0 i hi))
    _ = ENNReal.ofReal (∫ x, r x ^ 3) + ENNReal.ofReal (1 / (N - 1) * ∑ i ∈ Finset.Ico 1 N,
          (((N - 1) * (q (i + 1) - q i) + e) ^ 2)⁻¹) := by
        have hm : Measurable fun ω ↦ ENNReal.ofReal (r (qf μ R ω) ^ 2) :=
          ((h.meas.comp h.measurable_qf).pow_const 2).ennreal_ofReal
        rw [lintegral_add_left hm]
        exact congrArg₂ _ h.lintegral_pres_qf (lintegral_cells hN h0)
    _ ≤ ENNReal.ofReal (∫ x, r x ^ 3) + ENNReal.ofReal (27 * ∫ x, r x ^ 3) := by
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (h.grid_pres_le hq hN he))
    _ = _ := by rw [← ENNReal.ofReal_add hA (by positivity)]; congr 1; ring

end Bdy

theorem sq_sum_hat_le (N : ℕ) (s : ℝ) (y : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 N, hat (s - i) * y i) ^ 2 ≤ ∑ i ∈ Finset.Icc 1 N, hat (s - i) * y i ^ 2 := by
  set c := ∑ i ∈ Finset.Icc 1 N, hat (s - i) * y i
  have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 N, hat (s - i) * (y i - c) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hat_nonneg _) (sq_nonneg _)
  have h2 : ∑ i ∈ Finset.Icc 1 N, hat (s - i) * (y i - c) ^ 2 =
      (∑ i ∈ Finset.Icc 1 N, hat (s - i) * y i ^ 2) - 2 * c * c + c ^ 2 * ∑ i ∈ Finset.Icc 1 N, hat (s - i) := by
    have e1 : ∑ i ∈ Finset.Icc 1 N, hat (s - i) * (y i - c) ^ 2 = ∑ i ∈ Finset.Icc 1 N,
        (hat (s - i) * y i ^ 2 - 2 * c * (hat (s - i) * y i) + c ^ 2 * hat (s - i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (sum_hat_le_one N s) (sq_nonneg c)]

theorem integral_hat_le {N : ℕ} (hN : 2 ≤ N) (i : ℕ) :
    ∫ ω in (0 : ℝ)..1, hat (1 + (N - 1) * ω - i) ≤ 1 / (N - 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (0 : ℝ) < N - 1 := by linarith
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) hat hM.ne' (1 - i)
  have e : ∀ ω : ℝ, 1 + ((N : ℝ) - 1) * ω - i = (N - 1) * ω + (1 - i) := fun ω ↦ by ring
  simp_rw [e]
  rw [h, smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_step x)
    (continuous_hat.intervalIntegrable _ _), one_div]
  refine mul_le_of_le_one_right (inv_nonneg.2 hM.le) ?_
  linarith [step_le_one ((N - 1) * 1 + (1 - i)), step_nonneg (((N : ℝ) - 1) * 0 + (1 - i))]

/-- The velocity of the interpolated particles. -/
noncomputable def interpVel (N : ℕ) (v : ℕ → ℝ → ℝ) (ω t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, hat (1 + (N - 1) * ω - i) * (Ioo (0 : ℝ) 1).indicator (v i) t

/-- The errors in the comparison of the two problems. -/
noncomputable def err (R A : ℝ) (N : ℕ) (ε η : ℝ) : ℝ :=
  (1 + 6 * η) * ((24 * R ^ 2 / (N - 1) + 2 * ε ^ 2) / η) + 14 * Real.pi ^ 2 * η * A

section recover

variable {μ ν : Measure ℝ} {R : ℝ} {r₀ r₁ : ℝ → ℝ} {N : ℕ} {a b : ℕ → ℝ} {x v : ℕ → ℝ → ℝ}

theorem interp_add_integral (h : IsDiscreteAdmissible N a b x v) (e : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ω : ℝ) :
    interp N e a ω + ∫ s in (0 : ℝ)..t, interpVel N v ω s = interp N e (fun i ↦ x i t) ω := by
  have hv : ∀ i ∈ Finset.Icc 1 N, IntegrableOn (v i) (Ioo 0 1) := fun i hi ↦
    ((h.continuous_velocity i hi).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  unfold interpVel interp
  rw [intervalIntegral.integral_finsetSum fun i hi ↦ (integrable_cut (hv i hi) 0 t).const_mul _]
  have : ∀ i ∈ Finset.Icc 1 N, hat (1 + (N - 1) * ω - i) * x i t = hat (1 + (N - 1) * ω - i) * a i +
      ∫ s in (0 : ℝ)..t, hat (1 + (N - 1) * ω - i) * (Ioo (0 : ℝ) 1).indicator (v i) s := fun i hi ↦ by
    rw [intervalIntegral.integral_const_mul, integral_cut ht, h.integral_velocity i hi t ht, h.start i hi]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; ring

theorem interp_congr {X Y : ℕ → ℝ} (h : ∀ i ∈ Finset.Icc 1 N, X i = Y i) (e ω : ℝ) :
    interp N e X ω = interp N e Y ω := by
  unfold interp; rw [Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]]

theorem abs_interp_le (e : ℝ) (he : 0 ≤ e) (X : ℕ → ℝ) (ω : ℝ) :
    |interp N e X ω| ≤ ∑ i ∈ Finset.Icc 1 N, |X i| + e := by
  refine (abs_add_le _ _).trans (add_le_add (abs_sum_hat_le N X _) ?_)
  rw [abs_of_nonneg (mul_nonneg he (ramp_nonneg _))]
  exact mul_le_of_le_one_right he (ramp_le_one _)

/-- The energy of the trajectory built from particles. -/
theorem J_le_discreteEnergy (h₀ : Bdy μ R r₀) (h₁ : Bdy ν R r₁) (ha : IsQuantileGrid μ N a)
    (hb : IsQuantileGrid ν N b) (hN : 2 ≤ N) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (h : IsDiscreteAdmissible N a b x v) :
    J μ ν ≤ ENNReal.ofReal ((1 + 6 * η) * (N * (N + 1) ^ 2 / (N - 1) ^ 3) * discreteEnergy N ε x v +
      err R ((∫ y, r₀ y ^ 3) + ∫ y, r₁ y ^ 3) N ε η) := by
  have hR := h₀.pos
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (0 : ℝ) < N - 1 := by linarith
  set e := ε * (N - 1) / (N + 1) with hedef
  have he : 0 < e := by positivity
  have heε : e ≤ ε := by rw [hedef, div_le_iff₀ (by linarith)]; nlinarith
  have hA₀ : 0 ≤ ∫ y, r₀ y ^ 3 := integral_nonneg fun x ↦ pow_nonneg (h₀.nonneg x) 3
  have hA₁ : 0 ≤ ∫ y, r₁ y ^ 3 := integral_nonneg fun x ↦ pow_nonneg (h₁.nonneg x) 3
  have hsucc : ∀ i ∈ Finset.Ico 1 N, i ∈ Finset.Icc 1 N ∧ i + 1 ∈ Finset.Icc 1 N := fun i hi ↦ by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega
  have hgap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i ∈ Finset.Ico 1 N, 0 ≤ x (i + 1) t - x i t := fun t ht i hi ↦
    sub_nonneg.2 (h.noncrossing i hi t ht)
  have hxc : ∀ i ∈ Finset.Icc 1 N, ContinuousOn (x i) (Icc 0 1) := fun i hi ↦ by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := v i) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact (h.continuous_velocity i hi).integrableOn_compact isCompact_Icc)
    rw [uIcc_of_le zero_le_one] at this
    exact (continuousOn_const.add this).congr fun t ht ↦ h.integral_velocity i hi t ht
  -- the pressure at time `t`
  set P : ℕ → ℝ → ℝ := fun i t ↦ ((x (i + 1) t - x i t + ε / (N + 1)) ^ 2)⁻¹ with hP
  have hP0 : ∀ i t, 0 ≤ P i t := fun i t ↦ by simp only [hP]; positivity
  have hPc : ∀ i ∈ Finset.Ico 1 N, ContinuousOn (P i) (Icc 0 1) := fun i hi ↦ by
    refine ContinuousOn.inv₀ ((((hxc _ (hsucc i hi).2).sub (hxc _ (hsucc i hi).1)).add continuousOn_const).pow 2)
      fun t ht ↦ ?_
    have h1 : 0 < x (i + 1) t - x i t + ε / (N + 1) :=
      add_pos_of_nonneg_of_pos (hgap t ht i hi) (by positivity)
    exact (pow_pos h1 2).ne'
  have hPi : ∀ i ∈ Finset.Ico 1 N, IntervalIntegrable (P i) volume 0 1 := fun i hi ↦
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hPc i hi)
  have hPe : ∀ i t, ((((N : ℝ) - 1) * (x (i + 1) t - x i t) + e) ^ 2)⁻¹ = ((N : ℝ) - 1)⁻¹ ^ 2 * P i t := by
    intro i t
    change _ = ((N : ℝ) - 1)⁻¹ ^ 2 * ((x (i + 1) t - x i t + ε / (N + 1)) ^ 2)⁻¹
    rw [inv_pow, ← mul_inv, ← mul_pow, hedef]; congr 2; field_simp
  set r : ℝ → ℝ := fun t ↦ 1 / ((N : ℝ) - 1) * ∑ i ∈ Finset.Ico 1 N, ((N : ℝ) - 1)⁻¹ ^ 2 * P i t with hr
  have hsumI : IntervalIntegrable (fun t ↦ ∑ i ∈ Finset.Ico 1 N, ((N : ℝ) - 1)⁻¹ ^ 2 * P i t) volume 0 1 := by
    have := IntervalIntegrable.sum (Finset.Ico 1 N) fun i hi ↦ (hPi i hi).const_mul (((N : ℝ) - 1)⁻¹ ^ 2)
    convert this using 1
    funext t; simp
  have hri : IntegrableOn r (Ioo 0 1) := by
    have := (hsumI.const_mul (1 / ((N : ℝ) - 1))).1
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at this
  have hrint : ∫ t in (0 : ℝ)..1, r t =
      (((N : ℝ) - 1) ^ 3)⁻¹ * ∑ i ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1, P i t := by
    simp only [hr]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun i hi ↦ (hPi i hi).const_mul _,
      Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _, ← Finset.mul_sum]
    field_simp
  -- bounds
  have hB : ∀ i, ∃ B, 0 ≤ B ∧ (i ∈ Finset.Icc 1 N → ∀ t ∈ Ioo (0 : ℝ) 1, |v i t| ≤ B) := fun i ↦ by
    by_cases hi : i ∈ Finset.Icc 1 N
    · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.continuous_velocity i hi)
      exact ⟨B, (norm_nonneg _).trans (hB 0 (by simp)), fun _ t ht ↦ hB t (Ioo_subset_Icc_self ht)⟩
    · exact ⟨0, le_rfl, fun c ↦ absurd c hi⟩
  choose B hB0 hB using hB
  have hsB : 0 ≤ ∑ i ∈ Finset.Icc 1 N, B i := Finset.sum_nonneg fun i _ ↦ hB0 i
  have hsa : 0 ≤ ∑ i ∈ Finset.Icc 1 N, |a i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hsb : 0 ≤ ∑ i ∈ Finset.Icc 1 N, |b i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hvm : ∀ i ∈ Finset.Icc 1 N, Measurable ((Ioo (0 : ℝ) 1).indicator (v i)) := fun i hi ↦
by
    rw [← piecewise_eq_indicator]
    exact ((h.continuous_velocity i hi).mono Ioo_subset_Icc_self).measurable_piecewise continuousOn_const
      measurableSet_I
  have H : Curves (qf μ R) (interp N e a) (interp N e b) (qf ν R) (interpVel N v)
      (∑ i ∈ Finset.Icc 1 N, B i + (∑ i ∈ Finset.Icc 1 N, |a i| + e + R) + (∑ i ∈ Finset.Icc 1 N, |b i| + e + R))
      (28 * ∫ y, r₀ y ^ 3) (28 * ∫ y, r₁ y ^ 3) r := by
    refine ⟨h₀.end_spread ha hN he, ?_, fun t ht ↦ ?_, ?_, fun ω t ht ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_,
      by positivity, by positivity, fun t _ ↦ ?_, hri⟩
    · obtain ⟨g, π, k, g', π', k', i⟩ := h₁.end_spread hb hN he
      exact ⟨g', π', k', g, π, k, by simpa only [add_comm] using i⟩
    · have ht' := Ioo_subset_Icc_self ht
      simp_rw [interp_add_integral h e ht']
      refine ⟨_, _, spread_interp hN he (h.noncrossing · · t ht'), ?_⟩
      rw [lintegral_cells hN fun i _ ↦ by positivity, hr]
      simp only [hPe, le_refl]
    · change Measurable fun p : ℝ × ℝ ↦ interpVel N v p.1 p.2
      refine Finset.measurable_fun_sum _ fun i hi ↦ ?_
      exact (continuous_hat.measurable.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ 1 + ((N : ℝ) - 1) * p.1 - i)).mul
        ((hvm i hi).comp measurable_snd)
    · refine (abs_sum_hat_le N (fun i ↦ (Ioo (0 : ℝ) 1).indicator (v i) t) _).trans ?_
      have : ∑ i ∈ Finset.Icc 1 N, |(Ioo (0 : ℝ) 1).indicator (v i) t| ≤ ∑ i ∈ Finset.Icc 1 N, B i :=
        Finset.sum_le_sum fun i hi ↦ by rw [indicator_of_mem ht]; exact hB i hi t ht
      linarith
    · rw [interp_add_integral h e (by simp) ω]
      exact interp_congr (fun i hi ↦ (h.finish i hi).symm) e ω
    · have := abs_sub (interp N e a ω) (qf μ R ω)
      linarith [abs_interp_le (N := N) e he.le a ω, h₀.abs_qf_le ω]
    · have := abs_sub (qf ν R ω) (interp N e b ω)
      linarith [abs_interp_le (N := N) e he.le b ω, h₁.abs_qf_le ω]
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hP0 i t))
  have main := H.J_le hη
  rw [h₀.map_qf, h₁.map_qf] at main
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the kinetic energy
  set K : ℕ → ℝ := fun i ↦ ∫ t in (0 : ℝ)..1, v i t ^ 2
  have hK0 : ∀ i, 0 ≤ K i := fun i ↦ intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  obtain ⟨D₀, i₀, p₀, d₀⟩ := h₀.dist_interp ha hN he.le
  obtain ⟨D₁, i₁, p₁, d₁⟩ := h₁.dist_interp hb hN he.le
  have hhat : ∀ i : ℕ, Continuous fun ω : ℝ ↦ hat (1 + ((N : ℝ) - 1) * ω - i) := fun i ↦
    continuous_hat.comp (by fun_prop : Continuous fun ω : ℝ ↦ 1 + ((N : ℝ) - 1) * ω - i)
  have hhi : ∀ i : ℕ, Integrable (fun ω : ℝ ↦ hat (1 + ((N : ℝ) - 1) * ω - i) * K i) unit := fun i ↦ by
    have := (((hhat i).intervalIntegrable 0 1 (μ := volume)).mul_const (K i)).1
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at this
  have hkin : ∫ ω, Curves.kin (qf μ R) (interp N e a) (interp N e b) (qf ν R) (interpVel N v) η ω ∂unit ≤
      (24 * R ^ 2 / (N - 1) + 2 * e ^ 2) / η + 1 / (N - 1) * ∑ i ∈ Finset.Icc 1 N, K i +
        (24 * R ^ 2 / (N - 1) + 2 * e ^ 2) / η := by
    have hs := integrable_finsetSum (Finset.Icc 1 N) fun i _ ↦ hhi i
    calc _ ≤ ∫ ω, (D₀ ω / η + ∑ i ∈ Finset.Icc 1 N, hat (1 + (N - 1) * ω - i) * K i + D₁ ω / η) ∂unit := by
          refine integral_mono_ae (H.integrable_kin hη).1 (((i₀.div_const η).add hs).add (i₁.div_const η)) ?_
          filter_upwards [ae_restrict_mem measurableSet_I] with ω hω
          have k0 := div_le_div_of_nonneg_right (p₀ ω hω) hη.le
          have k1 := div_le_div_of_nonneg_right (p₁ ω hω) hη.le
          have k2 : ∫ t in (0 : ℝ)..1, interpVel N v ω t ^ 2 ≤
              ∑ i ∈ Finset.Icc 1 N, hat (1 + (N - 1) * ω - i) * K i := by
            have hv2 : ∀ i ∈ Finset.Icc 1 N, IntegrableOn (fun t ↦ v i t ^ 2) (Ioo 0 1) := fun i hi ↦
              (((h.continuous_velocity i hi).pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
            simp only [K, integral_unit]
            rw [Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm,
              ← integral_finsetSum _ fun i hi ↦ (hv2 i hi).const_mul _]
            refine integral_mono_ae (H.int_w ω).2 (integrable_finsetSum _ fun i hi ↦ (hv2 i hi).const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_I] with t ht
            refine (sq_sum_hat_le N _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun i _ ↦ by rw [indicator_of_mem ht]
          have k3 : (qf ν R ω - interp N e b ω) ^ 2 = (interp N e b ω - qf ν R ω) ^ 2 := by ring
          unfold Curves.kin
          rw [k3]
          exact add_le_add (add_le_add k0 k2) k1
      _ = (∫ ω, D₀ ω ∂unit) / η + (∑ i ∈ Finset.Icc 1 N, ∫ ω, hat (1 + (N - 1) * ω - i) * K i ∂unit) +
            (∫ ω, D₁ ω ∂unit) / η := by
          have e1 := integral_add ((i₀.div_const η).add hs) (i₁.div_const η)
          have e2 := integral_add (i₀.div_const η) hs
          simp only [Pi.add_apply] at e1
          rw [e1, e2, integral_div, integral_div, integral_finsetSum _ fun i _ ↦ hhi i]
      _ ≤ _ := by
          refine add_le_add (add_le_add (div_le_div_of_nonneg_right d₀ hη.le) ?_) (div_le_div_of_nonneg_right d₁ hη.le)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [integral_mul_const, ← integral_unit]
          exact mul_le_mul_of_nonneg_right (integral_hat_le hN i) (hK0 i)
  have hS : 0 ≤ ∑ i ∈ Finset.Icc 1 N, K i := Finset.sum_nonneg fun i _ ↦ hK0 i
  have hI : 0 ≤ ∑ i ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1, P i t := Finset.sum_nonneg fun i _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hP0 i t
  have hE : (N * (N + 1) ^ 2 / (N - 1) ^ 3) * discreteEnergy N ε x v = 1 / 2 * (((N : ℝ) + 1) ^ 2 / (N - 1) ^ 3 *
      (∑ i ∈ Finset.Icc 1 N, K i) + Real.pi ^ 2 / 3 * ((((N : ℝ) - 1) ^ 3)⁻¹ * ∑ i ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1, P i t)) := by
    unfold discreteEnergy
    rw [Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _, ← Finset.mul_sum]
    change _ * (1 / (2 * (N : ℝ)) * ((∑ i ∈ Finset.Icc 1 N, K i) +
      Real.pi ^ 2 / (3 * (N + 1) ^ 2) * ∑ i ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1, P i t)) = _
    generalize ∑ i ∈ Finset.Icc 1 N, K i = W
    generalize ∑ i ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1, P i t = T
    field_simp
  rw [hrint, mul_assoc (1 + 6 * η), hE]
  set T := ∑ i ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1, P i t
  set W := ∑ i ∈ Finset.Icc 1 N, K i
  have t1 : 1 / ((N : ℝ) - 1) * W ≤ ((N : ℝ) + 1) ^ 2 / (N - 1) ^ 3 * W := by
    refine mul_le_mul_of_nonneg_right ?_ hS
    rw [div_le_div_iff₀ hM (by positivity)]
    have : ((N : ℝ) - 1) ^ 2 ≤ (N + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hM.le]
  have t2 : (24 * R ^ 2 / ((N : ℝ) - 1) + 2 * e ^ 2) / η ≤ (24 * R ^ 2 / (N - 1) + 2 * ε ^ 2) / η := by gcongr
  have hT0 : 0 ≤ Real.pi ^ 2 / 3 * ((((N : ℝ) - 1) ^ 3)⁻¹ * T) := by positivity
  have t3 := mul_le_mul_of_nonneg_left hkin (by positivity : 0 ≤ 1 + 6 * η)
  have t4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t2 t1) t2) (by positivity : 0 ≤ 1 + 6 * η)
  have t5 : 0 ≤ 6 * η * (Real.pi ^ 2 / 3 * ((((N : ℝ) - 1) ^ 3)⁻¹ * T)) := by positivity
  unfold err
  nlinarith

theorem J_le_of_discreteJ_lt (h₀ : Bdy μ R r₀) (h₁ : Bdy ν R r₁) (ha : IsQuantileGrid μ N a)
    (hb : IsQuantileGrid ν N b) (hN : 2 ≤ N) {ε η c : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hc : discreteJ N ε a b < ENNReal.ofReal c) :
    J μ ν ≤ ENNReal.ofReal ((1 + 6 * η) * (N * (N + 1) ^ 2 / (N - 1) ^ 3) * c +
      err R ((∫ y, r₀ y ^ 3) + ∫ y, r₁ y ^ 3) N ε η) := by
  simp only [discreteJ, iInf_lt_iff] at hc
  obtain ⟨x, v, h, hc⟩ := hc
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (0 : ℝ) < N - 1 := by linarith
  refine (J_le_discreteEnergy h₀ h₁ ha hb hN hε hη h).trans (ENNReal.ofReal_le_ofReal ?_)
  have hE0 : 0 ≤ discreteEnergy N ε x v := by
    unfold discreteEnergy
    refine mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ ?_)) <;>
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hE0).1 hc
  gcongr

end recover

/-- **Proposition 3.3.** -/
theorem upperBoundOnJ : UpperBoundOnJ := by
  intro μ₀ μ₁ hμ₀ hμ₁ q₀ q₁ hq₀ hq₁
  obtain ⟨R₀, r₀, H₀⟩ := hμ₀.exists_bdy
  obtain ⟨R₁, r₁, H₁⟩ := hμ₁.exists_bdy
  have h₀ := H₀ (max R₀ R₁) (le_max_left _ _)
  have h₁ := H₁ (max R₀ R₁) (le_max_right _ _)
  set R := max R₀ R₁
  set A := (∫ y, r₀ y ^ 3) + ∫ y, r₁ y ^ 3 with hA
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  by_cases hct : c = ∞
  · rw [hct]; exact le_top
  rw [← ENNReal.ofReal_toReal hct] at hc ⊢
  set c' := c.toReal
  have f1 := frequently_lt_of_liminf_lt (by isBoundedDefault) hc
  -- the number of particles tends to infinity
  have s1 : ∀ η > 0, ∃ᶠ ε in 𝓝[>] (0 : ℝ), J μ₀ μ₁ ≤ ENNReal.ofReal ((1 + 6 * η) * c' +
      ((1 + 6 * η) * (2 * ε ^ 2 / η) + 14 * Real.pi ^ 2 * η * A)) := by
    intro η hη
    refine (f1.and_eventually self_mem_nhdsWithin).mono fun ε ⟨hε, hε0⟩ ↦ ?_
    have f2 := frequently_lt_of_liminf_lt (by isBoundedDefault) hε
    have hu : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have hlim : Tendsto (fun N : ℕ ↦ (1 + 6 * η) * (N * (N + 1) ^ 2 / (N - 1) ^ 3) * c' + err R A N ε η) atTop
        (𝓝 ((1 + 6 * η) * ((1 + 0) ^ 2 / (1 - 0) ^ 3) * c' + ((1 + 6 * η) * ((24 * R ^ 2 * (0 / (1 - 0)) + 2 * ε ^ 2) / η) +
          14 * Real.pi ^ 2 * η * A))) := by
      have l1 : Tendsto (fun N : ℕ ↦ (1 + 1 / (N : ℝ)) ^ 2 / (1 - 1 / (N : ℝ)) ^ 3) atTop
          (𝓝 ((1 + 0) ^ 2 / (1 - 0) ^ 3)) :=
        ((hu.const_add 1).pow 2).div ((hu.const_sub 1).pow 3) (by norm_num)
      have l2 : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) / (1 - 1 / (N : ℝ))) atTop (𝓝 (0 / (1 - 0))) :=
        hu.div (hu.const_sub 1) (by norm_num)
      refine (((l1.const_mul (1 + 6 * η)).mul_const c').add (((((l2.const_mul (24 * R ^ 2)).add_const (2 * ε ^ 2)).div_const
        η).const_mul (1 + 6 * η)).add_const (14 * Real.pi ^ 2 * η * A))).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have n0 : (N : ℝ) ≠ 0 := by positivity
      have n1 : (N : ℝ) - 1 ≠ 0 := by linarith
      have e0 : 1 - 1 / (N : ℝ) = (N - 1) / N := by field_simp
      unfold err
      rw [e0]
      have e1 : (1 + 1 / (N : ℝ)) ^ 2 / ((N - 1) / N) ^ 3 = N * (N + 1) ^ 2 / (N - 1) ^ 3 := by field_simp
      have e2 : 24 * R ^ 2 * (1 / (N : ℝ) / ((N - 1) / N)) = 24 * R ^ 2 / (N - 1) := by field_simp
      rw [e1, e2]
    have f3 := (f2.and_eventually (eventually_ge_atTop 2)).mono fun N ⟨hD, hN⟩ ↦
      J_le_of_discreteJ_lt h₀ h₁ (hq₀ N) (hq₁ N) hN hε0 hη hD
    refine (ge_of_tendsto_of_frequently ((ENNReal.continuous_ofReal.tendsto _).comp hlim) f3).trans (le_of_eq ?_)
    congr 1; norm_num
  -- `ε` tends to zero
  have s2 : ∀ η > 0, J μ₀ μ₁ ≤ ENNReal.ofReal ((1 + 6 * η) * c' + 14 * Real.pi ^ 2 * η * A) := by
    intro η hη
    have hcont : Continuous fun ε : ℝ ↦ ENNReal.ofReal ((1 + 6 * η) * c' +
      ((1 + 6 * η) * (2 * ε ^ 2 / η) + 14 * Real.pi ^ 2 * η * A)) := ENNReal.continuous_ofReal.comp (by fun_prop)
    refine (ge_of_tendsto_of_frequently ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds) (s1 η hη)).trans (le_of_eq ?_)
    congr 1; ring
  -- `η` tends to zero
  have hcont : Continuous fun η : ℝ ↦ ENNReal.ofReal ((1 + 6 * η) * c' + 14 * Real.pi ^ 2 * η * A) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have s3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), J μ₀ μ₁ ≤ ENNReal.ofReal ((1 + 6 * η) * c' + 14 * Real.pi ^ 2 * η * A) :=
    eventually_mem_nhdsWithin.mono s2
  refine (ge_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds) s3).trans (le_of_eq ?_)
  congr 1; ring

/-- Boundary measures are joined by a trajectory of finite energy, and they have quantiles. -/
theorem notVacuous : NotVacuous := by
  intro μ₀ μ₁ hμ₀ hμ₁
  obtain ⟨R₀, r₀, H₀⟩ := hμ₀.exists_bdy
  obtain ⟨R₁, r₁, H₁⟩ := hμ₁.exists_bdy
  have h₀ := H₀ (max R₀ R₁) (le_max_left _ _)
  have h₁ := H₁ (max R₀ R₁) (le_max_right _ _)
  set R := max R₀ R₁
  have hR := h₀.pos
  have hA₀ : 0 ≤ ∫ y, r₀ y ^ 3 := integral_nonneg fun x ↦ pow_nonneg (h₀.nonneg x) 3
  have hA₁ : 0 ≤ ∫ y, r₁ y ^ 3 := integral_nonneg fun x ↦ pow_nonneg (h₁.nonneg x) 3
  have sum : ∀ {μ ν : Measure ℝ} {r s : ℝ → ℝ}, Bdy μ R r → Bdy ν R s → 0 ≤ ∫ y, r y ^ 3 → 0 ≤ ∫ y, s y ^ 3 →
      ∫⁻ ω, ENNReal.ofReal (r (qf μ R ω) ^ 2 + s (qf ν R ω) ^ 2) ∂unit =
        ENNReal.ofReal ((∫ y, r y ^ 3) + ∫ y, s y ^ 3) := fun h h' k k' ↦ by
    simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have hm := ((h.meas.comp h.measurable_qf).pow_const 2).ennreal_ofReal
    refine (lintegral_add_left hm _).trans ?_
    simp only [Function.comp]
    rw [h.lintegral_pres_qf,
      h'.lintegral_pres_qf, ENNReal.ofReal_add k k']
  constructor
  · have H : Curves (qf μ₀ R) (qf μ₀ R) (qf μ₁ R) (qf μ₁ R) (fun ω _ ↦ qf μ₁ R ω - qf μ₀ R ω) (2 * R)
        ((∫ y, r₀ y ^ 3) + ∫ y, r₀ y ^ 3) ((∫ y, r₁ y ^ 3) + ∫ y, r₁ y ^ 3)
        (fun _ ↦ (∫ y, r₀ y ^ 3) + ∫ y, r₁ y ^ 3) := by
      refine ⟨⟨_, _, h₀.spread_qf, _, _, h₀.spread_qf, (sum h₀ h₀ hA₀ hA₀).le⟩,
        ⟨_, _, h₁.spread_qf, _, _, h₁.spread_qf, (sum h₁ h₁ hA₁ hA₁).le⟩, fun t ht ↦ ?_,
        (h₁.measurable_qf.sub h₀.measurable_qf).comp measurable_fst, fun ω t _ ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_,
        fun ω ↦ ?_, by positivity, by positivity, fun _ _ ↦ by positivity, integrable_const _⟩
      · have := h₀.spread_qf.mix h₁.spread_qf ht.1.le ht.2.le
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact ⟨_, _, this, (sum h₀ h₁ hA₀ hA₁).le⟩
      · have := abs_sub (qf μ₁ R ω) (qf μ₀ R ω)
        linarith [h₀.abs_qf_le ω, h₁.abs_qf_le ω]
      · simp
      · simp [hR.le]
      · simp [hR.le]
    have := H.J_le one_pos
    rw [h₀.map_qf, h₁.map_qf] at this
    exact this.trans_lt ENNReal.ofReal_lt_top
  · have := h₀.prob
    have : NullSingletonClass μ₀ := ⟨fun x ↦ h₀.absCont (measure_singleton x)⟩
    refine ⟨fun N i ↦ μ₀.quantile (i / (N + 1)), fun N i hi ↦ ?_⟩
    rw [Finset.mem_Icc] at hi
    have i1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have i2 : (i : ℝ) ≤ N := by exact_mod_cast hi.2
    have hq := Measure.cdf_quantile_of_noAtoms μ₀ (t := i / (N + 1)) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith)
    rw [ProbabilityTheory.cdf_eq_real] at hq
    rw [← hq, ofReal_measureReal]

/-- **Theorem 1.2.** -/
theorem theorem12 : Theorem12 := by
  intro μ₀ μ₁ hμ₀ hμ₁ q₀ q₁ hq₀ hq₁
  have hup := upperBoundOnJ μ₀ μ₁ hμ₀ hμ₁ q₀ q₁ hq₀ hq₁
  have hlo := lowerBoundOnJ μ₀ μ₁ hμ₀ hμ₁ q₀ q₁ hq₀ hq₁
  have hle : ∀ ε, liminf (fun N ↦ discreteJ N ε (q₀ N) (q₁ N)) atTop ≤
      limsup (fun N ↦ discreteJ N ε (q₀ N) (q₁ N)) atTop := fun ε ↦ liminf_le_limsup
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), limsup (fun N ↦ discreteJ N ε (q₀ N) (q₁ N)) atTop ≤ J μ₀ μ₁ :=
    eventually_mem_nhdsWithin.mono hlo
  constructor
  · exact tendsto_of_le_liminf_of_limsup_le hup
      (limsup_le_of_le (by isBoundedDefault) (hev.mono fun ε h ↦ (hle ε).trans h))
  · exact tendsto_of_le_liminf_of_limsup_le (hup.trans (liminf_le_liminf (Eventually.of_forall hle)))
      (limsup_le_of_le (by isBoundedDefault) hev)

end Hciz
