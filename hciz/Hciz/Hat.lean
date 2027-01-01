import Hciz.Defs

/-!
# Hat functions of the mass

Weights `psi n i` on `[0, 1]`, centred at `i / n`, whose primitives `Psi n i` are smooth steps.
-/

open MeasureTheory Set

namespace Hciz

/-- The ramp from `0` to `1`. -/
noncomputable def ramp (x : ℝ) : ℝ := max 0 (min x 1)

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _
theorem ramp_le_one (x : ℝ) : ramp x ≤ 1 := max_le zero_le_one (min_le_right _ _)
theorem ramp_mono : Monotone ramp := fun _ _ h ↦ max_le_max le_rfl (min_le_min h le_rfl)
theorem continuous_ramp : Continuous ramp := by unfold ramp; fun_prop
theorem ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 := max_eq_left ((min_le_left _ _).trans h)
theorem ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by simp [ramp, h]
theorem ramp_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : ramp x = x := by simp [ramp, h.1, h.2]

/-- The primitive of the hat function, a step from `0` at `-1` to `1` at `1`. -/
noncomputable def step (x : ℝ) : ℝ := ∫ s in x..(x + 1), ramp s

/-- The hat function `max 0 (1 - |x|)`. -/
noncomputable def hat (x : ℝ) : ℝ := ramp (x + 1) - ramp x

theorem hat_nonneg (x : ℝ) : 0 ≤ hat x := sub_nonneg.2 (ramp_mono (by linarith))
theorem hat_le_one (x : ℝ) : hat x ≤ 1 := by
  unfold hat; linarith [ramp_nonneg x, ramp_le_one (x + 1)]
theorem continuous_hat : Continuous hat := by
  unfold hat; exact (continuous_ramp.comp (by fun_prop)).sub continuous_ramp

theorem hasDerivAt_step (x : ℝ) : HasDerivAt step (hat x) x := by
  have h : step = fun x ↦ (∫ s in (0 : ℝ)..(x + 1), ramp s) - ∫ s in (0 : ℝ)..x, ramp s := by
    funext y
    rw [step, intervalIntegral.integral_interval_sub_left] <;>
      exact continuous_ramp.intervalIntegrable _ _
  rw [h]
  have h1 := (continuous_ramp.integral_hasStrictDerivAt 0 (x + 1)).hasDerivAt
  exact (HasDerivAt.comp_add_const x 1 h1).sub
    (continuous_ramp.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem step_of_le {x : ℝ} (h : x ≤ -1) : step x = 0 := by
  rw [step, intervalIntegral.integral_congr (g := fun _ ↦ 0), intervalIntegral.integral_zero]
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  exact ramp_of_nonpos (by linarith [hs.2])

theorem step_of_ge {x : ℝ} (h : 1 ≤ x) : step x = 1 := by
  rw [step, intervalIntegral.integral_congr (g := fun _ ↦ 1)]
  · simp
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  exact ramp_of_one_le (by linarith [hs.1])

theorem step_mono : Monotone step :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_step x).differentiableAt)
    fun x ↦ (hasDerivAt_step x).deriv ▸ hat_nonneg x

theorem step_nonneg (x : ℝ) : 0 ≤ step x := by
  rw [← step_of_le (min_le_right x (-1))]; exact step_mono (min_le_left _ _)

theorem step_le_one (x : ℝ) : step x ≤ 1 := by
  rw [← step_of_ge (le_max_right x 1)]; exact step_mono (le_max_left _ _)

theorem continuous_step : Continuous step :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_step x).continuousAt

/-- The weight of particle `i` at mass `ω`, when neighbouring particles are `1 / n` apart. -/
noncomputable def psi (n i : ℕ) (ω : ℝ) : ℝ := n * hat (n * ω - i)

/-- The primitive of `psi`. -/
noncomputable def Psi (n i : ℕ) (ω : ℝ) : ℝ := step (n * ω - i)

theorem psi_nonneg (n i : ℕ) (ω : ℝ) : 0 ≤ psi n i ω := mul_nonneg n.cast_nonneg (hat_nonneg _)
theorem psi_le (n i : ℕ) (ω : ℝ) : psi n i ω ≤ n := mul_le_of_le_one_right n.cast_nonneg (hat_le_one _)
theorem continuous_psi (n i : ℕ) : Continuous (psi n i) :=
  continuous_const.mul (continuous_hat.comp (by fun_prop : Continuous fun ω : ℝ ↦ (n : ℝ) * ω - i))
theorem continuous_Psi (n i : ℕ) : Continuous (Psi n i) :=
  continuous_step.comp (by fun_prop : Continuous fun ω : ℝ ↦ (n : ℝ) * ω - i)
theorem Psi_nonneg (n i : ℕ) (ω : ℝ) : 0 ≤ Psi n i ω := step_nonneg _
theorem Psi_le_one (n i : ℕ) (ω : ℝ) : Psi n i ω ≤ 1 := step_le_one _
theorem Psi_mono (n i : ℕ) : Monotone (Psi n i) := fun _ _ h ↦ step_mono (by gcongr)

theorem Psi_succ_le (n i : ℕ) (ω : ℝ) : Psi n (i + 1) ω ≤ Psi n i ω :=
  step_mono (by push_cast; linarith)

theorem hasDerivAt_Psi (n i : ℕ) (ω : ℝ) : HasDerivAt (Psi n i) (psi n i ω) ω := by
  have h : HasDerivAt (fun ω : ℝ ↦ (n : ℝ) * ω - i) n ω := by
    simpa using ((hasDerivAt_id ω).const_mul (n : ℝ)).sub_const (i : ℝ)
  have := (hasDerivAt_step (n * ω - i)).comp ω h
  rwa [mul_comm] at this

theorem Psi_eq_zero {n i : ℕ} {ω : ℝ} (h : n * ω ≤ i - 1) : Psi n i ω = 0 := step_of_le (by linarith)
theorem Psi_eq_one {n i : ℕ} {ω : ℝ} (h : i + 1 ≤ n * ω) : Psi n i ω = 1 := step_of_ge (by linarith)

/-- The weights of all particles add up to at most `n`. -/
theorem sum_psi_le (n N : ℕ) (ω : ℝ) : ∑ i ∈ Finset.Icc 1 N, psi n i ω ≤ n := by
  have h : ∀ N : ℕ, ∑ i ∈ Finset.Icc 1 N, hat (n * ω - i) = ramp (n * ω) - ramp (n * ω - N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, hat]
      push_cast
      rw [show (n : ℝ) * ω - (N + 1) + 1 = n * ω - N by ring]; ring
  simp only [psi, ← Finset.mul_sum, h]
  refine mul_le_of_le_one_right n.cast_nonneg ?_
  linarith [ramp_le_one (n * ω), ramp_nonneg (n * ω - N)]

theorem integral_psi {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ n) : ∫ ω in (0 : ℝ)..1, psi n i ω = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ω _ ↦ hasDerivAt_Psi n i ω)
    ((continuous_psi n i).intervalIntegrable _ _)]
  have a : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have b : (i : ℝ) + 1 ≤ n := by exact_mod_cast h2
  rw [Psi_eq_one (by linarith), Psi_eq_zero (by linarith), sub_zero]

/-- Two neighbouring steps are `1 / n` apart. -/
theorem integral_Psi_sub {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + 2 ≤ n) :
    ∫ ω in (0 : ℝ)..1, (Psi n i ω - Psi n (i + 1) ω) = 1 / n := by
  have a : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have b : (i : ℝ) + 2 ≤ n := by exact_mod_cast h2
  have hn : (0 : ℝ) < n := by linarith
  have hi : ∀ a b : ℝ, IntervalIntegrable (Psi n i) volume a b :=
    fun a b ↦ (continuous_Psi n i).intervalIntegrable a b
  have hs : ∀ ω, Psi n (i + 1) ω = Psi n i (ω - 1 / n) := fun ω ↦ by
    unfold Psi; congr 1; push_cast; field_simp; ring
  rw [intervalIntegral.integral_sub (hi _ _) ((continuous_Psi n (i + 1)).intervalIntegrable _ _)]
  simp_rw [hs]
  rw [intervalIntegral.integral_comp_sub_right (fun ω ↦ Psi n i ω),
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    intervalIntegral.integral_congr (a := 0) (b := 0 - 1 / (n : ℝ)) (g := fun _ ↦ 0),
    intervalIntegral.integral_congr (a := 1) (b := 1 - 1 / (n : ℝ)) (g := fun _ ↦ 1)]
  · simp
  · intro s hs
    rw [uIcc_of_ge (by simp)] at hs
    refine Psi_eq_one ?_
    have := mul_le_mul_of_nonneg_left hs.1 hn.le
    rw [mul_sub, mul_one_div_cancel hn.ne'] at this
    linarith
  · intro s hs
    rw [uIcc_of_ge (by simp)] at hs
    refine Psi_eq_zero ?_
    have := mul_le_mul_of_nonneg_left hs.2 hn.le
    linarith

/-- The differences of neighbouring steps add up to at most `1`. -/
theorem sum_Psi_sub_le (n N : ℕ) (ω : ℝ) :
    ∑ i ∈ Finset.Ico 1 N, (Psi n i ω - Psi n (i + 1) ω) ≤ 1 := by
  rcases Nat.lt_or_ge N 1 with h | h
  · simp [Finset.Ico_eq_empty_of_le (by omega : N ≤ 1)]
  · have : ∑ i ∈ Finset.Ico 1 N, (Psi n i ω - Psi n (i + 1) ω) = Psi n 1 ω - Psi n N ω := by
      induction N, h using Nat.le_induction with
      | base => simp
      | succ N h ih => rw [Finset.sum_Ico_succ_top h, ih]; ring
    rw [this]
    linarith [Psi_le_one n 1 ω, Psi_nonneg n N ω]

end Hciz
