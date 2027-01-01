import Hciz.Mass

/-!
# Smoothing particle paths in time

The constraint `h³ ≤ g² r` between a gap `g` and a pressure `r` is a family of linear inequalities, so it
survives averaging. Averaging a path over a short window makes its velocity continuous and does not
increase its energy.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

/-- The constraint `h³ ≤ g² r`, written as linear inequalities in `(g, r)`. -/
def Cub (h g r : ℝ) : Prop := ∀ l : ℝ, 0 ≤ l → 3 * l ^ 2 * h ≤ r + 2 * l ^ 3 * g

theorem Cub.nonneg {h g r : ℝ} (H : Cub h g r) : 0 ≤ r := by simpa using H 0 le_rfl

theorem Cub.mono {h g r r' : ℝ} (H : Cub h g r) (hr : r ≤ r') : Cub h g r' :=
  fun l hl ↦ (H l hl).trans (by linarith)

theorem Cub.combo {h g r g' r' s : ℝ} (H : Cub h g r) (H' : Cub h g' r') (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Cub h (g + s * (g' - g)) (r + r') := fun l hl ↦ by
  nlinarith [mul_le_mul_of_nonneg_left (H l hl) (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left (H' l hl) h0,
    mul_nonneg h0 H.nonneg, mul_nonneg (sub_nonneg.2 h1) H'.nonneg]

theorem Cub.pow_le {h g r : ℝ} (H : Cub h g r) (hh : 0 ≤ h) (hg : 0 ≤ g) : h ^ 3 ≤ g ^ 2 * r := by
  have hr := H.nonneg
  rcases hg.eq_or_lt with hg0 | hg0
  · subst hg0
    have : h = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne hh (Ne.symm hne)
      have h2 := H (r / h + 1) (by positivity)
      have h4 : 0 ≤ r / h := by positivity
      have h5 : r / h * h = r := by field_simp
      nlinarith [mul_nonneg h4 h4, mul_nonneg (mul_nonneg h4 h4) hh]
    simp [this]
  · have := H (h / g) (by positivity)
    have h2 : 3 * (h / g) ^ 2 * h * g ^ 2 = 3 * h ^ 3 := by field_simp
    have h4 : 2 * (h / g) ^ 3 * g * g ^ 2 = 2 * h ^ 3 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg g)]

/-- Hölder's inequality `(∫ K r)³ ≤ (∫ K)² ∫ K r³`. -/
theorem cub_integral {X : Type*} [MeasurableSpace X] {m : Measure X} {K r : X → ℝ}
    (hK : ∀ᵐ x ∂m, 0 ≤ K x) (hr : ∀ᵐ x ∂m, 0 ≤ r x)
    (h0 : Integrable K m) (h1 : Integrable (fun x ↦ K x * r x) m) (h3 : Integrable (fun x ↦ K x * r x ^ 3) m) :
    Cub (∫ x, K x * r x ∂m) (∫ x, K x ∂m) (∫ x, K x * r x ^ 3 ∂m) := by
  intro l hl
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h3 (h0.const_mul _)]
  refine integral_mono_ae (h1.const_mul _) (h3.add (h0.const_mul _)) ?_
  filter_upwards [hK, hr] with x h h'
  have : 0 ≤ (r x - l) ^ 2 * (r x + 2 * l) := by positivity
  change 3 * l ^ 2 * (K x * r x) ≤ K x * r x ^ 3 + 2 * l ^ 3 * K x
  nlinarith [mul_nonneg h this]

/-- The average of `f` over the window of radius `η` around `s`. -/
noncomputable def avg (η : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := (2 * η)⁻¹ * ∫ u in (s - η)..(s + η), f u

section avg

variable {η : ℝ} {f g : ℝ → ℝ}

theorem continuous_avg (hf : ∀ a b, IntervalIntegrable f volume a b) : Continuous (avg η f) := by
  have h : avg η f = fun s ↦ (2 * η)⁻¹ * ((∫ u in (0 : ℝ)..(s + η), f u) - ∫ u in (0 : ℝ)..(s - η), f u) := by
    funext s; rw [avg, intervalIntegral.integral_interval_sub_left (hf _ _) (hf _ _)]
  have hc := intervalIntegral.continuous_primitive hf 0
  rw [h]
  exact continuous_const.mul ((hc.comp (by fun_prop : Continuous fun s : ℝ ↦ s + η)).sub
    (hc.comp (by fun_prop : Continuous fun s : ℝ ↦ s - η)))

theorem avg_mono (hη : 0 < η) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) (h : ∀ᵐ t, f t ≤ g t) (s : ℝ) : avg η f s ≤ avg η g s :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae (by linarith) (hf _ _) (hg _ _) h)
    (by positivity)

theorem avg_const (hη : 0 < η) (c s : ℝ) : avg η (fun _ ↦ c) s = c := by
  rw [avg, intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring

theorem avg_add (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) (s : ℝ) :
    avg η (fun t ↦ f t + g t) s = avg η f s + avg η g s := by
  rw [avg, intervalIntegral.integral_add (hf _ _) (hg _ _), mul_add]; rfl

theorem avg_const_mul (c s : ℝ) : avg η (fun t ↦ c * f t) s = c * avg η f s := by
  rw [avg, intervalIntegral.integral_const_mul, avg]; ring

theorem avg_sub (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) (s : ℝ) :
    avg η (fun t ↦ f t - g t) s = avg η f s - avg η g s := by
  rw [avg, intervalIntegral.integral_sub (hf _ _) (hg _ _), mul_sub]; rfl

theorem sq_avg_le (hη : 0 < η) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hf2 : ∀ a b, IntervalIntegrable (fun t ↦ f t ^ 2) volume a b) (s : ℝ) :
    avg η f s ^ 2 ≤ avg η (fun t ↦ f t ^ 2) s := by
  have h := avg_mono hη (f := fun t ↦ 2 * avg η f s * f t) (g := fun t ↦ f t ^ 2 + avg η f s ^ 2)
    (fun a b ↦ (hf a b).const_mul _) (fun a b ↦ (hf2 a b).add intervalIntegrable_const)
    (ae_of_all _ fun t ↦ by nlinarith [sq_nonneg (f t - avg η f s)]) s
  rw [avg_const_mul, avg_add hf2 (fun _ _ ↦ intervalIntegrable_const), avg_const hη] at h
  nlinarith

theorem Cub.avg {h : ℝ} {r : ℝ → ℝ} (hη : 0 < η) (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hr : ∀ a b, IntervalIntegrable r volume a b) (H : ∀ᵐ t, Cub h (g t) (r t)) (s : ℝ) :
    Cub h (Hciz.avg η g s) (Hciz.avg η r s) := fun l hl ↦ by
  have := avg_mono hη (f := fun _ ↦ 3 * l ^ 2 * h) (g := fun t ↦ r t + 2 * l ^ 3 * g t)
    (fun _ _ ↦ intervalIntegrable_const) (fun a b ↦ (hr a b).add ((hg a b).const_mul _))
    (H.mono fun t ht ↦ ht l hl) s
  rwa [avg_const hη, avg_add hr (fun a b ↦ (hg a b).const_mul _), avg_const_mul] at this

/-- Averaging and rescaling time do not increase an integral. -/
theorem integral_avg_le (hη : 0 < η) (hf : ∀ a b, IntervalIntegrable f volume a b) (h0 : ∀ᵐ t, 0 ≤ f t) :
    (1 + 4 * η) * ∫ t in (0 : ℝ)..1, avg η f ((1 + 4 * η) * t - 2 * η) ≤
      ∫ t in (-(3 * η))..(1 + 3 * η), f t := by
  have hL : (1 + 4 * η) ≠ 0 := by positivity
  set R : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, f u with hR
  have hc : Continuous R := intervalIntegral.continuous_primitive hf 0
  have hRs : ∀ a b, R b - R a = ∫ u in a..b, f u := fun a b ↦
    intervalIntegral.integral_interval_sub_left (hf _ _) (hf _ _)
  have hm : Monotone R := fun a b hab ↦ by
    have := intervalIntegral.integral_nonneg_of_ae hab h0
    rw [← hRs] at this; linarith
  have hsub := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1) (avg η f) hL (2 * η)
  rw [hsub, smul_eq_mul, mul_inv_cancel_left₀ hL]
  have hii : ∀ a b, IntervalIntegrable R volume a b := fun a b ↦ hc.intervalIntegrable a b
  have h1 : ∀ s, avg η f s = (2 * η)⁻¹ * (R (s + η) - R (s - η)) := fun s ↦ by rw [hRs]; rfl
  have hc1 : Continuous fun s ↦ R (s + η) := hc.comp (by fun_prop)
  have hc2 : Continuous fun s ↦ R (s - η) := hc.comp (by fun_prop)
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_sub_right, ← hRs]
  have e : (∫ x in ((1 + 4 * η) * 0 - 2 * η + η)..((1 + 4 * η) * 1 - 2 * η + η), R x) -
      ∫ x in ((1 + 4 * η) * 0 - 2 * η - η)..((1 + 4 * η) * 1 - 2 * η - η), R x =
      (∫ x in (1 + η)..(1 + 3 * η), R x) - ∫ x in (-(3 * η))..(-η), R x := by
    rw [intervalIntegral.integral_interval_sub_interval_comm (hii _ _) (hii _ _) (hii _ _),
      intervalIntegral.integral_symm ((1 + 4 * η) * 0 - 2 * η - η),
      intervalIntegral.integral_symm ((1 + 4 * η) * 1 - 2 * η - η)]
    ring_nf
  rw [e]
  have b1 : ∫ x in (1 + η)..(1 + 3 * η), R x ≤ 2 * η * R (1 + 3 * η) := by
    refine (intervalIntegral.integral_mono_on (g := fun _ ↦ R (1 + 3 * η)) (by linarith) (hii _ _)
      intervalIntegrable_const fun x hx ↦ hm hx.2).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have b2 : 2 * η * R (-(3 * η)) ≤ ∫ x in (-(3 * η))..(-η), R x := by
    refine (le_of_eq ?_).trans (intervalIntegral.integral_mono_on (f := fun _ ↦ R (-(3 * η))) (by linarith)
      intervalIntegrable_const (hii _ _) fun x hx ↦ hm hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

end avg

/-- Paths `P i` with velocities `p i`, at rest at `a i` before time `-η` and at `b i` after time `1 + η`,
whose gaps satisfy the cubic constraint, give a competitor for the discrete problem. -/
theorem discreteJ_le_of_path {N : ℕ} {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) {a b : ℕ → ℝ}
    {P p r : ℕ → ℝ → ℝ}
    (hp : ∀ i ∈ Finset.Icc 1 N, ∀ a b, IntervalIntegrable (p i) volume a b)
    (hp2 : ∀ i ∈ Finset.Icc 1 N, ∀ a b, IntervalIntegrable (fun t ↦ p i t ^ 2) volume a b)
    (hP : ∀ i ∈ Finset.Icc 1 N, ∀ s t, P i t - P i s = ∫ u in s..t, p i u)
    (hPa : ∀ i ∈ Finset.Icc 1 N, ∀ t ≤ -η, P i t = a i)
    (hPb : ∀ i ∈ Finset.Icc 1 N, ∀ t, 1 + η ≤ t → P i t = b i)
    (hr : ∀ i ∈ Finset.Ico 1 N, ∀ a b, IntervalIntegrable (r i) volume a b)
    (hle : ∀ i ∈ Finset.Ico 1 N, ∀ᵐ t, P i t ≤ P (i + 1) t)
    (hcub : ∀ i ∈ Finset.Ico 1 N, ∀ᵐ t, Cub (1 / (N + 1)) (P (i + 1) t - P i t) (r i t)) :
    discreteJ N ε a b ≤ ENNReal.ofReal (1 / (2 * N) *
      ((1 + 4 * η) * (∑ i ∈ Finset.Icc 1 N, ∫ t in (-(3 * η))..(1 + 3 * η), p i t ^ 2) +
        Real.pi ^ 2 / 3 * (N + 1) * ∑ i ∈ Finset.Ico 1 N, ∫ t in (-(3 * η))..(1 + 3 * η), r i t)) := by
  set L := 1 + 4 * η with hL
  have hL1 : 1 ≤ L := by linarith
  have hPc : ∀ i ∈ Finset.Icc 1 N, Continuous (P i) := fun i hi ↦ by
    have : P i = fun t ↦ P i 0 + ∫ u in (0 : ℝ)..t, p i u := by
      funext t; rw [← hP i hi 0 t]; ring
    rw [this]; exact continuous_const.add (intervalIntegral.continuous_primitive (hp i hi) 0)
  have hPi : ∀ i ∈ Finset.Icc 1 N, ∀ a b, IntervalIntegrable (P i) volume a b :=
    fun i hi a b ↦ (hPc i hi).intervalIntegrable a b
  have hτ : Continuous fun t : ℝ ↦ L * t - 2 * η := by fun_prop
  have hvc : ∀ i ∈ Finset.Icc 1 N, Continuous fun t ↦ L * avg η (p i) (L * t - 2 * η) :=
    fun i hi ↦ continuous_const.mul ((continuous_avg (hp i hi)).comp hτ)
  have hsucc : ∀ i ∈ Finset.Ico 1 N, i ∈ Finset.Icc 1 N ∧ i + 1 ∈ Finset.Icc 1 N := fun i hi ↦ by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega
  have hderiv : ∀ i ∈ Finset.Icc 1 N, ∀ t,
      HasDerivAt (fun t ↦ avg η (P i) (L * t - 2 * η)) (L * avg η (p i) (L * t - 2 * η)) t := by
    intro i hi t
    have hq : ∀ s, HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, P i u) (P i s) s := fun s ↦
      ((hPc i hi).integral_hasStrictDerivAt 0 s).hasDerivAt
    have hl : ∀ c, HasDerivAt (fun t : ℝ ↦ L * t - 2 * η + c) L t := fun c ↦ by
      simpa using (((hasDerivAt_id t).const_mul L).sub_const (2 * η)).add_const c
    have := (((hq _).comp t (hl η)).sub ((hq _).comp t (hl (-η)))).const_mul (2 * η)⁻¹
    convert this using 1
    · funext s
      simp only [avg, Pi.sub_apply, Function.comp_apply]
      rw [intervalIntegral.integral_interval_sub_left (hPi i hi _ _) (hPi i hi _ _), sub_eq_add_neg _ η]
    · rw [avg, ← hP i hi, sub_eq_add_neg _ η]; ring
  have hadm : IsDiscreteAdmissible N a b (fun i t ↦ avg η (P i) (L * t - 2 * η))
      (fun i t ↦ L * avg η (p i) (L * t - 2 * η)) := by
    refine ⟨fun i hi ↦ (hvc i hi).continuousOn, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi t _ ↦ ?_,
      fun i hi t _ ↦ ?_⟩
    · refine Eq.trans ?_ (avg_const hη (a i) (L * 0 - 2 * η))
      unfold avg; congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ hPa i hi u ?_
      rw [uIcc_of_le (by linarith)] at hu; linarith [hu.2]
    · refine Eq.trans ?_ (avg_const hη (b i) (L * 1 - 2 * η))
      unfold avg; congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ hPb i hi u ?_
      rw [uIcc_of_le (by linarith)] at hu; linarith [hu.1]
    · exact avg_mono hη (hPi i (hsucc i hi).1) (hPi _ (hsucc i hi).2) (hle i hi) _
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv i hi s)
        ((hvc i hi).intervalIntegrable _ _)]
      ring
  refine (iInf₂_le_of_le _ _ (iInf_le _ hadm)).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold discreteEnergy
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hA : Continuous fun t ↦ avg η (fun u ↦ p i u ^ 2) (L * t - 2 * η) :=
      (continuous_avg (hp2 i hi)).comp hτ
    calc ∫ t in (0 : ℝ)..1, (L * avg η (p i) (L * t - 2 * η)) ^ 2
        ≤ ∫ t in (0 : ℝ)..1, L * (L * avg η (fun u ↦ p i u ^ 2) (L * t - 2 * η)) := by
          refine intervalIntegral.integral_mono_on zero_le_one (((hvc i hi).pow 2).intervalIntegrable _ _)
            ((continuous_const.mul (continuous_const.mul hA)).intervalIntegrable _ _) fun t _ ↦ ?_
          have := sq_avg_le hη (hp i hi) (hp2 i hi) (L * t - 2 * η)
          rw [mul_pow, ← mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_left this (sq_nonneg L)
      _ = L * (L * ∫ t in (0 : ℝ)..1, avg η (fun u ↦ p i u ^ 2) (L * t - 2 * η)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (integral_avg_le hη (hp2 i hi) (ae_of_all _ fun t ↦ sq_nonneg _)) (by linarith)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨h1, h2⟩ := hsucc i hi
    have hA : Continuous fun t ↦ avg η (r i) (L * t - 2 * η) := (continuous_avg (hr i hi)).comp hτ
    have hr0 : ∀ᵐ t, 0 ≤ r i t := (hcub i hi).mono fun t ht ↦ ht.nonneg
    have hn : (0 : ℝ) < N + 1 := by positivity
    have hpt : ∀ t, Real.pi ^ 2 / (3 * (N + 1) ^ 2) *
        ((avg η (P (i + 1)) (L * t - 2 * η) - avg η (P i) (L * t - 2 * η) + ε / (N + 1)) ^ 2)⁻¹ ≤
        Real.pi ^ 2 / 3 * (N + 1) * avg η (r i) (L * t - 2 * η) := by
      intro t
      set g := avg η (P (i + 1)) (L * t - 2 * η) - avg η (P i) (L * t - 2 * η)
      set R := avg η (r i) (L * t - 2 * η)
      have hg : 0 ≤ g := sub_nonneg.2 (avg_mono hη (hPi i h1) (hPi _ h2) (hle i hi) _)
      have hc : Cub (1 / (N + 1)) g R := by
        have := Cub.avg hη (fun a b ↦ (hPi _ h2 a b).sub (hPi i h1 a b)) (hr i hi) (hcub i hi) (L * t - 2 * η)
        have e := avg_sub (η := η) (hPi _ h2) (hPi i h1) (L * t - 2 * η)
        rwa [e] at this
      have hc' := hc.pow_le (by positivity) hg
      have hg0 : 0 < g := by
        refine lt_of_le_of_ne hg fun h ↦ ?_
        rw [← h] at hc'
        have : (0 : ℝ) < (1 / (N + 1)) ^ 3 := by positivity
        linarith
      have h3 : ((g + ε / (N + 1)) ^ 2)⁻¹ ≤ (N + 1) ^ 3 * R := by
        refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ hg
          (le_add_of_nonneg_right (by positivity : 0 ≤ ε / (N + 1))) 2)).trans ?_
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : (N + 1 : ℝ) ^ 3 * (1 / (N + 1)) ^ 3 = 1 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hc' (by positivity : (0 : ℝ) ≤ (N + 1) ^ 3)]
      calc _ ≤ Real.pi ^ 2 / (3 * (N + 1) ^ 2) * ((N + 1) ^ 3 * R) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by field_simp
    have hy : ∀ j ∈ Finset.Icc 1 N, Continuous fun t ↦ avg η (P j) (L * t - 2 * η) :=
      fun j hj ↦ (continuous_avg (hPi j hj)).comp hτ
    have hint : Continuous fun t ↦ Real.pi ^ 2 / 3 * (N + 1 : ℝ) * avg η (r i) (L * t - 2 * η) :=
      continuous_const.mul hA
    have hnn : ∀ t, 0 ≤ avg η (r i) (L * t - 2 * η) := fun t ↦ by
      have := avg_mono hη (f := fun _ ↦ 0) (fun _ _ ↦ intervalIntegrable_const) (hr i hi) hr0 (L * t - 2 * η)
      rwa [avg_const hη] at this
    refine (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ?_ (hint.intervalIntegrable _ _)
      fun t _ ↦ hpt t).trans ?_
    · refine IntervalIntegrable.mono_fun (hint.intervalIntegrable _ _) ?_ (ae_of_all _ fun t ↦ ?_)
      · have := ((((hy _ h2).sub (hy _ h1)).add
          (continuous_const (y := ε / (N + 1 : ℝ)))).measurable.pow_const 2).inv.const_mul
            (Real.pi ^ 2 / (3 * (N + 1 : ℝ) ^ 2))
        exact this.aestronglyMeasurable
      · change ‖_‖ ≤ ‖Real.pi ^ 2 / 3 * (N + 1 : ℝ) * avg η (r i) (L * t - 2 * η)‖
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (mul_nonneg (by positivity) (hnn t))]
        exact hpt t
    · rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, avg η (r i) (L * t - 2 * η) :=
        intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hnn t
      exact (le_mul_of_one_le_left h0 hL1).trans (integral_avg_le hη (hr i hi) hr0)

end Hciz
