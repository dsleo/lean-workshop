import ShallowRelu.Flow
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Existence of gradient flows

The slopes are smoothed, the smooth equation is solved globally, and the limit is taken with the theorem of
Arzelà and Ascoli. For orthogonal inputs, neurons are switched off one after the other when they die.
-/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace NNReal

namespace ShallowRelu

variable {ι : Type*} [Fintype ι] {p d : ℕ} {x : ι → Vec d} {y : ι → ℝ}

section Field

/-- The residual when `σ(z)` is replaced by `s z`. -/
noncomputable def gres (x : ι → Vec d) (y : ι → ℝ) (θ : Params p d) (s : Fin p → ι → ℝ) (i : ι) : ℝ :=
  y i - 1 / p * ∑ j, (θ j).1 * (s j i * ⟪(θ j).2, x i⟫_ℝ)

/-- The velocity when `σ(z)` is replaced by `s z`. -/
noncomputable def gvel (x : ι → Vec d) (y : ι → ℝ) (θ : Params p d) (s : Fin p → ι → ℝ) :
    Params p d := fun j ↦
  ((1 / Fintype.card ι) * ∑ i, gres x y θ s i * (s j i * ⟪(θ j).2, x i⟫_ℝ),
    ((θ j).1 / Fintype.card ι) • ∑ i, (gres x y θ s i * s j i) • x i)

theorem gvel_eq {θ : Params p d} {s : Fin p → ι → ℝ} (h : IsReluSlope x θ s) :
    gvel x y θ s = velocity x y θ s := by
  have : gres x y θ s = residual x y θ := by
    ext i; simp only [gres, residual, network, slope_mul h]
  ext1 j
  simp only [gvel, velocity, this, slope_mul h]

theorem gvel_continuous :
    Continuous fun q : Params p d × (Fin p → ι → ℝ) ↦ gvel x y q.1 q.2 := by
  unfold gvel gres; fun_prop

theorem near_of_continuous {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetricSpace Z] {F : X × Y → Z} (hF : Continuous F) {K : Set Y} (hK : IsCompact K) (a : X)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in 𝓝 a, ∀ s ∈ K, dist (F (b, s)) (F (a, s)) < ε := by
  refine hK.eventually_forall_of_forall_eventually
    (P := fun b s ↦ dist (F (b, s)) (F (a, s)) < ε) fun s _ ↦ ?_
  have h3 : Continuous fun q : X × Y ↦ dist (F (q.1, q.2)) (F (a, q.2)) := by fun_prop
  have h4 := h3.tendsto (a, s)
  rw [dist_self] at h4
  exact h4.eventually (gt_mem_nhds hε)

theorem gvel_near (θ₀ : Params p d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ s ∈ Icc (0 : Fin p → ι → ℝ) 1, dist (gvel x y θ s) (gvel x y θ₀ s) < ε :=
  near_of_continuous (gvel_continuous (x := x) (y := y)) isCompact_Icc θ₀ hε

/-- `‖θ‖²`. -/
noncomputable def sz (θ : Params p d) : ℝ := ∑ j, ((θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2)

theorem sz_nonneg (θ : Params p d) : 0 ≤ sz θ := by unfold sz; positivity

theorem norm_le_sqrt_sz (θ : Params p d) : ‖θ‖ ≤ √(sz θ) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ ?_
  have h : (θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2 ≤ sz θ :=
    Finset.single_le_sum (f := fun j ↦ (θ j).1 ^ 2 + ‖(θ j).2‖ ^ 2) (fun j _ ↦ by positivity)
      (Finset.mem_univ j)
  rw [Prod.norm_def]
  refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
  · rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖(θ j).2‖]
  · nlinarith [sq_nonneg (θ j).1]

/-- The growth rate of `‖θ‖²`. -/
noncomputable def growth (p : ℕ) (y : ι → ℝ) : ℝ := p / Fintype.card ι * ∑ i, y i ^ 2

theorem growth_nonneg : 0 ≤ growth p y := by unfold growth; positivity

theorem inner_gvel_le (hp : 0 < p) (θ : Params p d) (s : Fin p → ι → ℝ) :
    ∑ j, (2 * (θ j).1 * (gvel x y θ s j).1 + 2 * ⟪(θ j).2, (gvel x y θ s j).2⟫_ℝ) ≤ growth p y := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set S : ι → ℝ := fun i ↦ ∑ j, (θ j).1 * (s j i * ⟪(θ j).2, x i⟫_ℝ) with hS
  have h1 : ∀ j, 2 * (θ j).1 * (gvel x y θ s j).1 + 2 * ⟪(θ j).2, (gvel x y θ s j).2⟫_ℝ =
      ∑ i, 1 / Fintype.card ι * (4 * gres x y θ s i) * ((θ j).1 * (s j i * ⟪(θ j).2, x i⟫_ℝ)) := by
    intro j
    simp only [gvel, inner_smul_right, inner_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm, growth, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  have h2 : 4 * gres x y θ s i * S i ≤ p * y i ^ 2 := by
    have : p * y i ^ 2 - 4 * gres x y θ s i * S i = 1 / p * (p * y i - 2 * S i) ^ 2 := by
      simp only [gres, hS]; field_simp; ring
    have : 0 ≤ 1 / (p : ℝ) * (p * y i - 2 * S i) ^ 2 := by positivity
    linarith
  calc _ = 1 / Fintype.card ι * (4 * gres x y θ s i * S i) := by ring
    _ ≤ 1 / Fintype.card ι * (p * y i ^ 2) := by gcongr
    _ = _ := by ring

open Classical in
/-- Smoothed slopes; the pairs in `A` are switched off. -/
noncomputable def slopeN (x : ι → Vec d) (A : Finset (Fin p × ι)) (N : ℝ) (θ : Params p d) :
    Fin p → ι → ℝ := fun j i ↦
  if (j, i) ∈ A then 0 else Real.smoothTransition (N * ⟪(θ j).2, x i⟫_ℝ)

theorem slopeN_mem (A : Finset (Fin p × ι)) (N : ℝ) (θ : Params p d) :
    slopeN x A N θ ∈ Icc (0 : Fin p → ι → ℝ) 1 := by
  refine ⟨fun j i ↦ ?_, fun j i ↦ ?_⟩ <;> simp only [slopeN] <;> split_ifs <;>
    simp [Real.smoothTransition.nonneg, Real.smoothTransition.le_one]

theorem act_contDiff (v : Vec d) (j : Fin p) :
    ContDiff ℝ 1 fun θ : Params p d ↦ ⟪(θ j).2, v⟫_ℝ :=
  ContDiff.inner ℝ (by fun_prop) contDiff_const

theorem sz_contDiff : ContDiff ℝ 1 (sz : Params p d → ℝ) := by
  unfold sz
  exact ContDiff.sum fun j _ ↦ ContDiff.add (by fun_prop) (ContDiff.norm_sq ℝ (by fun_prop))

theorem field_contDiff (A : Finset (Fin p × ι)) (N : ℝ) :
    ContDiff ℝ 1 fun θ : Params p d ↦ gvel x y θ (slopeN x A N θ) := by
  have hs : ∀ j i, ContDiff ℝ 1 fun θ : Params p d ↦ slopeN x A N θ j i := by
    intro j i
    simp only [slopeN]
    split_ifs
    · exact contDiff_const
    · exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (act_contDiff _ _))
  have hr : ∀ i, ContDiff ℝ 1 fun θ : Params p d ↦ gres x y θ (slopeN x A N θ) i := by
    intro i
    have := fun j ↦ hs j i
    have := fun j ↦ act_contDiff (p := p) (x i) j
    unfold gres
    fun_prop
  refine contDiff_pi.2 fun j ↦ ContDiff.prodMk ?_ ?_
  · have := hs j; have := fun i ↦ act_contDiff (p := p) (x i) j; fun_prop
  · have := hs j; fun_prop

theorem hasDerivAt_sz {θ : ℝ → Params p d} {v : Params p d} {t : ℝ} (h : HasDerivAt θ v t) :
    HasDerivAt (fun t ↦ sz (θ t)) (∑ j, (2 * (θ t j).1 * (v j).1 + 2 * ⟪(θ t j).2, (v j).2⟫_ℝ)) t := by
  unfold sz
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hj := hasDerivAt_pi.1 h j
  have h1 : HasDerivAt (fun t ↦ (θ t j).1) (v j).1 t := hj.fst
  have h2 : HasDerivAt (fun t ↦ (θ t j).2) (v j).2 t := hj.snd
  refine ((h1.fun_pow 2).fun_add h2.norm_sq).congr_deriv ?_
  norm_num

theorem exists_approx (hp : 0 < p) (A : Finset (Fin p × ι)) (θ₀ : Params p d) (N : ℕ) :
    ∃ (θ : ℝ → Params p d) (c : ℝ → ℝ), θ 0 = θ₀ ∧
      (∀ t, HasDerivAt θ (c t • gvel x y (θ t) (slopeN x A (N + 1) (θ t))) t) ∧ Continuous c ∧
      (∀ t, 0 ≤ c t ∧ c t ≤ 1) ∧ (∀ t, 0 ≤ t → sz (θ t) ≤ sz θ₀ + growth p y * t) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ N → c t = 1 := by
  set R := sz θ₀ + growth p y * N + 1
  have hR : 0 < R := by
    have := sz_nonneg θ₀; have := growth_nonneg (p := p) (y := y); positivity
  set c : Params p d → ℝ := fun θ ↦ Real.smoothTransition (2 - sz θ / R)
  have hsz : ContDiff ℝ 1 (sz : Params p d → ℝ) := sz_contDiff
  have hc : ContDiff ℝ 1 c :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (hsz.div_const R))
  set v : Params p d → Params p d := fun θ ↦ c θ • gvel x y θ (slopeN x A (N + 1) θ)
  have hv : ContDiff ℝ 1 v := hc.smul (field_contDiff A _)
  have hsupp : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Params p d) √(2 * R)) fun θ hθ ↦ ?_
    rw [mem_closedBall_zero_iff]
    refine (norm_le_sqrt_sz θ).trans (Real.sqrt_le_sqrt ?_)
    by_contra hlt
    rw [not_le] at hlt
    refine hθ ?_
    simp only [v, c]
    rw [Real.smoothTransition.zero_of_nonpos, zero_smul]
    rw [sub_nonpos, le_div_iff₀ hR]; exact hlt.le
  obtain ⟨K, hK⟩ := hv.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  set θ := ODE.globalSolution v hK θ₀
  have hd : ∀ t, HasDerivAt θ (v (θ t)) t := ODE.hasDerivAt_globalSolution v hK θ₀
  have h0 : θ 0 = θ₀ := ODE.globalSolution_zero v hK θ₀
  have hc01 : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1 := fun θ ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hgrow : ∀ t, 0 ≤ t → sz (θ t) ≤ sz θ₀ + growth p y * t := by
    intro t ht
    have hanti : Antitone fun t ↦ sz (θ t) - growth p y * t := by
      refine antitone_of_hasDerivAt_nonpos
        (fun t ↦ (hasDerivAt_sz (hd t)).fun_sub ((hasDerivAt_id t).const_mul _)) fun t ↦ ?_
      have h1 := inner_gvel_le (x := x) (y := y) hp (θ t) (slopeN x A (N + 1) (θ t))
      have h2 : ∑ j, (2 * (θ t j).1 * (v (θ t) j).1 + 2 * ⟪(θ t j).2, (v (θ t) j).2⟫_ℝ) =
          c (θ t) * ∑ j, (2 * (θ t j).1 * (gvel x y (θ t) (slopeN x A (N + 1) (θ t)) j).1 +
            2 * ⟪(θ t j).2, (gvel x y (θ t) (slopeN x A (N + 1) (θ t)) j).2⟫_ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [v, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]
        ring
      have h3 := mul_le_mul_of_nonneg_left h1 (hc01 (θ t)).1
      have h4 := mul_le_mul_of_nonneg_right (hc01 (θ t)).2 (growth_nonneg (p := p) (y := y))
      simp only [Pi.zero_apply]
      rw [h2]; linarith
    have := hanti ht
    simp only [h0, mul_zero, sub_zero] at this
    linarith
  refine ⟨θ, fun t ↦ c (θ t), h0, hd, ?_, fun t ↦ hc01 _, hgrow, fun t ht htN ↦ ?_⟩
  · exact hc.continuous.comp (continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt)
  · refine Real.smoothTransition.one_of_one_le ?_
    have h1 : sz (θ t) ≤ R := (hgrow t ht).trans (by
      have := mul_le_mul_of_nonneg_left htN (growth_nonneg (p := p) (y := y))
      simp only [R]; linarith)
    have : sz (θ t) / R ≤ 1 := (div_le_one hR).2 h1
    linarith

end Field

/-- Locally Lipschitz solutions of the inclusion, with the pairs of `A` inactive. -/
structure Sol (x : ι → Vec d) (y : ι → ℝ) (A : Finset (Fin p × ι)) (θ : ℝ → Params p d) : Prop where
  lip (T : ℝ) : ∃ K : ℝ≥0, LipschitzOnWith K θ (Icc 0 T)
  dead (t : ℝ) (ht : 0 ≤ t) (q) (hq : q ∈ A) : ⟪(θ t q.1).2, x q.2⟫_ℝ ≤ 0
  ode : ∀ᵐ t, 0 < t → ∃ s, IsReluSlope x (θ t) s ∧ HasDerivAt θ (velocity x y (θ t) s) t

theorem Sol.continuousOn {A : Finset (Fin p × ι)} {θ : ℝ → Params p d} (h : Sol x y A θ) :
    ContinuousOn θ (Ici 0) := by
  intro t ht
  obtain ⟨K, hK⟩ := h.lip (t + 1)
  refine (hK.continuousOn t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

theorem Sol.exists_flow {A : Finset (Fin p × ι)} {θ : ℝ → Params p d} (h : Sol x y A θ) :
    ∃ s, IsGradientFlow x y θ s := by
  classical
  refine ⟨fun t ↦ if h : ∃ s, IsReluSlope x (θ t) s ∧ HasDerivAt θ (velocity x y (θ t) s) t then
    h.choose else paperSlope x (θ t), fun j T hT ↦ ?_, fun t _ ↦ ?_, ?_⟩
  · obtain ⟨K, hK⟩ := h.lip T
    have : LipschitzOnWith (1 * K) (fun t ↦ θ t j) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (LipschitzWith.eval j).comp_lipschitzOnWith hK
    exact this.absolutelyContinuousOnInterval
  · split_ifs with h1
    · exact h1.choose_spec.1
    · exact paperSlope_isReluSlope _
  · filter_upwards [h.ode] with t h1 ht j
    have h2 := h1 ht
    simp only [dite_eq_left h2]
    exact hasDerivAt_pi.1 h2.choose_spec.2 j

/-- The set of admissible velocities is compact and convex. -/
theorem admissible_convex (θ : Params p d) :
    Convex ℝ ((fun s ↦ velocity x y θ s) '' {s | IsReluSlope x θ s}) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ a b ha hb hab
  refine ⟨a • s + b • s', fun j i ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hs j i
    obtain ⟨h1', h2', h3', h4'⟩ := hs' j i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by positivity, by nlinarith, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h3 h, h3' h]; linarith
    · rw [h4 h, h4' h]; ring
  · ext1 j
    simp only [velocity, Pi.add_apply, Pi.smul_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine Prod.ext ?_ ?_
    · simp only
      rw [← add_mul, hab, one_mul]
    · simp only
      rw [smul_comm a, smul_comm b, ← smul_add]
      congr 1
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1; ring

theorem admissible_closed (θ : Params p d) :
    IsClosed ((fun s ↦ velocity x y θ s) '' {s | IsReluSlope x θ s}) := by
  have h1 : IsClosed {s : Fin p → ι → ℝ | IsReluSlope x θ s} := by
    simp only [IsReluSlope, ofPred_forall, ofPred_and]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ ?_
    refine (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_iInter fun _ ↦
        isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun _ ↦
        isClosed_eq (by fun_prop) (by fun_prop))))
  have h2 : IsCompact {s : Fin p → ι → ℝ | IsReluSlope x θ s} :=
    (isCompact_Icc (a := (0 : Fin p → ι → ℝ)) (b := 1)).of_isClosed_subset h1 fun s hs ↦
      ⟨fun j i ↦ (hs j i).1, fun j i ↦ (hs j i).2.1⟩
  refine (h2.image ?_).isClosed
  unfold velocity; fun_prop

/-- A curve whose derivative lies in a closed convex set has difference quotients in this set. -/
theorem quotient_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {C : Set E} (hC : Convex ℝ C) (hC' : IsClosed C) (hf' : Continuous f') {a b : ℝ}
    (hab : a < b) (hf : ∀ u, HasDerivAt f (f' u) u) (h : ∀ u ∈ Ioc a b, f' u ∈ C) :
    (b - a)⁻¹ • (f b - f a) ∈ C := by
  have h1 : ∫ u in a..b, f' u = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hf u) (hf'.intervalIntegrable _ _)
  have h2 := hC.set_average_mem hC' (μ := volume) (t := Ioc a b) (f := f') (by simp [hab])
    (by simp) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ h))
    (hf'.integrableOn_Ioc)
  rw [setAverage_eq, ← intervalIntegral.integral_of_le hab.le, h1, Real.volume_real_Ioc_of_le hab.le]
    at h2
  exact h2

set_option maxHeartbeats 2000000 in
theorem exists_sol (hp : 0 < p) (A : Finset (Fin p × ι)) (θ₀ : Params p d)
    (hA : ∀ q ∈ A, (∀ k, k ≠ q.2 → ⟪x k, x q.2⟫_ℝ = 0) ∧ ⟪(θ₀ q.1).2, x q.2⟫_ℝ ≤ 0) :
    ∃ θ, Sol x y A θ ∧ θ 0 = θ₀ := by
  choose θ c h0 hd hcc hc hsz hc1 using fun N ↦ exists_approx (x := x) (y := y) hp A θ₀ N
  have hcont : ∀ N, Continuous (θ N) := fun N ↦
    continuous_iff_continuousAt.2 fun t ↦ (hd N t).continuousAt
  -- uniform bounds
  have hM : ∀ T : ℝ, ∃ M : ℝ≥0, ∀ N, ∀ t ∈ Icc 0 T,
      ‖c N t • gvel x y (θ N t) (slopeN x A (N + 1) (θ N t))‖ ≤ M := by
    intro T
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Params p d) √(sz θ₀ + growth p y * T)).prod
      (isCompact_Icc (a := (0 : Fin p → ι → ℝ)) (b := 1))).exists_bound_of_continuousOn
        (gvel_continuous (x := x) (y := y)).continuousOn
    refine ⟨M.toNNReal, fun N t ht ↦ ?_⟩
    have h1 := hM (θ N t, slopeN x A (N + 1) (θ N t)) ⟨by
      rw [mem_closedBall_zero_iff]
      refine (norm_le_sqrt_sz _).trans (Real.sqrt_le_sqrt ((hsz N t ht.1).trans ?_))
      have := mul_le_mul_of_nonneg_left ht.2 (growth_nonneg (p := p) (y := y))
      linarith, slopeN_mem _ _ _⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc N t).1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hc N t).2).trans h1).trans (Real.le_coe_toNNReal M)
  choose M hM using hM
  have hlip : ∀ T N, LipschitzOnWith (M T) (θ N) (Icc 0 T) := fun T N ↦
    (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ (hd N t).hasDerivWithinAt) fun t ht ↦ by
        have := hM T N t ht
        exact_mod_cast this
  -- a limit along an ultrafilter
  set f : ℕ → C(ℝ, Params p d) := fun N ↦ ⟨fun t ↦ θ N (max 0 t), (hcont N).comp (by fun_prop)⟩
  have hequi : Equicontinuous fun N ↦ ⇑(f N) := by
    intro t
    refine Metric.equicontinuousAt_of_continuity_modulus
      (fun u ↦ M (|t| + 1) * dist t u) ?_ _ ?_
    · have : Continuous fun u ↦ (M (|t| + 1) : ℝ) * dist t u := by fun_prop
      simpa using this.tendsto t
    · filter_upwards [Metric.ball_mem_nhds t one_pos] with u hu N
      have hu' : |u - t| < 1 := by simpa [Real.dist_eq] using hu
      have h1 : u ≤ |t| + 1 := by linarith [(abs_lt.1 hu').2, le_abs_self t]
      refine ((hlip (|t| + 1) N).dist_le_mul (max 0 t) ⟨le_max_left _ _, max_le (by positivity)
        (by linarith [le_abs_self t])⟩ (max 0 u) ⟨le_max_left _ _, max_le (by positivity) h1⟩).trans ?_
      gcongr
      rw [Real.dist_eq, Real.dist_eq]
      rw [max_comm 0 t, max_comm 0 u]
      exact abs_max_sub_max_le_abs t u 0
  have hcomp := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
    ⟨_, isCompact_closedBall (0 : Params p d) √(sz θ₀ + growth p y * max 0 t), fun N ↦ by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_sqrt_sz _).trans (Real.sqrt_le_sqrt (hsz N _ (le_max_left _ _)))⟩
  obtain ⟨g, -, hg⟩ := hcomp.ultrafilter_le_nhds ((hyperfilter ℕ).map f) (by
    rw [le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' fun N : ℕ ↦ subset_closure (mem_range_self (f := f) N)))
  set U : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
  have hU : U ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hgt : Tendsto f U (𝓝 g) := hg
  have hjoint : ∀ t, Tendsto (fun q : ℕ × ℝ ↦ f q.1 q.2) (U ×ˢ 𝓝 t) (𝓝 (g t)) := by
    intro t
    have h1 : Tendsto (fun q : ℕ × ℝ ↦ (f q.1, q.2)) (U ×ˢ 𝓝 t) (𝓝 (g, t)) := by
      rw [nhds_prod_eq]; exact hgt.prodMap tendsto_id
    have h2 : Continuous fun q : C(ℝ, Params p d) × ℝ ↦ q.1 q.2 := by fun_prop
    exact (h2.tendsto (g, t)).comp h1
  have hpt : ∀ t, 0 ≤ t → Tendsto (fun N ↦ θ N t) U (𝓝 (g t)) := by
    intro t ht
    have h2 : Continuous fun q : C(ℝ, Params p d) ↦ q t := by fun_prop
    refine ((h2.tendsto g).comp hgt).congr fun N ↦ ?_
    simp [f, max_eq_right ht]
  have hdead : ∀ t, 0 ≤ t → ∀ q ∈ A, ⟪(g t q.1).2, x q.2⟫_ℝ ≤ 0 := by
    intro t ht q hq
    have h1 : ∀ N, ⟪(θ N t q.1).2, x q.2⟫_ℝ = ⟪(θ₀ q.1).2, x q.2⟫_ℝ := by
      intro N
      have h2 : ∀ u, HasDerivAt (fun u ↦ ⟪(θ N u q.1).2, x q.2⟫_ℝ) 0 u := by
        intro u
        have h3 : HasDerivAt (fun u ↦ (θ N u q.1).2)
            (c N u • gvel x y (θ N u) (slopeN x A (N + 1) (θ N u)) q.1).2 u :=
          (hasDerivAt_pi.1 (hd N u) q.1).snd
        refine (h3.inner ℝ (hasDerivAt_const u (x q.2))).congr_deriv ?_
        rw [inner_zero_right, zero_add, Prod.smul_snd, inner_smul_left]
        simp only [gvel]
        rw [inner_smul_left, sum_inner, Finset.sum_eq_zero, mul_zero, mul_zero]
        intro k _
        rw [inner_smul_left]
        by_cases hk : k = q.2
        · subst hk; simp [slopeN, hq]
        · rw [(hA q hq).1 k hk, mul_zero]
      have h4 := is_const_of_deriv_eq_zero (fun u ↦ (h2 u).differentiableAt)
        (fun u ↦ (h2 u).deriv) t 0
      rw [h4, h0]
    have h5 : Tendsto (fun N ↦ ⟪(θ N t q.1).2, x q.2⟫_ℝ) U (𝓝 ⟪(g t q.1).2, x q.2⟫_ℝ) :=
      ((by fun_prop : Continuous fun θ : Params p d ↦ ⟪(θ q.1).2, x q.2⟫_ℝ).tendsto _).comp (hpt t ht)
    simp only [h1] at h5
    rw [← tendsto_nhds_unique h5 tendsto_const_nhds |>.symm]
    exact (hA q hq).2
  refine ⟨g, ⟨fun T ↦ ⟨M T, ?_⟩, hdead, ?_⟩, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    exact le_of_tendsto ((hpt u hu.1).dist (hpt v hv.1))
      (Eventually.of_forall fun N ↦ (hlip T N).dist_le_mul u hu v hv)
  · -- the equation at the points of differentiability
    have hae : ∀ᵐ t, ∀ T : ℕ, t ∈ Icc (0 : ℝ) T →
        DifferentiableWithinAt ℝ g (Icc (0 : ℝ) T) t := by
      rw [ae_all_iff]
      intro T
      have hL : LipschitzOnWith (M T) g (Icc (0 : ℝ) T) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
        exact le_of_tendsto ((hpt u hu.1).dist (hpt v hv.1))
          (Eventually.of_forall fun N ↦ (hlip T N).dist_le_mul u hu v hv)
      exact hL.ae_differentiableWithinAt_of_mem
    filter_upwards [hae] with t hdt ht
    obtain ⟨T, hT⟩ := exists_nat_gt t
    have hD := ((hdt T ⟨ht.le, hT.le⟩).differentiableAt (Icc_mem_nhds ht hT)).hasDerivAt
    set V := (fun s ↦ velocity x y (g t) s) '' {s | IsReluSlope x (g t) s}
    suffices deriv g t ∈ V by
      obtain ⟨s, hs, h1⟩ := this
      exact ⟨s, hs, by rw [show velocity x y (g t) s = deriv g t from h1]; exact hD⟩
    have hVc : IsClosed V := admissible_closed (g t)
    rw [← hVc.closure_eq, Metric.closure_eq_iInter_cthickening,
      mem_iInter₂]
    intro ε hε
    -- the approximate velocities are close to `V`
    have hnear : ∀ᶠ q : ℕ × ℝ in U ×ˢ 𝓝 t,
        c q.1 q.2 • gvel x y (θ q.1 q.2) (slopeN x A (q.1 + 1) (θ q.1 q.2)) ∈
          Metric.cthickening ε V := by
      have e1 : ∀ᶠ q : ℕ × ℝ in U ×ˢ 𝓝 t, 0 < q.2 ∧ q.2 ≤ q.1 := by
        have a1 : ∀ᶠ N : ℕ in U, t + 1 ≤ (N : ℝ) :=
          hU (tendsto_natCast_atTop_atTop.eventually_ge_atTop (t + 1))
        have a2 : ∀ᶠ u : ℝ in 𝓝 t, 0 < u ∧ u < t + 1 := Ioo_mem_nhds ht (by linarith)
        filter_upwards [a1.prod_mk a2] with q hq
        exact ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩
      have e2 : ∀ᶠ q : ℕ × ℝ in U ×ˢ 𝓝 t, ∀ s ∈ Icc (0 : Fin p → ι → ℝ) 1,
          dist (gvel x y (f q.1 q.2) s) (gvel x y (g t) s) < ε := by
        exact (hjoint t).eventually (gvel_near (x := x) (y := y) (g t) hε)
      have e3 : ∀ᶠ q : ℕ × ℝ in U ×ˢ 𝓝 t, IsReluSlope x (g t) (slopeN x A (q.1 + 1) (f q.1 q.2)) := by
        have hz : ∀ j i, Tendsto (fun q : ℕ × ℝ ↦ ⟪(f q.1 q.2 j).2, x i⟫_ℝ) (U ×ˢ 𝓝 t)
            (𝓝 ⟪(g t j).2, x i⟫_ℝ) := fun j i ↦
          ((by fun_prop : Continuous fun θ : Params p d ↦ ⟪(θ j).2, x i⟫_ℝ).tendsto _).comp (hjoint t)
        have hN : Tendsto (fun q : ℕ × ℝ ↦ (q.1 : ℝ) + 1) (U ×ˢ 𝓝 t) atTop :=
          tendsto_atTop_add_const_right _ _
            (tendsto_natCast_atTop_atTop.comp (tendsto_fst.mono_right hU))
        simp only [IsReluSlope, eventually_all]
        intro j i
        have hmem : ∀ q : ℕ × ℝ, 0 ≤ slopeN x A (q.1 + 1) (f q.1 q.2) j i ∧
            slopeN x A (q.1 + 1) (f q.1 q.2) j i ≤ 1 := fun q ↦
          ⟨(slopeN_mem A _ _).1 j i, (slopeN_mem A _ _).2 j i⟩
        rcases lt_trichotomy ⟪(g t j).2, x i⟫_ℝ 0 with hlt | heq | hgt
        · filter_upwards [(hz j i).eventually (gt_mem_nhds hlt)] with q hq
          refine ⟨(hmem q).1, (hmem q).2, fun h ↦ absurd h hlt.le.not_gt, fun _ ↦ ?_⟩
          simp only [slopeN]
          split_ifs
          · rfl
          · exact Real.smoothTransition.zero_of_nonpos
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq.le)
        · refine Eventually.of_forall fun q ↦ ⟨(hmem q).1, (hmem q).2, fun h ↦ ?_, fun h ↦ ?_⟩
          · exact absurd h heq.le.not_gt
          · exact absurd h heq.ge.not_gt
        · have hnA : (j, i) ∉ A := fun hq ↦ absurd hgt (hdead t ht.le _ hq).not_gt
          filter_upwards [(hN.atTop_mul_pos hgt (hz j i)).eventually_ge_atTop 1] with q hq
          refine ⟨(hmem q).1, (hmem q).2, fun _ ↦ ?_, fun h ↦ absurd h hgt.le.not_gt⟩
          simp only [slopeN, ite_eq_right hnA]
          exact Real.smoothTransition.one_of_one_le hq
      filter_upwards [e1, e2, e3] with q h1 h2 h3
      have hfθ : f q.1 q.2 = θ q.1 q.2 := by simp [f, max_eq_right h1.1.le]
      rw [hfθ] at h2 h3
      rw [hc1 q.1 q.2 h1.1.le h1.2, one_smul]
      refine Metric.mem_cthickening_of_dist_le _ _ ε V
        (mem_image_of_mem _ (show IsReluSlope x (g t) _ from h3)) ?_
      rw [← gvel_eq h3]
      exact (h2 _ (slopeN_mem _ _ _)).le
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hnear
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hQ
    have hconv := (admissible_convex (x := x) (y := y) (g t)).cthickening ε
    have hquot : ∀ h ∈ Ioo 0 δ, h⁻¹ • (g (t + h) - g t) ∈ Metric.cthickening ε V := by
      intro h hh
      refine Metric.isClosed_cthickening.mem_of_tendsto
        (((hpt (t + h) (by linarith [hh.1])).sub (hpt t ht.le)).const_smul h⁻¹) ?_
      filter_upwards [hP] with N hN
      have := quotient_mem hconv Metric.isClosed_cthickening (f := θ N) (a := t) (b := t + h)
        ((hcc N).smul ((field_contDiff A _).continuous.comp (hcont N))) (by linarith [hh.1]) (hd N)
        fun u hu ↦ hPQ hN (hball (by
          rw [Real.dist_eq, abs_of_pos (by linarith [hu.1])]; linarith [hu.2, hh.2]))
      rwa [add_sub_cancel_left] at this
    refine Metric.isClosed_cthickening.mem_of_tendsto
      (hD.tendsto_slope_zero_right) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh using hquot h hh
  · refine tendsto_nhds_unique (hpt 0 le_rfl) ?_
    simp only [h0]; exact tendsto_const_nhds

theorem existsGradientFlow : ExistsGradientFlow := by
  intro n p d x y θ₀ hp
  obtain ⟨θ, h, h0⟩ := exists_sol (x := x) (y := y) hp ∅ θ₀ (by simp)
  obtain ⟨s, hs⟩ := h.exists_flow
  exact ⟨θ, s, hs, h0⟩

/-- Two solutions can be glued. -/
theorem Sol.glue {A A' : Finset (Fin p × ι)} {θ θ' : ℝ → Params p d} (h : Sol x y A θ)
    (h' : Sol x y A' θ') (hA : A ⊆ A') {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (h0 : θ' 0 = θ t₁) :
    Sol x y A (fun t ↦ if t ≤ t₁ then θ t else θ' (t - t₁)) := by
  refine ⟨fun T ↦ ?_, fun t ht q hq ↦ ?_, ?_⟩
  · obtain ⟨K, hK⟩ := h.lip t₁
    obtain ⟨K', hK'⟩ := h'.lip T
    refine ⟨max K K', LipschitzOnWith.of_dist_le_mul ?_⟩
    have key : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
        dist (if u ≤ t₁ then θ u else θ' (u - t₁)) (if v ≤ t₁ then θ v else θ' (v - t₁)) ≤
          (max K K' : ℝ≥0) * dist u v := by
      intro u hu v hv huv
      have g1 : (K : ℝ) ≤ (max K K' : ℝ≥0) := by exact_mod_cast le_max_left K K'
      have g2 : (K' : ℝ) ≤ (max K K' : ℝ≥0) := by exact_mod_cast le_max_right K K'
      by_cases hv1 : v ≤ t₁
      · rw [ite_eq_left hv1, ite_eq_left (huv.trans hv1)]
        refine (hK.dist_le_mul u ⟨hu.1, huv.trans hv1⟩ v ⟨hv.1, hv1⟩).trans ?_
        gcongr
      · rw [ite_eq_right hv1]
        rw [not_le] at hv1
        by_cases hu1 : u ≤ t₁
        · rw [ite_eq_left hu1]
          have e1 := hK.dist_le_mul u ⟨hu.1, hu1⟩ t₁ ⟨ht₁, le_rfl⟩
          have e2 := hK'.dist_le_mul 0 ⟨le_rfl, by linarith [hv.2]⟩ (v - t₁)
            ⟨by linarith, by linarith [hv.2]⟩
          rw [h0] at e2
          refine (dist_triangle _ (θ t₁) _).trans ((add_le_add e1 e2).trans ?_)
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          nlinarith
        · rw [ite_eq_right hu1]
          rw [not_le] at hu1
          refine (hK'.dist_le_mul (u - t₁) ⟨by linarith, by linarith [hu.2]⟩ (v - t₁)
            ⟨by linarith, by linarith [hv.2]⟩).trans ?_
          rw [dist_sub_right]
          gcongr
    intro u hu v hv
    rcases le_total u v with huv | huv
    · exact key u hu v hv huv
    · rw [dist_comm, dist_comm u v]; exact key v hv u hu huv
  · split_ifs with h1
    · exact h.dead t ht q hq
    · exact h'.dead _ (by linarith) q (hA hq)
  · have hsh : ∀ᵐ t, 0 < t - t₁ → ∃ s, IsReluSlope x (θ' (t - t₁)) s ∧
        HasDerivAt θ' (velocity x y (θ' (t - t₁)) s) (t - t₁) :=
      (measurePreserving_sub_right volume t₁).quasiMeasurePreserving.ae h'.ode
    filter_upwards [h.ode, hsh, Measure.ae_ne volume t₁] with t h1 h2 h3 ht
    rcases lt_or_gt_of_ne h3 with hlt | hgt
    · obtain ⟨s, hs, hd⟩ := h1 ht
      refine ⟨s, by simpa only [ite_eq_left hlt.le] using hs, ?_⟩
      simp only [ite_eq_left hlt.le]
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with u hu
      rw [ite_eq_left (le_of_lt hu)]
    · obtain ⟨s, hs, hd⟩ := h2 (by linarith)
      have hn : ¬ t ≤ t₁ := not_le.2 hgt
      refine ⟨s, by simpa only [ite_eq_right hn] using hs, ?_⟩
      simp only [ite_eq_right hn]
      refine (hd.comp_sub_const t t₁).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      rw [ite_eq_right (not_le.2 hu)]

theorem exists_sol_noReactivation (hp : 0 < p) (hx : OrthogonalInputs x) (m : ℕ) :
    ∀ (A : Finset (Fin p × ι)), Fintype.card (Fin p × ι) - A.card ≤ m → ∀ θ₀ : Params p d,
      (∀ q ∈ A, ⟪(θ₀ q.1).2, x q.2⟫_ℝ ≤ 0) →
      ∃ θ, Sol x y A θ ∧ NoReactivation x θ ∧ θ 0 = θ₀ := by
  classical
  induction m with
  | zero =>
    intro A hA θ₀ hθ₀
    obtain ⟨θ, h, h0⟩ := exists_sol (y := y) hp A θ₀ fun q hq ↦ ⟨fun k hk ↦ hx hk, hθ₀ q hq⟩
    have : A = Finset.univ := (Finset.card_eq_iff_eq_univ A).1
      (le_antisymm (Finset.card_le_univ A) (by omega))
    exact ⟨θ, h, fun j i t₀ t h1 h2 _ ↦ h.dead t (h1.trans h2) (j, i) (by simp [this]), h0⟩
  | succ m ih =>
    intro A hA θ₀ hθ₀
    obtain ⟨θ, h, h0⟩ := exists_sol (y := y) hp A θ₀ fun q hq ↦ ⟨fun k hk ↦ hx hk, hθ₀ q hq⟩
    set Z : Set ℝ := ⋃ q ∈ Aᶜ, {t | t ∈ Ici 0 ∧ ⟪(θ t q.1).2, x q.2⟫_ℝ ∈ Iic 0}
    by_cases hZ : Z.Nonempty
    · have hclosed : IsClosed Z := by
        refine isClosed_biUnion_finset fun q _ ↦ ?_
        have hc : ContinuousOn (fun t ↦ ⟪(θ t q.1).2, x q.2⟫_ℝ) (Ici 0) :=
          (by fun_prop : Continuous fun θ : Params p d ↦ ⟪(θ q.1).2, x q.2⟫_ℝ).comp_continuousOn
            h.continuousOn
        exact hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
      have hbdd : BddBelow Z := ⟨0, fun t ht ↦ by
        simp only [Z, mem_iUnion] at ht; obtain ⟨q, -, h1, -⟩ := ht; exact h1⟩
      have hmem := hclosed.csInf_mem hZ hbdd
      set t₁ := sInf Z
      have hbefore : ∀ t, 0 ≤ t → t < t₁ → ∀ q ∉ A, 0 < ⟪(θ t q.1).2, x q.2⟫_ℝ := by
        intro t ht hlt q hq
        by_contra hle
        refine absurd (csInf_le hbdd ?_) (not_le.2 hlt)
        simp only [Z, mem_iUnion]
        exact ⟨q, by simpa using hq, ht, not_lt.1 hle⟩
      simp only [Z, mem_iUnion] at hmem
      obtain ⟨q, hq, ht₁, hqt⟩ := hmem
      rw [Finset.mem_compl] at hq
      obtain ⟨θ', h', hr', h0'⟩ := ih (insert q A) (by
        rw [Finset.card_insert_of_notMem hq]; omega) (θ t₁) (by
        intro q' hq'
        rcases Finset.mem_insert.1 hq' with rfl | hq'
        · exact hqt
        · exact h.dead t₁ ht₁ q' hq')
      refine ⟨_, h.glue h' (Finset.subset_insert q A) ht₁ h0', ?_, ?_⟩
      · intro j i t₀ t ht₀ htt hz
        by_cases hjA : (j, i) ∈ A
        · exact (h.glue h' (Finset.subset_insert q A) ht₁ h0').dead t (ht₀.trans htt) (j, i) hjA
        simp only at hz ⊢
        by_cases h1 : t₀ ≤ t₁
        · rw [ite_eq_left h1] at hz
          have h2 : t₀ = t₁ := by
            by_contra hne
            exact absurd hz (not_le.2 (hbefore t₀ ht₀ (lt_of_le_of_ne h1 hne) (j, i) hjA))
          subst h2
          split_ifs with h3
          · rw [le_antisymm h3 htt]; exact hz
          · exact hr' j i 0 _ le_rfl (by linarith) (by rw [h0']; exact hz)
        · rw [ite_eq_right h1] at hz
          rw [not_le] at h1
          rw [ite_eq_right (by linarith)]
          exact hr' j i (t₀ - t₁) (t - t₁) (by linarith) (by linarith) hz
      · rw [ite_eq_left (show (0 : ℝ) ≤ t₁ from ht₁), h0]
    · refine ⟨θ, h, fun j i t₀ t h1 h2 h3 ↦ ?_, h0⟩
      by_cases hjA : (j, i) ∈ A
      · exact h.dead t (h1.trans h2) (j, i) hjA
      · refine absurd ⟨t₀, ?_⟩ hZ
        simp only [Z, mem_iUnion]
        exact ⟨(j, i), by simpa using hjA, h1, h3⟩

theorem existsFlowNoReactivation : ExistsFlowNoReactivation := by
  intro n p d x y θ₀ hp hx
  obtain ⟨θ, h, hr, h0⟩ := exists_sol_noReactivation (y := y) hp hx _ ∅ le_rfl θ₀ (by simp)
  obtain ⟨s, hs⟩ := h.exists_flow
  exact ⟨θ, s, hs, hr, h0⟩

end ShallowRelu
