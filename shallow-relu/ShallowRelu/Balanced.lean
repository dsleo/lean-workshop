import ShallowRelu.BalancedInit

/-!
# Conjecture 1 for balanced labels

`Conjecture1` is false when one label is alone in its class (`not_conjecture1`). If each class carries a fixed
fraction of the examples and the inputs are orthonormal, the average curvature is of order `1/√n`, from above and
from below.
-/

open MeasureTheory Filter Topology Set
open scoped Classical InnerProductSpace ENNReal

namespace ShallowRelu

/-- The probability of the unbalanced neurons is small for many examples. -/
theorem bad_small {c₀ k r K η Δ ε u L : ℝ} (hc : 0 < c₀) (hk : 0 < k) (hr : 0 < r) (hK : 0 < K) (hη : 0 < η)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hu : 1 ≤ u) (hL : L = Real.log (k * u) + 1)
    (hG : 6 * (384 * K ^ 2 * (Real.exp 1 * k) ^ 2 * (1 + r) / (η * Δ * c₀ ^ 4)) / ε ≤ u) :
    2 * Real.exp (-(c₀ * u)) * K ^ 2 / (η * Δ / (8 * Real.exp (2 * L) * (1 + u * r))) ≤ ε / 6 := by
  have hu0 : 0 < u := by linarith
  have e1 : Real.exp (2 * L) = (Real.exp 1 * k * u) ^ 2 := by
    rw [hL, show 2 * (Real.log (k * u) + 1) = (2 : ℕ) * (Real.log (k * u) + 1) by norm_num, Real.exp_nat_mul,
      Real.exp_add, Real.exp_log (by positivity)]
    ring
  have e2 : Real.exp (-(c₀ * u)) ≤ 24 / (c₀ * u) ^ 4 := by
    have := Real.pow_div_factorial_le_exp (c₀ * u) (by positivity) 4
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num)] at this
    linarith
  have e3 : 1 + u * r ≤ u * (1 + r) := by linarith
  calc _ = 16 * K ^ 2 / (η * Δ) * (Real.exp (-(c₀ * u)) * ((Real.exp 1 * k * u) ^ 2 * (1 + u * r))) := by
        rw [e1]; field_simp; norm_num
    _ ≤ 16 * K ^ 2 / (η * Δ) * (24 / (c₀ * u) ^ 4 * ((Real.exp 1 * k * u) ^ 2 * (u * (1 + r)))) := by gcongr
    _ = 384 * K ^ 2 * (Real.exp 1 * k) ^ 2 * (1 + r) / (η * Δ * c₀ ^ 4) / u := by field_simp; norm_num
    _ ≤ _ := by
        rw [div_le_iff₀ hu0]
        rw [div_le_iff₀ hε] at hG
        linarith

set_option maxHeartbeats 2000000 in
theorem balancedConjecture1 : BalancedConjecture1 := by
  intro cy Cy β hcy hyy hβ
  have hCy : 0 < Cy := hcy.trans_le hyy
  have hw : 0 < cy * √β := by positivity
  refine ⟨cy * √β / 128, by positivity, 1440 * Cy, by positivity, fun Δ K ε hΔ hK hε hε1 ↦ ?_⟩
  have hD : 0 < √Δ := Real.sqrt_pos.2 hΔ
  -- the level at which the classes are almost fitted
  obtain ⟨ρ, hρ, hρ1, hρs, hρc⟩ : ∃ ρ > 0, ρ ≤ 1 / 4 ∧ 2 * ρ * Cy ≤ 1 * (cy * √β) / 128 / 2 ∧
      4 / (1 * (cy * √β) / 128) * (2 * ρ * Cy + 2 * ρ * Cy * Cy / (1 * (cy * √β) / 128)) <
        cy / (12 * (2 * Cy)) := by
    set D := 4 / (1 * (cy * √β) / 128) * (2 * Cy + 2 * Cy * Cy / (1 * (cy * √β) / 128))
    have hD0 : 0 < D := by positivity
    refine ⟨min (1 / 4) (min (cy * √β / (512 * Cy)) (cy / (48 * Cy) / D)), by positivity, min_le_left _ _, ?_, ?_⟩
    · have h1 : min (1 / 4) (min (cy * √β / (512 * Cy)) (cy / (48 * Cy) / D)) ≤ cy * √β / (512 * Cy) :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    · have h1 : min (1 / 4) (min (cy * √β / (512 * Cy)) (cy / (48 * Cy) / D)) ≤ cy / (48 * Cy) / D :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ hD0] at h1
      have h2 : cy / (48 * Cy) < cy / (12 * (2 * Cy)) :=
        div_lt_div_of_pos_left hcy (by positivity) (by linarith)
      calc _ = min (1 / 4) (min (cy * √β / (512 * Cy)) (cy / (48 * Cy) / D)) * D := by simp only [D]; ring
        _ < _ := h1.trans_lt h2
  obtain ⟨η, hη, hη1, hηρ⟩ : ∃ η > 0, η ≤ 1 / 40 ∧ Real.exp (15 / ρ) * (10 * η) ≤ ρ / 40 := by
    refine ⟨min (1 / 40) (ρ / 400 / Real.exp (15 / ρ)), by positivity, min_le_left _ _, ?_⟩
    have h1 : min (1 / 40) (ρ / 400 / Real.exp (15 / ρ)) ≤ ρ / 400 / Real.exp (15 / ρ) := min_le_right _ _
    rw [le_div_iff₀ (Real.exp_pos _)] at h1
    linarith
  -- the size of the activations
  set k₁ := (1 + 6 * Cy / cy) / √Δ
  have hk₁ : 0 < k₁ := by positivity
  obtain ⟨η₀, hη₀, g1, g2, g3, g4, g5⟩ : ∃ η₀ > 0, η₀ ≤ 1 ∧ η₀ ≤ cy * √Δ / (6 * Cy) ∧ η₀ ≤ cy / 4 ∧
      η₀ * k₁ ≤ 5 * η * cy / Cy ∧ η₀ * (3 * Cy * k₁ / (cy * √Δ)) ≤ η / 3 := by
    refine ⟨min (min 1 (cy * √Δ / (6 * Cy))) (min (cy / 4) (min (5 * η * cy / Cy / k₁)
      (η / 3 / (3 * Cy * k₁ / (cy * √Δ))))), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
    · rw [← le_div_iff₀ hk₁]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨κ, hκ, hstart⟩ := good_start 1 η₀ (1 + 12 * Cy * 1 ^ 2 / (cy * 1 ^ 2 * √Δ)) Δ K hη₀ (by positivity)
  -- the number of examples
  set k := 48 * Cy / Δ
  set c₀ := η ^ 2 * β * cy ^ 2 / (2 * Cy ^ 2)
  set a₀ := K ^ 2 / (8 * (cy * √β))
  set G₁ := 6 * (384 * K ^ 2 * (Real.exp 1 * k) ^ 2 * (1 + Cy / cy) / (η * Δ * c₀ ^ 4)) / ε
  set G₂ := 20 * a₀ / ρ
  set G₃ := 80 * a₀ * Real.exp (15 / ρ) / ρ ^ 2
  have hk : 0 < k := by positivity
  have hc₀ : 0 < c₀ := by positivity
  have ha₀ : 0 < a₀ := by positivity
  have hG₁ : 0 < G₁ := by positivity
  have hG₂ : 0 < G₂ := by positivity
  have hG₃ : 0 < G₃ := by positivity
  obtain ⟨U, hU⟩ := exists_clock hk (1 + G₁ + G₂ + G₃)
  set r₀ := 64 * K ^ 2 / (η * Δ)
  have hr₀ : 0 < r₀ := by positivity
  refine ⟨81 * κ + 5 * (r₀ ^ 2 + r₀), by positivity, max 2 ⌈U ^ 2⌉₊,
    fun n p d ν x y hn₀ hp h hΔν hd ho hbal hp1 hdim ↦ ?_⟩
  have := h.prob
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn₀
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have hn' : (0 : ℝ) < n := by linarith
  have hx : ∀ i, ‖x i‖ = 1 := fun i ↦ le_antisymm (hd.norm_le i) (hd.le_norm i)
  have hxo : Orthonormal ℝ x := ⟨hx, ho⟩
  set u := √(n : ℝ)
  have huU : U ≤ u := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn₀))
  obtain ⟨hΛG, hΛu⟩ := hU u huU
  set Λ := Real.log (k * u) + 1 with hΛdef
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hGu : 1 + G₁ + G₂ + G₃ ≤ u := by nlinarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have huu : u * u = n := Real.mul_self_sqrt hn'.le
  -- the second moment
  set m := (∫ q, q.1 ^ 2 ∂ν) / 4
  have hm1 : Δ / 4 ≤ m := by
    have h1 : ∫ _q, Δ ∂ν ≤ ∫ q, q.1 ^ 2 ∂ν := integral_mono_ae (integrable_const _) h.sq_int.1 (by
      filter_upwards [hΔν] with q hq
      linarith [sq_nonneg ‖q.2‖])
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    simp only [m]; linarith
  have hm2 : m ≤ K ^ 2 / 4 := by have := h.sq_int.2; simp only [m]; linarith
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hm1
  -- the parameters
  set δ := η / (2 * Λ)
  have hδ : 0 < δ := by positivity
  have hδΛ : 2 * δ * Λ = η := by simp only [δ]; field_simp
  have hδη : 2 * δ ≤ η := by nlinarith
  set τ := η * Δ / (8 * Real.exp (2 * Λ) * (1 + u * (Cy / cy)))
  have hE1 : 1 ≤ Real.exp (2 * Λ) := Real.one_le_exp (by linarith)
  have hτ : 0 < τ := by positivity
  have hηm : η * (Δ / 4) ≤ η * m := mul_le_mul_of_nonneg_left hm1 hη.le
  have hτ1 : 2 * τ ≤ η * m := by
    have h1 : τ ≤ η * Δ / 8 := by
      simp only [τ]
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      have : 1 ≤ 1 + u * (Cy / cy) := by
        have : 0 < u * (Cy / cy) := by positivity
        linarith
      nlinarith
    linarith
  have hτ2 : 2 * τ * Real.exp (2 * Λ) * (u * (2 * Cy) / (2 * cy)) ≤ η * m := by
    have h1 : 2 * τ * Real.exp (2 * Λ) * (u * (2 * Cy) / (2 * cy)) =
        η * Δ / 4 * (u * (Cy / cy) / (1 + u * (Cy / cy))) := by
      simp only [τ]; field_simp; norm_num
    have h2 : u * (Cy / cy) / (1 + u * (Cy / cy)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc _ ≤ η * Δ / 4 * 1 := by rw [h1]; gcongr
      _ ≤ _ := by linarith
  have hmu : m / (2 * (cy * √β) * u) ≤ a₀ / u := by
    calc _ ≤ K ^ 2 / 4 / (2 * (cy * √β) * u) := by gcongr
      _ = _ := by simp only [a₀]; field_simp; norm_num
  have hB : m / (2 * (cy * √β) * u) ≤ ρ / 20 := by
    refine hmu.trans ?_
    have : G₂ ≤ u := by linarith
    simp only [G₂] at this
    rw [div_le_iff₀ hρ] at this
    rw [div_le_iff₀ hu0]; linarith
  have hΛm : Real.log (12 * Cy * u / m) + 1 ≤ Λ := by
    have h1 : 12 * Cy * u / m ≤ k * u := by
      rw [div_le_iff₀ hm]
      calc 12 * Cy * u = k * u * (Δ / 4) := by simp only [k]; field_simp; norm_num
        _ ≤ _ := by gcongr
    have := Real.log_le_log (by positivity) h1
    linarith
  have hγ : Real.exp (15 / ρ) * (10 * η + 2 * (m / (2 * (cy * √β) * u)) / ρ * Λ) ≤ ρ / 20 := by
    have h1 : G₃ * Λ ≤ u := by nlinarith
    have h2 : Real.exp (15 / ρ) * (2 * (a₀ / u) / ρ * Λ) ≤ ρ / 40 := by
      have e : Real.exp (15 / ρ) * (2 * (a₀ / u) / ρ * Λ) = G₃ * Λ / u * (ρ / 40) := by
        simp only [G₃]; field_simp; norm_num
      rw [e]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hu0).2 h1)
    have h3 : Real.exp (15 / ρ) * (2 * (m / (2 * (cy * √β) * u)) / ρ * Λ) ≤
        Real.exp (15 / ρ) * (2 * (a₀ / u) / ρ * Λ) := by gcongr
    rw [mul_add]; linarith
  -- the classes are large
  have hcard : ∀ σ : ℝ, σ ^ 2 = 1 → (cls y σ).Nonempty → β * n ≤ (cls y σ).card := by
    rintro σ hσ ⟨i, hi⟩
    have hi' : 0 < σ * y i := by simpa [cls] using hi
    refine (hbal i).trans ?_
    norm_cast
    refine Finset.card_le_card fun l hl ↦ ?_
    have hl' : 0 < y i * y l := by simpa using hl
    have e : y i * y l = (σ * y i) * (σ * y l) := by linear_combination (-(y i * y l)) * hσ
    rw [e] at hl'
    simpa [cls] using pos_of_mul_pos_right hl' hi'.le
  have hQ : ∀ σ : ℝ, σ ^ 2 = 1 → (cls y σ).Nonempty → β * n * cy ^ 2 ≤ ∑ i, wt y σ i := by
    intro σ hσ hne
    calc _ ≤ (cls y σ).card * cy ^ 2 := by gcongr; exact hcard σ hσ hne
      _ = ∑ _i ∈ cls y σ, cy ^ 2 := by simp
      _ ≤ ∑ i ∈ cls y σ, y i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (y i)]; exact pow_le_pow_left₀ hcy.le (hd.le_abs i) 2
      _ = _ := by simp [wt, cls, Finset.sum_filter]
  -- the good event for one class
  set A := Real.log (12 * n / ε)
  have hA0 : 0 ≤ A := Real.log_nonneg (by rw [one_le_div hε]; linarith)
  have hAp : A * max ((2 * (8 * K ^ 2) / (η * m)) ^ 2) (2 * (8 * K ^ 2) / (η * m)) ≤ p := by
    have l1 : 0 < Real.log (n / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
    have hA : A ≤ 5 * Real.log (n / ε) := by
      rw [show 5 * Real.log (n / ε) = Real.log ((n / ε) ^ 5) by rw [Real.log_pow]; norm_num]
      apply Real.log_le_log (by positivity)
      have h2 : 2 ≤ n / ε := by rw [le_div_iff₀ hε]; nlinarith
      have h3 : (2 : ℝ) ^ 4 ≤ (n / ε) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      calc 12 * n / ε = 12 * (n / ε) := by ring
        _ ≤ (n / ε) ^ 4 * (n / ε) := by gcongr; linarith
        _ = _ := by ring
    have hr : 2 * (8 * K ^ 2) / (η * m) ≤ r₀ := by
      calc _ ≤ 2 * (8 * K ^ 2) / (η * (Δ / 4)) := by gcongr
        _ = _ := by simp only [r₀]; field_simp; norm_num
    have hr' : max ((2 * (8 * K ^ 2) / (η * m)) ^ 2) (2 * (8 * K ^ 2) / (η * m)) ≤ r₀ ^ 2 + r₀ := by
      apply max_le
      · have : (2 * (8 * K ^ 2) / (η * m)) ^ 2 ≤ r₀ ^ 2 := by gcongr
        linarith
      · linarith [sq_nonneg r₀]
    calc _ ≤ 5 * Real.log (n / ε) * (r₀ ^ 2 + r₀) := by gcongr
      _ ≤ (81 * κ + 5 * (r₀ ^ 2 + r₀)) * Real.log (n / ε) := by nlinarith [mul_pos hκ l1]
      _ ≤ p := hp1
  have hA1 : n * (2 * Real.exp (-A)) ≤ ε / 6 := by
    simp only [A]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    apply le_of_eq; field_simp; norm_num
  have hclass : ∀ σ : ℝ, σ ^ 2 = 1 → initMeasure p ν {θ | ¬ ((cls y σ).Nonempty → GoodClass x y σ δ η τ m θ)} ≤
      ENNReal.ofReal (2 * (ε / 6)) := by
    intro σ hσ
    by_cases hne : (cls y σ).Nonempty
    · simp only [hne, true_implies]
      refine goodClass_prob h hp hxo hCy hd.abs_le (by rintro rfl; norm_num at hσ) hδ hτ hη hm hA0 hAp
        (by positivity) hA1 ?_
      refine le_trans ?_ (bad_small (r := Cy / cy) hc₀ hk (by positivity) hK hη hΔ hε hu1 hΛdef (by linarith))
      have h1 : c₀ * u ≤ 2 * δ ^ 2 * (∑ i, wt y σ i) / Cy ^ 2 := by
        calc c₀ * u ≤ c₀ * (u * u / Λ ^ 2) := by
              gcongr
              rw [le_div_iff₀ (by positivity)]; gcongr
          _ = 2 * δ ^ 2 * (β * n * cy ^ 2) / Cy ^ 2 := by
              rw [huu]; simp only [c₀, δ]; field_simp
          _ ≤ _ := by gcongr; exact hQ σ hσ hne
      gcongr
    · simp [hne]
  have hE0 : 0 ≤ extinctionDim n p ε := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    unfold extinctionDim
    have a1 : 0 ≤ Real.log (2 * p / ε) := Real.log_nonneg (by rw [one_le_div hε]; linarith)
    have a2 : 0 ≤ Real.log (2 * n * p / ε) := Real.log_nonneg (by
      rw [one_le_div hε]; nlinarith [mul_le_mul hn2 hp' (by norm_num) (by linarith)])
    positivity
  have hst := hstart n p d ν x (ε / 3) hn hp (by positivity) (by linarith) h hΔν hd.norm_le (by
    calc _ ≤ κ * (81 * extinctionDim n p ε) := by gcongr; exact extinctionDim_third hn hp hε hε1.le
      _ ≤ (81 * κ + 5 * (r₀ ^ 2 + r₀)) * extinctionDim n p ε := by
          have : 0 ≤ 5 * (r₀ ^ 2 + r₀) * extinctionDim n p ε := by positivity
          linarith
      _ ≤ d := hdim)
  -- union of the three events
  refine (measure_mono (t := {θ : Params p d | ¬ _} ∪ ({θ | ¬ ((cls y 1).Nonempty → GoodClass x y 1 δ η τ m θ)} ∪
    {θ | ¬ ((cls y (-1)).Nonempty → GoodClass x y (-1) δ η τ m θ)})) fun θ₀ hθ ↦ ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hst ((measure_union_le _ _).trans
      (add_le_add (hclass 1 (by norm_num)) (hclass (-1) (by norm_num))))).trans (le_of_eq ?_)))
  swap
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hno
  obtain ⟨⟨s1, -, s3, s4⟩, hc1, hc2⟩ := hno
  refine hθ ?_
  rintro θ s hf hr rfl
  have hM0 : 0 ≤ maxActivation x (θ 0) := (relu_nonneg _).trans (le_maxActivation x (θ 0) ⟨0, hp⟩ ⟨0, hn⟩)
  obtain ⟨hnet, hext⟩ := small_and_extinct_of_good hf hr hn hp hΔ hd ho s1
    (s3.trans (g2.trans_eq (by ring))) (s4.trans g3)
  rw [show cy * 1 ^ 2 * √Δ = cy * √Δ by ring] at hnet hext
  obtain ⟨hu', hw'⟩ := handover hf ho hx hn hp hcy hd.abs_le hyy hΔ hη₀.le g1 s1 (le_maxActivation x (θ 0)) hM0
    s3 g2 g4 g5 hnet
  have hb : ∀ j, ‖(θ 0 j).2‖ ≤ |(θ 0 j).1| := fun j ↦ by
    apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
    rw [sq_abs]; linarith [s1 j]
  have ha : ∀ j, (θ 0 j).1 ≠ 0 := fun j h0 ↦ by
    have := s1 j
    rw [h0] at this
    nlinarith [sq_nonneg ‖(θ 0 j).2‖]
  -- both classes
  have fit : ∀ σ : ℝ, σ ^ 2 = 1 → ((cls y σ).Nonempty → GoodClass x y σ δ η τ m (θ 0)) →
      ∃ t₁, 0 ≤ t₁ ∧ ∃ E₁, 0 ≤ E₁ ∧ ((cls y σ).Nonempty → 0 < E₁) ∧ ∃ E₂ > 0, ∀ t, t₁ ≤ t →
        E₁ * Real.exp (-(720 * Cy / u) * t) ≤ ∑ i ∈ cls y σ, residual x y (θ t) i ^ 2 ∧
        ∑ i ∈ cls y σ, residual x y (θ t) i ^ 2 ≤ E₂ * Real.exp (-(cy * √β / 64 / u) * t) := by
    intro σ hσ hg
    by_cases hne : (cls y σ).Nonempty
    · obtain ⟨b1, b2⟩ := hg hne
      obtain ⟨t₁, ht₁, E₁, hE₁, E₂, hE₂, key⟩ := hf.class_fit hr ho hx hn hp ha hb hcy hd.le_abs hd.abs_le
        (by positivity) hext hσ hne hβ (hcard σ hσ hne) hη hη1 hρ hρ1 hm hδ hδη hδΛ.le hu' hw' b1 b2 hB hΛm hγ
        hτ1 hτ2 hρs hρc
      exact ⟨t₁, ht₁, E₁, hE₁.le, fun _ ↦ hE₁, E₂, hE₂, key⟩
    · refine ⟨0, le_rfl, 0, le_rfl, fun h ↦ absurd h hne, 1, one_pos, fun t _ ↦ ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp only [zero_mul, Finset.sum_empty, one_mul, le_refl, true_and]
      positivity
  obtain ⟨t₁, ht₁, E₁, hE₁, hE₁', E₂, hE₂, key₁⟩ := fit 1 (by norm_num) hc1
  obtain ⟨t₂, ht₂, F₁, hF₁, hF₁', F₂, hF₂, key₂⟩ := fit (-1) (by norm_num) hc2
  have split : ∀ f : Fin n → ℝ, ∑ i, f i = ∑ i ∈ cls y 1, f i + ∑ i ∈ cls y (-1), f i := by
    intro f
    simp only [cls, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : y i ≠ 0 := abs_pos.1 (hcy.trans_le (hd.le_abs i))
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · simp [h1, h1.not_gt]
    · simp [h1, h1.not_gt]
  have hEF : 0 < E₁ + F₁ := by
    have h0 : y ⟨0, hn⟩ ≠ 0 := abs_pos.1 (hcy.trans_le (hd.le_abs _))
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · have := hF₁' ⟨⟨0, hn⟩, by simpa [cls] using h1⟩; linarith
    · have := hE₁' ⟨⟨0, hn⟩, by simpa [cls] using h1⟩; linarith
  obtain ⟨r1, r2⟩ := hf.average_of_bounds hn (a := 720 * Cy / u) (b := cy * √β / 64 / u) (t₁ := t₁ + t₂)
    (by positivity) (by positivity) (by positivity) hEF (add_pos hE₂ hF₂) (fun t ht ↦ by
      have k1 := key₁ t (by linarith)
      have k2 := key₂ t (by linarith)
      rw [split, add_mul, add_mul]
      exact ⟨add_le_add k1.1 k2.1, add_le_add k1.2 k2.2⟩)
  refine ⟨r1, r2.mono fun t ht ↦ ⟨le_of_eq_of_le (by ring) ht.1, ht.2.trans_eq (by ring)⟩⟩

end ShallowRelu
