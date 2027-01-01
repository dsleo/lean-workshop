import Hciz.Defs

/-!
# Statements

Theorem 1.2 of arXiv:2609.07771v1, and the two one-sided bounds it is made of.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Hciz

/-- The assumption on a boundary measure: a compactly supported probability measure with a density in `L³`. -/
structure IsBoundary (μ : Measure ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  compact_support : ∃ K : Set ℝ, IsCompact K ∧ μ Kᶜ = 0
  density : ∃ r : ℝ → ℝ, (∀ x, 0 ≤ r x) ∧ MemLp r 3 volume ∧
    μ = volume.withDensity fun x ↦ ENNReal.ofReal (r x)

/-- **Theorem 1.2** (validity of the numerical method). For every choice of the quantiles,
`lim_{ε → 0} liminf_N J_{N,ε} = lim_{ε → 0} limsup_N J_{N,ε} = J(μ₀, μ₁)`. -/
def Theorem12 : Prop :=
  ∀ (μ₀ μ₁ : Measure ℝ), IsBoundary μ₀ → IsBoundary μ₁ → ∀ q₀ q₁ : ℕ → ℕ → ℝ,
    (∀ N, IsQuantileGrid μ₀ N (q₀ N)) → (∀ N, IsQuantileGrid μ₁ N (q₁ N)) →
    Tendsto (fun ε ↦ liminf (fun N ↦ discreteJ N ε (q₀ N) (q₁ N)) atTop) (𝓝[>] 0) (𝓝 (J μ₀ μ₁)) ∧
    Tendsto (fun ε ↦ limsup (fun N ↦ discreteJ N ε (q₀ N) (q₁ N)) atTop) (𝓝[>] 0) (𝓝 (J μ₀ μ₁))

/-- **Proposition 3.3** (`J` is at most the limit of the discrete problems), for the boundary measures of
Theorem 1.2. -/
def UpperBoundOnJ : Prop :=
  ∀ (μ₀ μ₁ : Measure ℝ), IsBoundary μ₀ → IsBoundary μ₁ → ∀ q₀ q₁ : ℕ → ℕ → ℝ,
    (∀ N, IsQuantileGrid μ₀ N (q₀ N)) → (∀ N, IsQuantileGrid μ₁ N (q₁ N)) →
    J μ₀ μ₁ ≤ liminf (fun ε ↦ liminf (fun N ↦ discreteJ N ε (q₀ N) (q₁ N)) atTop) (𝓝[>] 0)

/-- **Proposition 3.4** (the discrete problems are asymptotically at most `J`), for every `ε > 0`. -/
def LowerBoundOnJ : Prop :=
  ∀ (μ₀ μ₁ : Measure ℝ), IsBoundary μ₀ → IsBoundary μ₁ → ∀ q₀ q₁ : ℕ → ℕ → ℝ,
    (∀ N, IsQuantileGrid μ₀ N (q₀ N)) → (∀ N, IsQuantileGrid μ₁ N (q₁ N)) →
    ∀ ε > 0, limsup (fun N ↦ discreteJ N ε (q₀ N) (q₁ N)) atTop ≤ J μ₀ μ₁

/-- The theorem is about finite numbers, and the data it quantifies over exist. -/
def NotVacuous : Prop :=
  ∀ (μ₀ μ₁ : Measure ℝ), IsBoundary μ₀ → IsBoundary μ₁ →
    J μ₀ μ₁ < ∞ ∧ (∃ q : ℕ → ℕ → ℝ, ∀ N, IsQuantileGrid μ₀ N (q N))

end Hciz
