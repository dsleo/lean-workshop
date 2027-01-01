# Approach

Paper: A. Maillard, J.-C. Mourrat, *Efficient computation of the asymptotics of extensive-rank HCIZ integrals*,
arXiv:2609.07771v1. Target: Theorem 1.2, `lim_ε liminf_N J_{N,ε} = lim_ε limsup_N J_{N,ε} = J(μ₀, μ₁)`.

## What exists

| Work | What we take from it |
|---|---|
| [TauCeti](https://github.com/TauCetiProject/TauCeti) | Continuity equation in the sense of distributions, the law of moving maps solves it with a velocity of no larger action, Benamou–Brenier, du Bois-Reymond, quantile functions. Also Γ-convergence, which we do not need. |
| Mathlib | Absolutely continuous functions, smooth bumps, Radon–Nikodym derivatives of kernels. |
| [HumanLean](https://humanlean.ai/) (project page only, seen 2026-12-31) | Prove internal results, expose external ones, few custom definitions, report flaws of the source. |
| [Paper2Lean](https://arxiv.org/abs/2611.26272) | Freeze the statements before proving. |
| [Particle approximation of 1D mean-field games](https://arxiv.org/abs/2109.02256) | The same variables (quantiles, displacement convexity) for a related energy. |
| Our [large-stepsizes](../large-stepsizes) and [shallow-relu](../shallow-relu) projects | `Defs` and `Statements` apart from proofs, checksums, `DEVIATIONS.md`, no `sorry`, standard axioms only. |

A quick search found no earlier formalization of this theorem, nor of a convergence proof for a particle
discretization of a transport problem.

## The paper's proof, and ours

The paper cites Guionnet (2004) for a minimizer with compact support, then uses weak compactness and lower
semicontinuity (Propositions 3.2 and 3.3), and mollification, flows of regular fields and a bridging lemma
(Propositions 3.4 and 3.5, Lemma 3.6). We work in the variable `ω` (the mass to the left of a particle).

1. **`J ≤ lim inf`.** Interpolate the particles linearly in `ω` and add `ε ω` (up to a factor that tends to 1).
   The gaps grow by exactly the regularization, so the regularized energy of the particles bounds the plain
   energy of this moving map. Its end points are wrong by `O(1/√N + ε)` in `L²`. Two bridges of duration `η`
   correct them, at a cost `O((1/N + ε²)/η + η)`. No compactness is needed. The bound on `∫ρ³` comes from
   `3λ² ≤ g⁻² + 2λ³g`, applied to the slope `g` of the map, so no differentiation of measures is needed.
2. **`lim sup ≤ J`.** For any admissible `(ρ, v)` with distribution function `F`, move particle `i` with the
   average of `v` weighted by a hat function of `F` around `i/(N+1)`. Jensen bounds the kinetic part and
   Hölder the pressure by those of `(ρ, v)`. Bridges again correct the end points, and a moving average
   in time makes the velocities continuous. No minimizer, smoothing of `ρ` or flow is needed.

Both parts use the same device: the constraint `h³ ≤ g² r` between a mass `h`, a gap `g` and a pressure `r` is the
family of linear inequalities `3λ²h ≤ r + 2λ³g`, `λ ≥ 0` (`Cub` in `Steklov.lean`), so it survives averages in
space and time and interpolation.

Hence nothing is assumed beyond the hypotheses of the theorem, and the cited theorem is not used.

## Decisions

1. Infima are in `[0, ∞]`, so that an empty or infinite problem has value `∞`. `notVacuous` proves `J < ∞`.
2. A quantile is not unique where the distribution function is flat. The theorem holds for every choice.
3. Order of work: definitions, statements, checksums; then the two bounds; then an axiom audit.
