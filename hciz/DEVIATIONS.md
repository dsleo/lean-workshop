# Departures from the printed paper

Paper: A. Maillard, J.-C. Mourrat, *Efficient computation of the asymptotics of extensive-rank HCIZ integrals*
(arXiv:2609.07771v1). The definitions are in [Hciz/Defs.lean](Hciz/Defs.lean), the statements in
[Hciz/Statements.lean](Hciz/Statements.lean).

## Status

Theorem 1.2 is proved, without `sorry` and with only Lean's three standard axioms.

| Paper | Lean theorem | File |
|---|---|---|
| Theorem 1.2 | `theorem12` | `Recover.lean` |
| Proposition 3.3, for the measures of Theorem 1.2 | `upperBoundOnJ` | `Spread.lean`, `Curves.lean`, `Interp.lean`, `Recover.lean` |
| Proposition 3.4 | `lowerBoundOnJ` | `Hat.lean`, `Transport.lean`, `Mass.lean`, `Steklov.lean`, `Path.lean`, `Ends.lean`, `Discretize.lean` |
| (not in the paper) `J < ∞`, and quantiles exist | `notVacuous` | `Recover.lean` |

Out of scope: Theorem 1.1 and the link with HCIZ integrals, Propositions 3.2 and 3.5, Lemma 3.6, the discretization
in time, and the numerical part.

## Differences

- **D1. Quantiles.** The paper says that `x_i(0)` and `x_i(1)` are well defined. They are not unique where the
  distribution function is flat. The theorem is proved for every choice.
- **D2. Infima** are taken in `[0, ∞]`. `notVacuous` shows that `J` is finite under the assumptions.
- **D3. Proposition 3.3** is stated for compactly supported measures with a density in `L³`. The paper assumes only
  that `Σ(μ₀)` and `Σ(μ₁)` are finite. Theorem 1.2 needs no more than our version.
- **D4. Proof route.** The paper cites the existence of a minimizer with compact support (its Theorem 3.1). We do not
  use it, nor weak compactness, smoothing in space, or flows. See [APPROACH.md](APPROACH.md).
- **D5. Last particle.** The paper sets `x_{N+1} = +∞`, so its pressure term for `i = N` is zero. In Lean the sum stops
  at `N - 1`.

## The definitions changed after they were frozen

`Defs.lean` and `Statements.lean` were checksummed before any proof. `discreteEnergy` was then found to miss a pair of
parentheses: Lean read the pressure sum as part of the integrand of the kinetic sum, which is not the formula of the
paper. It was corrected during the proof, and the checksums were redone.
