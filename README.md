# lean-workshop

Lean 4 formalizations of three papers.

| Folder | Paper | What is proved |
|---|---|---|
| [large-stepsizes](large-stepsizes) | J. Wu, P. Marion, P. L. Bartlett, [*Large Stepsizes Accelerate Gradient Descent for Regularized Logistic Regression*](https://arxiv.org/abs/2506.02336) | Theorems 1, 3, 4, 7 and 8, Lemma 1, Corollaries 2 and 5, Proposition 6. Theorem 3 is repaired. |
| [shallow-relu](shallow-relu) | L. Dana, L. Pillaud-Vivien, F. Bach, [*Convergence of Shallow ReLU Networks on Weakly Interacting Data*](https://arxiv.org/abs/2502.16977) | Every numbered lemma, theorem, proposition and corollary, several in repaired form. One reading of Conjecture 1 is refuted, and a version with balanced labels is proved. |
| [hciz](hciz) | A. Maillard, J.-C. Mourrat, [*Efficient computation of the asymptotics of extensive-rank HCIZ integrals*](https://arxiv.org/abs/2609.07771) | Theorem 1.2 only. |

There is no `sorry`, and the proofs use only Lean's three standard axioms.

**The Lean statements are not always the printed ones.** Each folder has a `DEVIATIONS.md` that lists every
difference and maps the paper's results to Lean theorems. Read it with `Defs.lean` and `Statements.lean`: these
are the files to compare with the paper. `FROZEN.sha256` holds their checksums. `APPROACH.md`, where present,
explains the proof route.

## Build

Install [elan](https://github.com/leanprover/elan), then:

```bash
git clone https://github.com/dsleo/lean-workshop
cd lean-workshop
lake exe cache get
lake cache get --package=TauCeti
lake build
```

The two cache commands download Mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti) already compiled;
without them the build compiles both. To build one paper, name it: `lake build LargeStepsizes`,
`lake build ShallowRelu` or `lake build Hciz`.

## License

[Apache 2.0](LICENSE). It covers the Lean code and notes here, not the papers.
