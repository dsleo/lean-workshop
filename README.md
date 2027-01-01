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

## Share your Claude Code session

Workshop participants can share their Claude Code conversations with the organizers. It is up to you which ones you
share, if any.

1. At the end of a conversation, **before you close it or type `/clear`**, paste this into Claude Code, in the same
   box where you normally write to Claude:

   ```text
   Run this command: cp ~/.claude/projects/*/"$CLAUDE_CODE_SESSION_ID".jsonl ~/Desktop/
   ```

   Paste it exactly as it is: Claude Code fills in the session ID by itself. It does not work in a separate terminal.
2. If Claude asks for permission to run the command, accept.
3. A file with a long name ending in `.jsonl` appears on your Desktop. Send it to the organizers through the private
   upload link they give you.

Do this once in each conversation you want to share. To go back to one you already closed, run `claude --resume` in the
folder where you were working, pick it from the list, and paste the same message.

**Nothing is removed from the file.** It holds the whole conversation: your messages, Claude's replies, the commands it
ran and their results. That can include your name, file paths, the contents of files Claude read, and any password or key
that appeared.

- Do not work on anything confidential in a conversation you plan to share.
- If you are unsure about a conversation, do not share it.
- This repository is public: never commit your session file here or attach it to an issue.

## License

[Apache 2.0](LICENSE). It covers the Lean code and notes here, not the papers.
