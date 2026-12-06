# Vendored: the LeanEval proof of Theorem 1.1 of Maderna and Venturelli

Theorem 1.1 of E. Maderna and A. Venturelli, *Viscosity solutions and hyperbolic motions: a new PDE
method for the N-body problem*, Annals of Mathematics 192 (2020), formalized and proved in Lean. It is
used by `CollinearScattering/MVFromLeanEval.lean` to prove `MVBridge.MVTheorem11`, the hypothesis
`hMV` of the density theorem.

These files are not ours. They are copied unchanged, apart from leaving out `Challenge.lean` (the
statement with `sorry`, identical to the statement in `Solution.lean`).

| files | source | licence |
| --- | --- | --- |
| `Submission.lean`, `Submission/` (364 files) | https://github.com/SkidanovAlex/leaneval-deepseek, commit `896822d055dbaee35de1ca04cf46c2bf203000c9`, folder `annals_viscosity_solutions` | Apache-2.0 (`LICENSE`, `NOTICE`) |
| `ChallengeDeps.lean`, `Solution.lean` | https://github.com/leanprover/lean-eval, commit `6109e877069fd06ea5a6889465cace096f4653f2`, folder `generated/annals_viscosity_solutions` | Apache-2.0 (`LICENSE-lean-eval`) |

The proof folder is identical at commit `1c9573f0` (the commit first built and accepted by LeanEval)
and at `896822d` (the commit that added the licence and NOTICE).

Checks, 3 December 2026:

* Built first in an isolated container without network access:
  9077 jobs, no errors; `#print axioms theorem_1_1` gives `propext`, `Classical.choice`,
  `Quot.sound`. Scan of the copied files: no `#eval`, `run_cmd`, `run_elab`, `run_meta`,
  `initialize`, `IO.`, `extern`, `implemented_by`, `unsafe` or `native_decide`, and no `elab`,
  `macro` or `syntax` declarations (no code of the proof runs while it compiles); the words
  `sorry`, `admit` and `axiom` occur only in five comments.
* Same Lean (v4.33.0) and Mathlib (`6f1ef4e5`) as this project; the package option
  `autoImplicit = false` of the LeanEval workspace is set on the three libraries in `lakefile.toml`.
