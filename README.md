# Scattering images of collinear beams in the planar Newtonian n-body problem

This repository contains the paper, the Lean 4 formalization and the interval computation for the
following results on the planar Newtonian n-body problem.

**Theorem A.** For at least three bodies with any positive masses, the scattering image of a
collinear beam contains a nonempty relatively open subset of the energy sphere.

**Theorem B.** For three equal masses, the scattering image of every collinear beam is dense in the
energy sphere.

**Theorem D.** For three equal masses, the scattering image of every collinear beam contains the
whole energy sphere: every tuple of pairwise distinct outgoing velocities with the momentum and
energy of the beam is attained.

Theorem C of the paper is the shadowing statement near triple collision that Theorems B and D
use (`AccumulationFinal.beamAccumulation_unit`).

A beam is the family of collision-free solutions with prescribed pairwise distinct incoming
asymptotic velocities of zero total momentum;
its scattering image is the set of outgoing asymptotic velocities they reach. Montgomery asks
whether the image of a beam is open and dense in the sphere of outgoing directions. For collinear
beams of three equal masses, Theorem D shows that the image contains the open dense set of
directions with pairwise distinct velocities.

## What is checked by what

| Part | Checked by |
| --- | --- |
| Theorems A and C | Lean |
| Theorems B and D, given the computed hypothesis | Lean |
| Theorem 1.1 of Maderna and Venturelli (used in Theorems B and D) | Lean, through a third-party formal proof vendored in `lean/vendor/leaneval_mv` |
| The computed hypothesis | A validated computation in Python (`numerics/`), with stored outputs and a script that reruns it |

Theorems B and D are computer-assisted theorems: Lean checks their deduction from the
computed properties, and the interval computation, which is outside Lean, verifies those
properties. Both use the same computed hypothesis: two sign conditions on the cubes of half-width
10⁻⁶ about the two rest points and the properties of six chains of connecting orbits.

The computation integrates the reduced flow with a validated Taylor integrator in interval
arithmetic with outward rounding. The Krawczyk test (`numerics/validated/family.py`) uses floating
point matrix algebra (NumPy) with rigorous a priori bounds on the rounding errors added to every
matrix product. The enclosures of the angles of the reference numbers of the charts use the interval sine and cosine of mpmath at 100 bits.

## Layout

    paper/        the paper (PDF and LaTeX source)
    lean/         the Lean project (about 104,000 lines, plus about 80,000 lines of the vendored
                  proof in lean/vendor; Lean v4.33.0, Mathlib 6f1ef4e5)
    numerics/     the interval computation, its stored outputs and the reproduction script

## The statement

The definitions are short and are the first thing to read: `lean/CollinearScattering/Statement.lean`
(`IsSolution`, `Scatters`, `EnergySphere`, `Collinear`) and
`lean/CollinearScattering/DensityTarget.lean`:

```lean
def CollinearDensityEqualMasses : Prop :=
  ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (a : Fin 3 → Pt),
    ∑ i, (fun _ : Fin 3 => μ) i • a i = 0 → Collinear a →
    EnergySphere (fun _ => μ) a ⊆ closure {b | Scatters G (fun _ => μ) a b}
```

A solution has no collision at any real time and satisfies Newton's equation at every time. `a`
scatters to `b` when the velocities of some solution tend to `a` in the past and to `b` in the
future.

Theorem B is in `lean/CollinearScattering/HndChain.lean`:

```lean
theorem FinalCertificate.collinearDensityEqualMasses_of_shoot
    (hdGL : EndRowsManifold.DGcubeL) (hdGE : EndRowsManifold.DGcubeE)
    (hcomp : ∀ c : Fin 6, ShootChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearDensityEqualMasses
```

Theorem D is in `lean/CollinearScattering/FullImageEqualMasses.lean`, with the statement in
`FullImageSpine.lean`:

```lean
def CollinearFullImageEqualMasses : Prop :=
  ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (a : Fin 3 → Pt),
    ∑ i, (fun _ : Fin 3 => μ) i • a i = 0 → Collinear a →
    EnergySphere (fun _ => μ) a ⊆ {b | Scatters G (fun _ => μ) a b}

theorem FullImage.collinearFullImageEqualMasses
    (hDL : EndRowsManifold.DGcubeL) (hDE : EndRowsManifold.DGcubeE)
    (hch : ∀ c : Fin 6, FinalCertificate.ShootChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearFullImageEqualMasses
```

The three arguments form the computed hypothesis: two sign conditions on the cubes of half-width
10⁻⁶ about the two rest points, and the properties of six chains of connecting orbits (1,278 certified intervals) whose
rotations cover the circle.
Theorem A is `CollinearScattering.collinearOpenImage`. Appendix A of the paper maps
every numbered statement to its Lean name, and `lean/README.md` lists the Lean files by section of
the paper.

## Checking the Lean proof

    cd lean
    lake exe cache get      # downloads the Mathlib build
    lake build              # 9,378 jobs
    lake env lean Axioms.lean
    lake env lean AuditAll.lean

`Axioms.lean` prints the axioms of the main theorems; the expected output is `propext`,
`Classical.choice` and `Quot.sound` only. There is no `sorry`, no added axiom and no
`native_decide`. `AuditAll.lean` replays every declaration of the project that is not marked `unsafe` or
`partial` (the project source declares none) in the kernel. The
build needs about 8 GB of free memory (one file, `LCVariational.lean`, uses about 7 GB).

## Checking the computation

Python 3.13 with numpy, numba, mpmath and sympy; exact versions are in
`numerics/reproduce/environment.txt`.

    bash numerics/reproduce/verify_checksums.sh        # 166 files
    bash numerics/reproduce/reproduce.sh --smoke       # one interval, about a minute
    bash numerics/reproduce/reproduce.sh --quick       # the short steps (no interval tests of the chains), minutes
    bash numerics/reproduce/reproduce.sh --out DIR     # everything from scratch, about a day

The full guide, including what each Lean hypothesis needs from the computation, what output to
expect and how the code is compared with the Lean definitions, is
`numerics/reproduce/README.md`. Its section 1 is a table of every field of the Lean hypothesis
with the script that establishes it and the stored output that records it. Every interval passes
the Krawczyk test in the main run: 1,237 intervals with contraction ratio at most 0.98 and the
41 tightest with ratios up to 0.99989. A recheck of these 41 at a finer subdivision
(`numerics/validated/margin_recheck.py`) gives ratios at most 0.978.

## Independent verification

Everything needed to check the result independently is here. The natural checks are:

1. **The statement.** Compare the Lean definitions above with the definitions of the
   paper (Appendix A prints the Lean text).
2. **The computation.** Rerun it, in whole or in part, with the script above or with an
   independent validated integrator such as CAPD.
3. **The link between the computation and Lean.** The formal Theorems B and D take the computed
   hypothesis as arguments (`ShootChain`, `DGcubeL`, `DGcubeE`). Their fields
   (`lean/CollinearScattering/HndCore.lean`, `HndDefs.lean`, `HndChain.lean`,
   `EndRowsManifold.lean`) can be compared with what the program
   checks (`krawczyk.py`, `family.py`; symbolic comparison in `numerics/fieldcheck`,
   section 7 of the rerun guide).

Reports of any discrepancy are welcome as issues on this repository.

## Citation

Shilp Shah, *Scattering images of collinear beams in the planar Newtonian n-body problem*,
Zenodo, December 2026, https://doi.org/10.5281/zenodo.25173810.
Source: https://github.com/bentley-14/collinear-beam-density.

## Licence

Copyright 2026 Shilp Shah. Licensed under Apache-2.0 (`LICENSE`). The vendored proof in `lean/vendor/leaneval_mv` carries its own licence
and notice files.
