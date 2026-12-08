# fieldcheck: exact comparison of the code with the Lean definitions

Each script transcribes the code (numerics/validated) and the Lean definitions (lean/CollinearScattering),
with comments naming the source of each expression, and reduces the difference exactly (sympy; square roots and fourth roots as
positive symbols, numerators reduced modulo their defining relations). Each has a negative control (a perturbation
of size 1e-12 that must be detected) and writes its output next to it (`*.out`). Run with `python3 <script>`
from this directory; each takes seconds to about 1.5 minutes. `fc_common.py` holds the shared reduction and the
first-order jet rules (product rule and `d(s^a) = a s^a (1/s) ds`, as in `c1.conv`, `red.gpower`, `jets.jmul`,
`jets.jpow`).

The identifications checked are those of the header of `lean/CollinearScattering/ComputedCertificate.lean`
("List of claims" (b)) and Appendix B.4 of the paper.

| Claim | Script | Result |
|---|---|---|
| red.py field and its order-0 Taylor jet = `fieldVec` | compare_red_field.py | IDENTICAL (18 components) |
| `field_lc` and `ltaylor` (k = 0) = `fieldLC` | compare_lc.py | IDENTICAL (6 + 6 components) |
| `G_lc`, `G_lc_jets` (value, gradient) = `GLC` | compare_lc.py | IDENTICAL |
| `theta_lc` = `thetaLC`; angle row of `field_lc` / `ltaylor` = `codeIntegrand` | compare_lc.py | IDENTICAL |
| red.py `G` (docstring), `Gjet`; jets.py `G_s_jets` (values, gradients) = `State.G` = `Gvec` | compare_energy.py | IDENTICAL |
| phase row `v_jet`, `v_jets` (value, gradient) = `phaseV` (= `State.v`) | compare_energy.py | IDENTICAL |
| `from_lc`, `from_lc_jets` (values and 6 x 6 Jacobian) = `fromLC pair23` | compare_charts.py | IDENTICAL |
| `to_lc`, `to_lc_jets` invert `fromLC pair23` on the branch of the reference number | compare_charts.py | IDENTICAL (branch: see below) |
| `lc.PAIRS[23]`, `krawczyk.pair_enclosure` = `pair23`; code `D2` = Lean `D2`; `D2(fromLC y) E1(y) = 1` | compare_charts.py | IDENTICAL |
| `jets.cjarg` (value, gradient) = `codeArg` | compare_charts.py | IDENTICAL |
| red angle integrand `psi' = b` = coordinate 3 (`hRR`, `hRL`) | compare_red_field.py | IDENTICAL |
| `leanIntegrand - codeIntegrand` = rate of `arg E1` along `fieldLC` (cross-check of `hLL`, `hLR`) | compare_angle.py | IDENTICAL |
| derivative jets of `rtaylor` (k = 0) = Lean `RadiusEplusJac.jac` (= `fderiv fieldVec`) | compare_variational.py | IDENTICAL (36 entries; angle row e_b) |
| derivative jets of `ltaylor` (k = 0) = derivative of `fieldLC`, angle row = derivative of `codeIntegrand` | compare_variational.py | IDENTICAL (36 + 6 entries) |
| end rows: frames W' and inverses = Lean `frame`, `frame.symm`; block splits; rest points in `PL`, `PE`; constants `aL bL aE bE ell0 ellK`; `ell(rho)`; `hbase1`, `hbase2`; slope ranges | compare_ends.py | IDENTICAL (algebraic parts) |

The scope of each comparison:

* Constants. The exact constants `a0 = sqrt(3/2)`, `b0 = sqrt(1/2)`, `S3 = sqrt(3)/2` are used on both sides. That
  the code's interval constants `A0L..B0H` (red.py) and `pair_enclosure` contain them is checked exactly
  (compare_lc.py, compare_charts.py).
* Branch of `to_lc`. The inversion is exact once the square root is fixed to `xi`. The code takes the root on
  the side of its reference number (`sref` in lc.py; `g sqrt(w/g^2)` with the principal root in jets.py);
  compare_charts.py encodes this as `Re(xi/g) > 0` and asserts exactly that the radicand equals `Re(xi/g)^2`.
  That the reference number lies on that side over the whole box is a property the interval computation verifies (`branch_sheet_check.py`).
* Jacobians. compare_charts.py checks the Jacobian of `from_lc_jets` against the derivative of `fromLC`. For
  `to_lc_jets` only values are compared: its Jacobian is the derivative of the same expressions (same jet
  rules), so it is the inverse of the `fromLC` Jacobian. Gradients in "derivative of the Lean definition"
  comparisons are sympy derivatives of the transcribed Lean expression. Lean has no explicit formula for them,
  except `jac` (RadiusEplusJac.lean), which is compared directly.
* Source-text checks. In compare_ends.py items 4b, 5 and 6 compare the code's inequality as source text
  (`inspect.getsource`) with the Lean statement. The frames, inverses, rest points and constants are
  compared as exact rationals, with the Lean side parsed from the Lean source.

Items that are not algebraic identities, with the Lean theorem that settles each:

* `hnd`: a solution of the Lean variational problem gives a solution of the code's linear system. The pointwise
  ingredients (field Jacobians, chart Jacobians, energy and phase gradients) are compared above. The argument
  `delta X_i = w(t_i) + c_i f(x_i)` (fixed regularized duration against physical duration) concerns solutions.
  Proved in Lean: `HndFinal.hnd_of_shoot`.
* End rows. At `L^-` the code imposes two of the three stable rows (with the slope bound) and `G(x_0) = 0`; at
  `E^+` one of the two unstable rows and the energy relation of the last node. That this puts the point on the
  Lean local manifold (`G = 0` fixes the dropped coordinate on the ball) is analytic and is proved in Lean
  (`EndRowsManifold.data_of_rows_L`, `data_of_rows_E`, with `DGcubeL`, `DGcubeE`). As supporting information,
  compare_ends.out prints `dG` at the rest points in Lean frame coordinates. It is concentrated on the dropped
  row (row 5 at `L^-`, 6.93 against at most 6e-9; row 1 at `E^+`, 2.66 against exactly 0).
* `huniq` (a zero of `Sys` is a zero of the code's system): the algebraic parts (charts, inversion on the
  branch, energies, phase, family row) are above. The monotonicity and branch side conditions are verified by the interval computation.
* `hS` (`lcPiece` is the chart image of the regularized solution): uniqueness of solutions, not algebraic. Proved in
  Lean: `JoinAndPieces.hS_of_chart`.
* `hjoin` (proved in Lean from the computed join checks, `JoinAndPieces.hjoin_of_reduced`), layout numbers (`N lc T g kb dR mid vhat sval dvec`): data of the run, not formulas.
* The structured jets of family.py (sj.py blocks p >= 1, derivatives along the family parameter) are not
  transcribed. Their block 0 uses the same two rules.
