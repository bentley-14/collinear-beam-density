# The interval verifier

The validated integrators (`red.py`, `lc.py`, `c1.py`, `ivl.py`, `dd.py`, `jets.py`), the shooting
system and its Krawczyk test (`krawczyk.py`, `family.py`), the chain driver (`verify_chain.py`),
the joins and coverage (`combine_chains.py`, `join_recheck.py`, `circle_cover.py`), and the stored
inputs and outputs (`runs/`).

How to run it, what each step produces and how it relates to the Lean hypotheses is described in
`../reproduce/README.md`. The files `test_*.py` are unit tests of the jet arithmetic and the Levi-Civita integrator.
