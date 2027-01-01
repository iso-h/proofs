# Reproducibility — erdos-158

**Baseline Tag:** `v1.0-rc-baseline` (pre-refactor snapshot; **Erdős Problem #158 remains OPEN**)
**Toolchain:** Lean 4 `v4.38.0-rc2` + Mathlib4 (`v4.38.0-rc2`), Python 3
**Verification Status:** 12/12 Lean 4 modules green on CI with zero `sorry` or `axiom` declarations

## Scope & Claim Boundaries
- Formalized results in `Erdos158Cubes.lean` (Theorem 24) and related modules are mechanically checked; they do not prove or disprove Erdős Problem #158.
- Empirical Python audit findings (`quadPencilLift` plateaus, bounded-r(d) <= 3 saturation trends, anti-corner perturbations, and `M1 + M2a + M2b` tail filtering) are finite-horizon checks.
- Toolchain caveat: `v4.38.0-rc2` is a release candidate; moving to a stable release is deferred to `refactor/defs-unification`.

## Lean 4 Verification (12/12 Modules)
Run `lake build` across: `Defs`, `Erdos158Fibers`, `Erdos158Extensions`, `Erdos158BandsAndL4`, `Erdos158Duality`, `Erdos158Greedy`, `Erdos158Thm13`, `Erdos158Locks`, `Erdos158MultiScale`, `Erdos158Projective`, `Erdos158Cremona`, `Erdos158Cubes`.
- Deferred non-blocking warnings: `Erdos158Greedy.lean` (lines 172–177) and Mathlib module-system import warnings.

## Python Audit Suite
`erdos_158_blocking_audit.py`, `erdos_158_u1_forward_audit.py`, `erdos_158_high_sat_search.py`, `erdos_158_cremona_pgl.py`, `erdos_158_proj_sidon.py`, `erdos_158_cross_scale.py`, `erdos_158_multiscale.py`, `erdos_158_saturation_verify.py`, `erdos_158_theorem5_verify.py`, `erdos_158_thm6_thm7.py`, `verify_erdos_158.py`.
