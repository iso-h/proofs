# Reproducibility — erdos-158

**Status:** **Erdős Problem #158 remains OPEN** (this directory verifies structural obstructions, exact identities, lifts, locks, and finite-horizon numerical audits).
**Toolchain:** Lean 4 `v4.38.0-rc2` + Mathlib4 (`v4.38.0-rc2`), Python 3
**Verification Status:** 12/12 Lean 4 proof modules green on CI via `Erdos158.lean`, with **118 public theorems** checked by `Verify.lean` (zero `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Scope & Claim Boundaries
- Formalized results across `Defs.lean` and the 11 theorem modules (`Erdos158Fibers` through `Erdos158Cubes`) are mechanically checked; they do not prove or disprove Erdős Problem #158.
- Empirical Python audit findings (`quadPencilLift` plateaus, bounded-`r(d) <= 3` saturation trends, anti-corner perturbations, and `M1 + M2a + M2b` tail filtering) are finite-horizon checks.
- Toolchain caveat: `v4.38.0-rc2` is a release candidate; upgrading to a stable Lean 4.38 / Mathlib release is straightforward once upstream settles.

## Lean 4 Verification (One-Command Build & Axiom Gate)
From `erdos-158/`:
```bash
lake exe cache get
lake build
lake env lean Verify.lean
```
- `Erdos158.lean` is the default build target importing all 12 modules (`Defs`, `Erdos158Fibers`, `Erdos158Extensions`, `Erdos158BandsAndL4`, `Erdos158Duality`, `Erdos158Greedy`, `Erdos158Thm13`, `Erdos158Locks`, `Erdos158MultiScale`, `Erdos158Projective`, `Erdos158Cremona`, `Erdos158Cubes`).
- Remaining non-blocking warnings are solely upstream Lean 4.38 Mathlib `module`-system import notices.

## Python Audit Suite (`scripts/`)
Run any script from `erdos-158/` with `python3 scripts/<script>.py`:
`scripts/erdos_158_blocking_audit.py`, `scripts/erdos_158_u1_forward_audit.py`, `scripts/erdos_158_high_sat_search.py`, `scripts/erdos_158_cremona_pgl.py`, `scripts/erdos_158_proj_sidon.py`, `scripts/erdos_158_cross_scale.py`, `scripts/erdos_158_multiscale.py`, `scripts/erdos_158_saturation_verify.py`, `scripts/erdos_158_theorem5_verify.py`, `scripts/erdos_158_thm6_thm7.py`, `scripts/verify_erdos_158.py`.
