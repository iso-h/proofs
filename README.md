# proofs

Formal Lean 4 proofs and research artifacts, organized one problem per top-level directory.

## Problems

| Directory | Problem | Status | Toolchain |
|---|---|---|---|
| [`erdos-158/`](erdos-158/) | Erdős Problem #158 ($\liminf A(N)/\sqrt{N} = 0$ for infinite $B_2[2]$ sets) | Open — zero-`sorry` obstruction atlas & single-scale witnesses | `leanprover/lean4:v4.38.0-rc2` |
| [`erdos-1103/`](erdos-1103/) | Erdős Problem #1103 (infinite sequences with squarefree pairwise sums) | Proved unconditionally — $\Omega((\log N)^2 \log\log N)$ (`erdos_1103_logSq_logLog`), zero `sorry`s | `leanprover/lean4:v4.38.0-rc2` |

## Conventions

Each problem directory is a standalone Lake project containing:

- `lakefile.toml` and `lean-toolchain`
- A root barrel module (e.g. `Erdos1103.lean`) importing all submodules
- `Verify.lean` running `#print axioms` on every audited public theorem (only `propext`, `Classical.choice`, `Quot.sound` allowed)
- `README.md` documenting scope, claim boundaries, and build commands

CI workflows live under [`.github/workflows/`](.github/workflows/), one workflow per problem directory so changes stay isolated.

## License

Licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)).
