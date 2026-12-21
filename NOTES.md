# Notes (status of the Palomar entries in this repository)

This repository holds thin wrappers for the Palomar Registry (https://palomar-registry.org) around
results formalised in https://github.com/Quasimondo/mock-theta-census (Lake package `MockTheta`,
folder `lean/`). One subfolder per entry; each is submitted separately with its folder as the
project path. Instances working on mock-theta-census: check here before preparing a new entry.

## Entries

| Folder | Result | mock-theta-census pin | Status |
|---|---|---|---|
| `IrrationalityCor54` | Irrationality paper (hexagon:2612.04450v1), Corollary 5.4: the seven third-order mock theta functions at `q = 1/b`, `\|b\| ≥ 2` | `e56de133e136a535f96e48972fa9a8a8d2e9dd8a` | submitted 21 Dec 2026 (commit `f125a71`); in review |

## How an entry is built

- `Challenge.lean` imports only Mathlib and defines everything it states (Palomar rule); the
  `Solution.lean` repeats those definitions verbatim (Comparator compares definition bodies) and
  proves the theorems from `MockTheta` through bridge lemmas.
- The mock-theta-census pin appears in three places: `lakefile.toml`, `lake-manifest.json`,
  `formalization.yaml` (`repository.substantive_formalization.revision`); change them together.
- Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`, as in mock-theta-census. Palomar's minimum is
  `v4.35.0-rc2`; its template tracks a newer release, so rendering of the entry page may be
  best-effort (verification is not affected).
- Authors and responsible maintainers: Mario Klingemann (Palomar allows only humans there; the AI
  work is described under `automation`).

## Checks for `IrrationalityCor54` (21 Dec 2026)

- `lake build`: both modules build; the only warnings are the seven intended `sorry`s of
  `Challenge.lean`. `#print axioms` on the seven Solution theorems: only `propext`,
  `Classical.choice`, `Quot.sound`.
- `lake comparator`: "Your solution is okay!" (run with `--inadvisably-no-sandbox`, as `bwrap`
  is not available on the machine used; Palomar runs it sandboxed). Negative control: changing
  `≤` to `<` in the Challenge's `IrrationalityExponentLE` makes it fail ("Const does not match").
- Fresh checkout (everything fetched from GitHub, `lake exe cache get && lake build`): builds
  (7954 jobs), mock-theta-census at the pinned commit, manifest unchanged; axioms as above.

## Submitting

https://submit.palomar-registry.org/ with the repository, the full SHA of the pushed commit
(`git rev-parse HEAD`) and the project path; sign in with GitHub to prove write access; keep the
status page link (Palomar does not send email).
