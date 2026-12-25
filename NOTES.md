# Notes (status of the Palomar entries in this repository)

This repository holds thin wrappers for the Palomar Registry (https://palomar-registry.org) around
results formalised in https://github.com/Quasimondo/mock-theta-census (Lake package `MockTheta`,
folder `lean/`). One subfolder per entry; each is submitted separately with its folder as the
project path. Instances working on mock-theta-census: check here before preparing a new entry.

## Entries

| Folder | Result | mock-theta-census pin | Status |
|---|---|---|---|
| `IrrationalityCor54` | Irrationality paper (hexagon:2612.04450v1), Corollary 5.4: the seven third-order mock theta functions at `q = 1/b`, `\|b\| ≥ 2` | `ad5901ebc1f6c9b3f46feeb1935d37157c46a5e3` (= `lean/` of `e56de13`, tag `lean-root-e56de13`) | first submission (`f125a71`) failed: read-only build directory; fixed, resubmitted 21 Dec 2026 (`5e8483d`); mechanical verification passed; editorial review asked for the paper source as `type: paper`, `relationship: formalizes` (not `original-proof`); fixed, third submission 21 Dec 2026 |; **registered as PALOMAR-2026-12-22-000038** (v1, published 2026-12-22T06:31:33Z, commit `58b7a97`)
| `EulerProductThm11` | Irrationality paper (hexagon:2612.04450v1), Theorem 1.1: Euler's product `∏ (1 − b⁻ⁿ)`, `\|b\| ≥ 2`, `μ ≤ 41π²/(21π² − 30)` | `ad5901ebc1f6c9b3f46feeb1935d37157c46a5e3` (same as above) | a new entry (not an update of `IrrationalityCor54`); submitted 23 Dec 2026 at `6315b78` (project path and Comparator configuration set explicitly to `EulerProductThm11/`, as the form defaults to the first entry); pre-submission check passed; mechanical verification passed (2026-12-23T15:04:49Z); editorial review passed; registration confirmed by the author 2026-12-23; **registered as PALOMAR-2026-12-24-000116** (v1, published 2026-12-24T07:14:46Z, commit `6315b78`) |
| `BlrConeSumsThm11` | BLR k = 1 paper (hexagon:2612.04997v1), Theorem 1.1: `P₁ = −½(Q)∞D₁ = −½S₁`, `P₃ = ½(Q)∞(1 − D₃) = ½(1 − S₃)` in `ℚ[[Q]]` | `ad5901ebc1f6c9b3f46feeb1935d37157c46a5e3` (same as above) | a new entry; prepared 23 Dec 2026 (commit `76ad9d2`), `EulerProductThm11` published 24 Dec 2026; submitted 24 Dec 2026 at `ff131c3`; mechanical verification and editorial review passed; submitted for publication 24 Dec 2026; **registered as PALOMAR-2026-12-24-000292** (v1, published 2026-12-24T21:17:34Z, commit `ff131c3`) |
| `G3JangLoebrich` | g₃ paper (hexagon:2612.05061v1), Theorem 3.2 with Lemma 2.1 (b) and Corollary 4.1: `G_m = F^tail = F^Sch = F^fwd` in `K(x)`, the poles, uniqueness for the shift equation, the corrected Conjecture 2.8 of Jang–Löbrich | `3774340ec8e2c9c3d7fcede9370ea1c94803c0ec` (= `lean/` of `e866d958`, tag `lean-root-e866d95`) | a new entry; prepared 25 Dec 2026; submitted 25 Dec 2026 at `cb87fe9`; review comments (Jang–Löbrich source as `adapts`; finite-factor convention for `(x, q/x; q)_∞ = 0` in the module documentation) came after the publication request and are fixed in a later commit, to be submitted as version 2 once v1 is published; **registered as PALOMAR-2026-12-25-000145** (v1, published 2026-12-25T12:23:02Z, commit `cb87fe9`); **v2 published 2026-12-25T15:19:56Z** (commit `796d794`, review fixes) |
| `G3RadialLimits` | g₃ paper (hexagon:2612.05061v1), Theorems 5.2, 7.2 and Corollaries 5.3, 7.3: the radial limits of `g₃ − M` at every cusp, without the cited results of Jang–Löbrich (both proved in MockTheta) | `be4aba7b5800a7b6190066ca083f5eafebd8b1a8` (= `lean/` of `a12233dd`, tag `lean-root-a12233d`) | a new entry; prepared 25 Dec 2026; `G3JangLoebrich` v2 (`796d794`) published 25 Dec 2026, 15:19 UTC; submitted 25 Dec 2026 at `004faac` |

## How an entry is built

- `Challenge.lean` imports only Mathlib and defines everything it states (Palomar rule); the
  `Solution.lean` repeats those definitions verbatim (Comparator compares definition bodies) and
  proves the theorems from `MockTheta` through bridge lemmas.
- Palomar lets a dependency write only below `<package>/.lake` and ignores Lake's `subDir`, so
  mock-theta-census is required at a commit whose tree is its `lean/` folder (a parentless commit
  tagged `lean-root-<sha7>`, made with `git commit-tree <sha>:lean`), not with `subDir = "lean"`.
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
- Fresh checkout (everything fetched from GitHub, `lake exe cache get && lake build`), with the
  sources of MockTheta and RogersRamanujan read-only and only their `.lake` writable (as in
  Palomar's sandbox): builds (7954 jobs), manifest unchanged; axioms as above.

## Checks for `EulerProductThm11` (23 Dec 2026)

- `lake build`: both modules build; the only warning is the intended `sorry` of `Challenge.lean`.
  `#print axioms EulerProduct.eulerProduct_irrational`: only `propext`, `Classical.choice`,
  `Quot.sound`. The proof is `MockTheta.V239.theorem253` (file `MockTheta/IrrEuler.lean`).
- `lake comparator --inadvisably-no-sandbox`: "Your solution is okay!". Negative control:
  changing `≤` to `<` in the Challenge's `IrrationalityExponentLE` fails ("Const does not match").
- Fresh copy (`.lake` removed, everything fetched, `lake exe cache get && lake build`) with the
  sources of MockTheta and RogersRamanujan read-only and only their `.lake` writable: builds
  (7856 jobs), manifest unchanged; axioms as above.
- `formalization.yaml` validated against the published JSON schema (`jsonschema`); the source is
  `type: paper`, `relationship: formalizes`, as the editorial review asked for the first entry.

## Checks for `BlrConeSumsThm11` (23 Dec 2026)

- Challenge checked numerically from its own definitions before the proof was written: every
  exponent of the cone sums is an exact multiple of 120, the expansions of `P₁`, `P₃` are those
  printed in the paper, and the four identities hold up to `Q³⁹` (exact rational arithmetic).
- `lake build`: both modules build; the only warning is the intended `sorry` of `Challenge.lean`.
  `#print axioms BlrConeSums.theorem_1_1`: only `propext`, `Classical.choice`, `Quot.sound`. The
  proof is `MockTheta.ZS.theorem103` and `MockTheta.BlrRadial.corollary58` (in `ℚ[[s]]`, `Q = s²`,
  discrete topology on `ℚ`), carried to `ℚ[[Q]]` by `PowerSeries.expand 2`.
- `lake comparator --inadvisably-no-sandbox`: "Your solution is okay!". Negative control:
  changing `1 - S₃` to `1 + S₃` in the Challenge fails ("statement do not match").
- Fresh copy (`.lake` removed, everything fetched, `lake exe cache get && lake build`) with the
  sources of MockTheta and RogersRamanujan read-only and only their `.lake` writable: builds
  (7613 jobs), manifest unchanged, MockTheta at the pin; axioms as above.
- `formalization.yaml` validated against the published JSON schema.

## Checks for `G3JangLoebrich` (25 Dec 2026)

- New pin: the g₃ files (`MockTheta/G3Shift`, `G3Unify`, `G3RatFunc`, `G3Cor102`, added on
  22 Dec 2026) are not in `e56de13`, so this entry pins `lean/` of `e866d958` (tag
  `lean-root-e866d95`); `lake-manifest.json` of mock-theta-census is unchanged between the pins.
- `lake build`: both modules build; the only warnings are the two intended `sorry`s of
  `Challenge.lean`. `#print axioms` on `theorem_3_2`, `corollary_4_1`: only `propext`,
  `Classical.choice`, `Quot.sound`. The proofs are `MockTheta.G3.theorem250_ratFunc`,
  `theorem250_dvd`, `lemmaP317_b_ratFunc`, `corollary102_a`, `_b`, `_c`; the Challenge's
  definitions agree with those of `MockTheta` by unfolding, and `shift` is `g3_subst` (`shift_eq`).
- `lake comparator --inadvisably-no-sandbox`: "Your solution is okay!". Negative control:
  changing `(1 + X ^ m) ∣ Npoly m q` to `(1 - X ^ m) ∣ Npoly m q` in the Challenge fails
  ("statement do not match").
- Fresh copy (`.lake` removed, everything fetched, `lake exe cache get && lake build`) with the
  sources of MockTheta and RogersRamanujan read-only and only their `.lake` writable: builds
  (6505 jobs), manifest unchanged, MockTheta at the pin; axioms as above.
- `formalization.yaml` validated against the published JSON schema.

## Checks for `G3RadialLimits` (25 Dec 2026)

- New pin: identity (7) and Theorem 2.5 of Jang–Löbrich were proved in MockTheta on 25 Dec 2026
  (`MockTheta/N77BJL7.lean`, `N77BJL25.lean`, commits `3288bbde`, `e47a4520`), so this entry pins
  `lean/` of `a12233dd` (tag `lean-root-a12233d`).
- Challenge definitions and statements generated from the MockTheta sources (`g3_*` names kept,
  `(a; q)_n`, `(a; q)_∞` notation replaced by `qPoch`, `qPochInf`), so they agree by unfolding.
- `lake build`: both modules build; the only warnings in the entry are the six intended `sorry`s
  of `Challenge.lean`. `#print axioms` on all six theorems: only `propext`, `Classical.choice`,
  `Quot.sound`.
- `lake comparator --inadvisably-no-sandbox`: "Your solution is okay!". Negative control:
  changing `3 * (1 / 2 - A / B)` to `2 * (1 / 2 - A / B)` in the limit of `theorem_7_2` fails
  ("statement do not match").
- Fresh copy (everything fetched, `lake exe cache get && lake build`) with the sources of
  MockTheta and RogersRamanujan read-only: builds (18497 jobs), manifest unchanged, MockTheta at
  the pin.
- `formalization.yaml` validated against the published JSON schema.

## Submitting

https://submit.palomar-registry.org/ with the repository, the full SHA of the pushed commit
(`git rev-parse HEAD`) and the project path; sign in with GitHub to prove write access; keep the
status page link (Palomar does not send email).

## Lessons from the reviews

- With several entries in the repository, the submission form defaults to the first folder for the
  project path and the Comparator configuration; set both to the new entry's folder explicitly.

- A result first published in a paper is `type: paper` (or `article`, `book`) with
  `relationship: formalizes`; `type: original-proof` is only for results first presented by the
  formalisation itself.

- A Challenge that uses the topology of `ℚ` with few imports elaborates it through
  `Rat.instMetricSpace`; with the imports of the Solution the same statement may elaborate through
  `Rat.instNormedField`, and Comparator then reports that the statements do not match. Fix in the
  Solution: `attribute [local instance 1100] MetricSpace.toPseudoMetricSpace Rat.instMetricSpace`.
- Palomar allows one active submission per submitter at a time: submit the next entry only after
  the previous one is published.
