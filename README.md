# Quasimondo-Lean

Lean 4 packages for the [Palomar registry](https://palomar-registry.org/), one per registered
result. Each subfolder is a self-contained Lake project with a `Challenge.lean` (the statement,
over Mathlib only), a `Solution.lean` (the proof) and a `comparator.json`.

| Folder | Result |
|---|---|
| [`IrrationalityCor54/`](IrrationalityCor54/) | Irrationality of Ramanujan's seven third-order mock theta functions at `q = 1/b`, `\|b\| ≥ 2`, with exponents `≤ 3` and `≤ 168/53` (Corollary 5.4 of hexagon:2612.04450v1) |
| [`EulerProductThm11/`](EulerProductThm11/) | Irrationality of Euler's product `∏ (1 − b⁻ⁿ)` for integers `\|b\| ≥ 2`, with exponent `≤ 41π²/(21π² − 30) = 2.2828…` (Theorem 1.1 of hexagon:2612.04450v1) |
| [`BlrConeSumsThm11/`](BlrConeSumsThm11/) | The cone sums `P₁`, `P₃` (negative coefficients of the Maass forms of Bringmann, Lovejoy and Rolen for `F₁(1,1;q)`, `F₃(1,1;q)`) as double and single `q`-hypergeometric series in `ℚ[[Q]]` (Theorem 1.1 of hexagon:2612.04997v1) |
| [`G3JangLoebrich/`](G3JangLoebrich/) | The finite expressions for the universal mock theta function `g₃` at a primitive `m`-th root of unity are one rational function `G_m`, the unique rational solution of `f(xq) + x³f(x) + x² + x = 0`; the conjecture of Jang and Löbrich in corrected form (Theorem 3.2, Lemma 2.1 (b), Corollary 4.1 of hexagon:2612.05061v1) |
| [`G3RadialLimits/`](G3RadialLimits/) | Radial limits of the universal mock theta function `g₃(ζ_b^a q^A, q^B)`, corrected by an explicit theta quotient from a fixed set `{0, M⁺, M⁻, M⁺/2, M⁻/2}`, at every root of unity, in closed form (Theorems 5.2, 7.2 and Corollaries 5.3, 7.3 of hexagon:2612.05061v1) |

The proofs come from the formalisation in
[mock-theta-census](https://github.com/Quasimondo/mock-theta-census) (folder `lean/`), pinned to a
commit in each package's `lakefile.toml` and `lake-manifest.json`.

To check a package: `cd <folder> && lake exe cache get && lake build`.

Licence: MIT (`LICENSE`).
