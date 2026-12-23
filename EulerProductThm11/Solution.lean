module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import MockTheta.IrrEuler

/-!
# Irrationality exponent of Euler's product `∏ (1 − b⁻ⁿ)` (solution)

For every integer `b` with `|b| ≥ 2`, Euler's product `(1/b; 1/b)_∞ = ∏_{n ≥ 1} (1 − b⁻ⁿ)` is
irrational, and its irrationality exponent is at most `41π²/(21π² − 30) = 2.2828…` (Theorem 1.1 of
hexagon:2612.04450v1; the earlier bound is Bundschuh's `7/3`).

The product is stated as the limit of its partial products `∏_{n < N} (1 − (1/b)^{n+1})`, so no
convention for infinite products enters the statement; the limit is unique.

The definition below is copied verbatim from `Challenge.lean`. It is the definition `IrrExpLe` of
the formalisation `MockTheta` (mock-theta-census, `lean/`), where the theorem is
`MockTheta.V239.theorem253` (file `MockTheta/IrrEuler.lean`).
-/

@[expose] public section

open Filter Topology

namespace EulerProduct

/-- The irrationality exponent of `ξ` is at most `m`: for every `ε > 0` and every sufficiently
large denominator `q`, `|ξ − p/q| ≥ q^{−(m+ε)}` for all integers `p`. Equivalently, for every
`ε > 0` the inequality `0 < |ξ − p/q| < q^{−(m+ε)}` has only finitely many solutions `p/q`, `q ≥ 1`
(for irrational `ξ`), i.e. `μ(ξ) ≤ m` for the usual irrationality exponent `μ`. -/
def IrrationalityExponentLE (ξ m : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(m + ε)) ≤ |ξ - p / q|

/-- **Theorem 1.1.** For every integer `b` with `|b| ≥ 2`, the partial products of Euler's
product `∏_{n ≥ 1} (1 − b⁻ⁿ)` converge to an irrational number `ξ` with irrationality exponent at
most `41π²/(21π² − 30)`. -/
theorem eulerProduct_irrational (b : ℤ) (hb : 2 ≤ |b|) : ∃ ξ : ℝ,
    Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (1 - ((b : ℝ)⁻¹) ^ (n + 1))) atTop (𝓝 ξ) ∧
      Irrational ξ ∧
      IrrationalityExponentLE ξ (41 * Real.pi ^ 2 / (21 * Real.pi ^ 2 - 30)) := by
  exact MockTheta.V239.theorem253 b hb

end EulerProduct
