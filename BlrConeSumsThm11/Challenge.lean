module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Instances.Rat

/-!
# The cone sums `P₁`, `P₃` of Bringmann, Lovejoy and Rolen as `q`-hypergeometric series

Theorem 1.1 of hexagon:2612.04997v1. For `α ∈ {1, 3}` let
`N⁻_α(Q) = Σ_{|X| ≤ |Y|} w(X, Y)·(−1)^{n+ν}·Q^{(5Y² − 3X² + 3α² − 5)/120}`, the sum over
`(n, ν) ∈ ℤ²` with `X = 10n + α`, `Y = 6ν + 1`, and `w = ½` if `|X| = |Y|`, `w = 1` otherwise;
`P₁ = N⁻₃` and `P₃ = N⁻₁`. These are the coefficients of the Maass cusp forms of Bringmann,
Lovejoy and Rolen for `k = ℓ = 1` at the terms of negative index. Then, in `ℚ[[Q]]`,
`P₁ = −½(Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1} = −½·Σ_{n≥0} (Q)_n Q^{n+1} h_n`,
`P₃ = ½(Q)∞·(1 − Σ_{a,b≥1} Q^{ab}/(Q)_{a+b}) = ½(1 − Σ_{n≥1} (Q)_{n−1} Q^n h_n)`,
with `h_n = Σ_i [n; i]_Q` the Rogers–Szegő polynomial at `1`.

All sums and the product are taken in the topology of coefficientwise convergence on `ℚ[[Q]]`
(`PowerSeries.WithPiTopology`); the statement asserts that every sum converges to the value
named. The variable `Q` is `PowerSeries.X`.
-/

@[expose] public section

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

namespace BlrConeSums

/-- `(Q; Q)_n = ∏_{i<n} (1 − Q^{i+1})`. -/
noncomputable def qPoch (n : ℕ) : ℚ⟦X⟧ := ∏ i ∈ range n, (1 - X ^ (i + 1))

/-- The Gaussian binomial coefficient `[n; i]_Q = (Q)_n/((Q)_i (Q)_{n−i})` for `i ≤ n`. -/
noncomputable def qBinom (n i : ℕ) : ℚ⟦X⟧ := qPoch n * (qPoch i)⁻¹ * (qPoch (n - i))⁻¹

/-- The Rogers–Szegő polynomial at `1`: `h_n = Σ_{i=0}^{n} [n; i]_Q`. -/
noncomputable def rogersSzego (n : ℕ) : ℚ⟦X⟧ := ∑ i ∈ range (n + 1), qBinom n i

/-- The term of the cone sum `N⁻_α` at `(n, ν) ∈ ℤ²`: with `X = 10n + α`, `Y = 6ν + 1`, it is
`w·(−1)^{n+ν}·Q^{(5Y² − 3X² + 3α² − 5)/120}` if `|X| ≤ |Y|` (`w = ½` if `|X| = |Y|`, else `1`),
and `0` otherwise. On the cone the numerator of the exponent is a non-negative multiple of `120`
for `α = 1, 3`. -/
noncomputable def coneTerm (α : ℤ) (p : ℤ × ℤ) : ℚ⟦X⟧ :=
  if |10 * p.1 + α| ≤ |6 * p.2 + 1| then
    C (if |10 * p.1 + α| = |6 * p.2 + 1| then (1 / 2 : ℚ) else 1) *
      (-1) ^ (p.1 + p.2).natAbs *
      X ^ ((5 * (6 * p.2 + 1) ^ 2 - 3 * (10 * p.1 + α) ^ 2 + 3 * α ^ 2 - 5) / 120).toNat
  else 0

/-- **Theorem 1.1** (hexagon:2612.04997v1). The cone sums `P₁ = N⁻₃` and `P₃ = N⁻₁` converge, as do
the double sums `D₁ = Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}`, `D₃ = Σ_{a,b≥1} Q^{ab}/(Q)_{a+b}` (written
over `(a − 1, b − 1) ∈ ℕ²`), the single sums `S₁ = Σ_{n≥0} (Q)_n Q^{n+1} h_n`,
`S₃ = Σ_{n≥1} (Q)_{n−1} Q^n h_n` (written over `n − 1 ∈ ℕ`) and the product
`(Q)∞ = ∏_{i≥0} (1 − Q^{i+1})`, and
`2P₁ = −(Q)∞·D₁ = −S₁`, `2P₃ = (Q)∞·(1 − D₃) = 1 − S₃`. -/
theorem theorem_1_1 : ∃ P₁ P₃ E D₁ D₃ S₁ S₃ : ℚ⟦X⟧,
    HasSum (coneTerm 3) P₁ ∧ HasSum (coneTerm 1) P₃ ∧
    HasProd (fun i : ℕ ↦ (1 : ℚ⟦X⟧) - X ^ (i + 1)) E ∧
    HasSum (fun p : ℕ × ℕ ↦ X ^ ((p.1 + 1) * (p.2 + 1)) * (qPoch (p.1 + p.2 + 1))⁻¹) D₁ ∧
    HasSum (fun p : ℕ × ℕ ↦ X ^ ((p.1 + 1) * (p.2 + 1)) * (qPoch (p.1 + p.2 + 2))⁻¹) D₃ ∧
    HasSum (fun n : ℕ ↦ qPoch n * X ^ (n + 1) * rogersSzego n) S₁ ∧
    HasSum (fun n : ℕ ↦ qPoch n * X ^ (n + 1) * rogersSzego (n + 1)) S₃ ∧
    2 * P₁ = -(E * D₁) ∧ 2 * P₁ = -S₁ ∧
    2 * P₃ = E * (1 - D₃) ∧ 2 * P₃ = 1 - S₃ := by
  sorry

end BlrConeSums
