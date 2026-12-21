module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Irrationality of Ramanujan's third-order mock theta functions at `q = 1/b`

For every integer `b` with `|b| ≥ 2`, the values at `q = 1/b` of Ramanujan's seven third-order
mock theta functions `f, φ, ψ, ν, ω, χ, ρ` are irrational, with irrationality exponent at most `3`
for `f, φ, ψ, ν, ω` and at most `168/53` for `χ, ρ`.

Each function is the sum `∑' n, term q n` of its classical series (Watson, *The final problem: an
account of the mock theta functions*, J. London Math. Soc. 11 (1936)). For `|q| < 1` every series
converges absolutely; each theorem also states the summability at `q = 1/b`, so the `tsum` is the
actual sum of the series. Products are written out over `Finset.range`, with the index shifted to
start at `0`.
-/

@[expose] public section

open Filter

namespace ThirdOrderMockTheta

/-- The irrationality exponent of `ξ` is at most `m`: for every `ε > 0` and every sufficiently
large denominator `q`, `|ξ − p/q| ≥ q^{−(m+ε)}` for all integers `p`. Equivalently, for every
`ε > 0` the inequality `0 < |ξ − p/q| < q^{−(m+ε)}` has only finitely many solutions `p/q`, `q ≥ 1`
(for irrational `ξ`), i.e. `μ(ξ) ≤ m` for the usual irrationality exponent `μ`. -/
def IrrationalityExponentLE (ξ m : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(m + ε)) ≤ |ξ - p / q|

/-- The `n`-th term of `f`: `q^{n²} / ((1 + q)(1 + q²)⋯(1 + qⁿ))²`. -/
noncomputable def fTerm (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (n ^ 2) / (∏ k ∈ Finset.range n, (1 + q ^ (k + 1))) ^ 2

/-- Ramanujan's third-order mock theta function `f(q) = Σ_{n≥0} q^{n²}/(−q; q)_n²`. -/
noncomputable def f (q : ℝ) : ℝ := ∑' n, fTerm q n

/-- The `n`-th term of `φ`: `q^{n²} / ((1 + q²)(1 + q⁴)⋯(1 + q^{2n}))`. -/
noncomputable def phiTerm (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (n ^ 2) / ∏ k ∈ Finset.range n, (1 + q ^ (2 * k + 2))

/-- Ramanujan's third-order mock theta function `φ(q) = Σ_{n≥0} q^{n²}/(−q²; q²)_n`. -/
noncomputable def phi (q : ℝ) : ℝ := ∑' n, phiTerm q n

/-- The `n`-th term of `ψ` (the term `n + 1` of the classical series, which starts at `1`):
`q^{(n+1)²} / ((1 − q)(1 − q³)⋯(1 − q^{2n+1}))`. -/
noncomputable def psiTerm (q : ℝ) (n : ℕ) : ℝ :=
  q ^ ((n + 1) ^ 2) / ∏ k ∈ Finset.range (n + 1), (1 - q ^ (2 * k + 1))

/-- Ramanujan's third-order mock theta function `ψ(q) = Σ_{n≥1} q^{n²}/(q; q²)_n`. -/
noncomputable def psi (q : ℝ) : ℝ := ∑' n, psiTerm q n

/-- The `n`-th term of `ν`: `q^{n(n+1)} / ((1 + q)(1 + q³)⋯(1 + q^{2n+1}))`. -/
noncomputable def nuTerm (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (n * (n + 1)) / ∏ k ∈ Finset.range (n + 1), (1 + q ^ (2 * k + 1))

/-- Ramanujan's third-order mock theta function `ν(q) = Σ_{n≥0} q^{n(n+1)}/(−q; q²)_{n+1}`. -/
noncomputable def nu (q : ℝ) : ℝ := ∑' n, nuTerm q n

/-- The `n`-th term of `ω`: `q^{2n(n+1)} / ((1 − q)(1 − q³)⋯(1 − q^{2n+1}))²`. -/
noncomputable def omegaTerm (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (2 * n * (n + 1)) / (∏ k ∈ Finset.range (n + 1), (1 - q ^ (2 * k + 1))) ^ 2

/-- Ramanujan's third-order mock theta function `ω(q) = Σ_{n≥0} q^{2n(n+1)}/(q; q²)_{n+1}²`. -/
noncomputable def omega (q : ℝ) : ℝ := ∑' n, omegaTerm q n

/-- The `n`-th term of `χ`: `q^{n²} / ∏_{k=1}^{n} (1 − q^k + q^{2k})`. -/
noncomputable def chiTerm (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (n ^ 2) / ∏ k ∈ Finset.range n, (1 - q ^ (k + 1) + q ^ (2 * k + 2))

/-- Ramanujan's third-order mock theta function
`χ(q) = Σ_{n≥0} q^{n²}/∏_{k=1}^{n}(1 − qᵏ + q^{2k})`. -/
noncomputable def chi (q : ℝ) : ℝ := ∑' n, chiTerm q n

/-- The `n`-th term of `ρ`: `q^{2n(n+1)} / ∏_{k=0}^{n} (1 + q^{2k+1} + q^{4k+2})`. -/
noncomputable def rhoTerm (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (2 * n * (n + 1)) / ∏ k ∈ Finset.range (n + 1), (1 + q ^ (2 * k + 1) + q ^ (4 * k + 2))

/-- Ramanujan's third-order mock theta function
`ρ(q) = Σ_{n≥0} q^{2n(n+1)}/∏_{k=0}^{n}(1 + q^{2k+1} + q^{4k+2})`. -/
noncomputable def rho (q : ℝ) : ℝ := ∑' n, rhoTerm q n

/-- `f(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem f_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (fTerm (b : ℝ)⁻¹) ∧ Irrational (f (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (f (b : ℝ)⁻¹) 3 := by
  sorry

/-- `φ(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem phi_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (phiTerm (b : ℝ)⁻¹) ∧ Irrational (phi (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (phi (b : ℝ)⁻¹) 3 := by
  sorry

/-- `ψ(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem psi_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (psiTerm (b : ℝ)⁻¹) ∧ Irrational (psi (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (psi (b : ℝ)⁻¹) 3 := by
  sorry

/-- `ν(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem nu_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (nuTerm (b : ℝ)⁻¹) ∧ Irrational (nu (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (nu (b : ℝ)⁻¹) 3 := by
  sorry

/-- `ω(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem omega_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (omegaTerm (b : ℝ)⁻¹) ∧ Irrational (omega (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (omega (b : ℝ)⁻¹) 3 := by
  sorry

/-- `χ(1/b)` is irrational with irrationality exponent at most `168/53`, for every integer
`|b| ≥ 2`. -/
theorem chi_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (chiTerm (b : ℝ)⁻¹) ∧ Irrational (chi (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (chi (b : ℝ)⁻¹) (168 / 53) := by
  sorry

/-- `ρ(1/b)` is irrational with irrationality exponent at most `168/53`, for every integer
`|b| ≥ 2`. -/
theorem rho_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (rhoTerm (b : ℝ)⁻¹) ∧ Irrational (rho (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (rho (b : ℝ)⁻¹) (168 / 53) := by
  sorry

end ThirdOrderMockTheta
