module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MockTheta.IrrV243Cor105

/-!
# Irrationality of Ramanujan's third-order mock theta functions at `q = 1/b` (solution)

The definitions below are copied verbatim from `Challenge.lean`. The proofs identify each series
with the one of the formalisation `MockTheta` (mock-theta-census, `lean/`), where the theorem is
`MockTheta.V243.corollary105`, and read off the summability from the irrationality.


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

open MockTheta.V239 MockTheta.V243

lemma abs_inv_lt_one {b : ℤ} (hb : 2 ≤ |b|) : |(b : ℝ)⁻¹| < 1 := by
  have h2 : (2 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast hb
  rw [abs_inv]
  exact inv_lt_one_of_one_lt₀ (by linarith)

lemma abs_pow_lt_one {q : ℝ} (hq : |q| < 1) (k : ℕ) : |q ^ (k + 1)| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg q) hq (by omega)

lemma one_add_pow_pos {q : ℝ} (hq : |q| < 1) (k : ℕ) : 0 < 1 + q ^ (k + 1) := by
  have := abs_pow_lt_one hq k
  linarith [neg_abs_le (q ^ (k + 1))]

lemma one_sub_pow_pos {q : ℝ} (hq : |q| < 1) (k : ℕ) : 0 < 1 - q ^ (k + 1) := by
  have := abs_pow_lt_one hq k
  linarith [le_abs_self (q ^ (k + 1))]

lemma f_eq (q : ℝ) : f q = mtf q := by
  refine tsum_congr fun n ↦ ?_
  rw [fTerm, apoch]
  congr 2
  exact Finset.prod_congr rfl fun k _ ↦ by ring

lemma phi_eq (q : ℝ) : phi q = phi3 q := by
  refine tsum_congr fun n ↦ ?_
  rw [phiTerm, apoch]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by ring

lemma psi_eq (q : ℝ) : psi q = psi3 q := by
  refine tsum_congr fun n ↦ ?_
  rw [psiTerm, apoch]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by ring

lemma nu_eq (q : ℝ) : nu q = nu3 q := by
  refine tsum_congr fun n ↦ ?_
  rw [nuTerm, apoch]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by ring

lemma omega_eq (q : ℝ) : omega q = mtω q := by
  refine tsum_congr fun n ↦ ?_
  rw [omegaTerm, apoch, show 2 * n * (n + 1) = 2 * n ^ 2 + 2 * n by ring]
  congr 2
  exact Finset.prod_congr rfl fun k _ ↦ by ring

lemma chi_eq {q : ℝ} (hq : |q| < 1) : chi q = mtχ q := by
  refine tsum_congr fun n ↦ ?_
  have hA : apoch (-q) q 0 n ≠ 0 := by
    rw [apoch]
    refine Finset.prod_ne_zero_iff.2 fun k _ ↦ ?_
    have := one_add_pow_pos hq k
    rw [show 1 - -q * q ^ (0 + k) = 1 + q ^ (k + 1) by ring]
    exact this.ne'
  have hAC : apoch (-(q ^ 3)) (q ^ 3) 0 n =
      apoch (-q) q 0 n * ∏ k ∈ Finset.range n, (1 - q ^ (k + 1) + q ^ (2 * k + 2)) := by
    rw [apoch, apoch, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by ring
  rw [chiTerm, hAC, mul_comm (q ^ (n ^ 2)), mul_div_mul_left _ _ hA]

lemma rho_eq {q : ℝ} (hq : |q| < 1) : rho q = mtρ q := by
  refine tsum_congr fun n ↦ ?_
  have hA : apoch q (q ^ 2) 0 (n + 1) ≠ 0 := by
    rw [apoch]
    refine Finset.prod_ne_zero_iff.2 fun k _ ↦ ?_
    have := one_sub_pow_pos hq (2 * k)
    rw [show 1 - q * (q ^ 2) ^ (0 + k) = 1 - q ^ (2 * k + 1) by ring]
    exact this.ne'
  have hAC : apoch (q ^ 3) (q ^ 6) 0 (n + 1) = apoch q (q ^ 2) 0 (n + 1) *
      ∏ k ∈ Finset.range (n + 1), (1 + q ^ (2 * k + 1) + q ^ (4 * k + 2)) := by
    rw [apoch, apoch, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by ring
  rw [rhoTerm, hAC, show 2 * n * (n + 1) = 2 * n ^ 2 + 2 * n by ring,
    mul_comm (q ^ (2 * n ^ 2 + 2 * n)), mul_div_mul_left _ _ hA]

/-- A series whose `tsum` is irrational is summable (the `tsum` of a non-summable family is `0`). -/
lemma summable_of_irrational {u : ℕ → ℝ} (h : Irrational (∑' n, u n)) : Summable u := by
  by_contra hs
  rw [tsum_eq_zero_of_not_summable hs] at h
  exact not_irrational_zero h

/-- `f(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem f_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (fTerm (b : ℝ)⁻¹) ∧ Irrational (f (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (f (b : ℝ)⁻¹) 3 := by
  obtain ⟨h1, h2⟩ := (corollary105 hb).1
  rw [← f_eq] at h1 h2
  exact ⟨summable_of_irrational h1, h1, h2⟩

/-- `φ(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem phi_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (phiTerm (b : ℝ)⁻¹) ∧ Irrational (phi (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (phi (b : ℝ)⁻¹) 3 := by
  obtain ⟨h1, h2⟩ := (corollary105 hb).2.1
  rw [← phi_eq] at h1 h2
  exact ⟨summable_of_irrational h1, h1, h2⟩

/-- `ψ(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem psi_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (psiTerm (b : ℝ)⁻¹) ∧ Irrational (psi (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (psi (b : ℝ)⁻¹) 3 := by
  obtain ⟨h1, h2⟩ := (corollary105 hb).2.2.1
  rw [← psi_eq] at h1 h2
  exact ⟨summable_of_irrational h1, h1, h2⟩

/-- `ν(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem nu_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (nuTerm (b : ℝ)⁻¹) ∧ Irrational (nu (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (nu (b : ℝ)⁻¹) 3 := by
  obtain ⟨h1, h2⟩ := (corollary105 hb).2.2.2.1
  rw [← nu_eq] at h1 h2
  exact ⟨summable_of_irrational h1, h1, h2⟩

/-- `ω(1/b)` is irrational with irrationality exponent at most `3`, for every integer `|b| ≥ 2`. -/
theorem omega_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (omegaTerm (b : ℝ)⁻¹) ∧ Irrational (omega (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (omega (b : ℝ)⁻¹) 3 := by
  obtain ⟨h1, h2⟩ := (corollary105 hb).2.2.2.2.1
  rw [← omega_eq] at h1 h2
  exact ⟨summable_of_irrational h1, h1, h2⟩

/-- `χ(1/b)` is irrational with irrationality exponent at most `168/53`, for every integer
`|b| ≥ 2`. -/
theorem chi_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (chiTerm (b : ℝ)⁻¹) ∧ Irrational (chi (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (chi (b : ℝ)⁻¹) (168 / 53) := by
  obtain ⟨h1, h2⟩ := (corollary105 hb).2.2.2.2.2.1
  rw [← chi_eq (abs_inv_lt_one hb)] at h1 h2
  exact ⟨summable_of_irrational h1, h1, h2⟩

/-- `ρ(1/b)` is irrational with irrationality exponent at most `168/53`, for every integer
`|b| ≥ 2`. -/
theorem rho_irrational (b : ℤ) (hb : 2 ≤ |b|) :
    Summable (rhoTerm (b : ℝ)⁻¹) ∧ Irrational (rho (b : ℝ)⁻¹) ∧
      IrrationalityExponentLE (rho (b : ℝ)⁻¹) (168 / 53) := by
  obtain ⟨h1, h2⟩ := (corollary105 hb).2.2.2.2.2.2
  rw [← rho_eq (abs_inv_lt_one hb)] at h1 h2
  exact ⟨summable_of_irrational h1, h1, h2⟩

end ThirdOrderMockTheta
