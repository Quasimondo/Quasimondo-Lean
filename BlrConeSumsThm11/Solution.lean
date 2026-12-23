module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Instances.Rat
public import Mathlib.RingTheory.PowerSeries.Expand
public import MockTheta.BlrCor58
public import MockTheta.Theorem103
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import Mathlib.RingTheory.MvPowerSeries.LinearTopology

/-!
# The cone sums `P₁`, `P₃` of Bringmann, Lovejoy and Rolen as `q`-hypergeometric series (solution)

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

The definitions `qPoch`, `qBinom`, `rogersSzego`, `coneTerm` and the statement of `theorem_1_1`
are copied verbatim from `Challenge.lean`. The mathematics is that of the formalisation
`MockTheta` (mock-theta-census, `lean/`), which works in `K[[s]]` with `Q = s²`, `K` a field with
`2 ≠ 0`, and the discrete topology on `K` (`PowerSeries.DiscreteTopology`): there
`2P₁ = −(Q)∞·D₁` and `2P₃ = −A′₋₁` are `MockTheta.ZS.theorem103` (file `MockTheta/Theorem103.lean`,
with the cone sums `MockTheta.ZS.Nminus` of `MockTheta/LemmaP130.lean` and the double sums
`MockTheta.ZS.Ap` of `MockTheta/Theorem213.lean`), and `2P₁ = −𝔖₀`, `2P₃ = 1 − 𝔖₁` are
`MockTheta.BlrRadial.corollary58` (file `MockTheta/BlrCor58.lean`, with
`𝔖_c = MockTheta.BlrRadial.bld_Sf K c` of `MockTheta/BlrRadialCone.lean`).

The namespace `BlrConeSums.Bridge` carries these statements to `ℚ[[Q]]`. Its first part (before
the definitions, where only the discrete topology is in scope) restates the convergence in
`ℚ[[s]]` coefficientwise: every coefficient of the partial sums is eventually constant. Its second
part uses the substitution `Q ↦ s²`, `Bridge.toS = PowerSeries.expand 2`, an injective ring
homomorphism `ℚ[[Q]] → ℚ[[s]]` which maps every family of the statement termwise to the family
of `MockTheta` (`toS_coneTerm`, `toS_dterm`, `toS_sterm`, `toS_one_sub`); a family whose image
has eventually constant coefficients converges coefficientwise for the usual topology of `ℚ`,
and its sum maps to the sum of the image (`exists_hasSum`, `exists_hasProd`).
-/

@[expose] public section

open PowerSeries Finset

namespace BlrConeSums.Bridge

/-! ## The statements of `MockTheta` in `ℚ[[s]]`, `Q = s²`, coefficientwise -/

section SWorld

open Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology
open MockTheta.ZS MockTheta.BlrRadial MockTheta.BlrRoots

/-- A sum in `ℚ[[s]]` for the discrete topology on `ℚ`: every coefficient of the partial sums is
eventually the coefficient of the sum. -/
lemma coeff_of_hasSum {ι : Type*} {f : ι → ℚ⟦X⟧} {S : ℚ⟦X⟧} (h : HasSum f S) (d : ℕ) :
    ∀ᶠ s : Finset ι in atTop, coeff d (∑ i ∈ s, f i) = coeff d S := by
  rw [HasSum, SummationFilter.unconditional_filter,
    PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  exact h d

/-- A product in `ℚ[[s]]` for the discrete topology on `ℚ`: every coefficient of the partial
products is eventually the coefficient of the product. -/
lemma coeff_of_hasProd {ι : Type*} {f : ι → ℚ⟦X⟧} {S : ℚ⟦X⟧} (h : HasProd f S) (d : ℕ) :
    ∀ᶠ s : Finset ι in atTop, coeff d (∏ i ∈ s, f i) = coeff d S := by
  rw [HasProd, SummationFilter.unconditional_filter,
    PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  exact h d

/-- `P₁ = 𝒩⁻_{(3,1)}` is the sum of its terms, indexed by `(n′, ν)`. -/
lemma hasSum_cone3 :
    HasSum (fun p : ℤ × ℤ ↦ coneT (K := ℚ) 3 1 p.swap) (Nminus 3 1) := by
  have h := (fold (K := ℚ) 0 (by norm_num) two_ne_zero (hasSum_fam 0 (by norm_num))).1
  simp only [CharP.cast_eq_zero, mul_zero, sub_zero] at h
  exact (Equiv.prodComm ℤ ℤ).hasSum_iff.2 h.hasSum

/-- `P₃ = 𝒩⁻_{(1,1)}` is the sum of its terms, indexed by `(n′, ν)`. -/
lemma hasSum_cone1 :
    HasSum (fun p : ℤ × ℤ ↦ coneT (K := ℚ) 1 1 p.swap) (Nminus 1 1) := by
  have h := (fold (K := ℚ) 1 le_rfl two_ne_zero (hasSum_fam 1 le_rfl)).1
  norm_num at h
  exact (Equiv.prodComm ℤ ℤ).hasSum_iff.2 h.hasSum

/-- `(Q)∞ = ∏_{i≥0} (1 − Q^{i+1})` in `K[[s]]`. -/
lemma hasProd_PQ {K : Type*} [Field K] :
    HasProd (fun i : ℕ ↦ (1 : K⟦X⟧) - X ^ (2 * (i + 1))) PQ := by
  have h := hasProd_qPochhammerInf (R := K⟦X⟧) (a := X ^ 2) (q := X ^ 2)
    ((PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 2).2 two_ne_zero)
  rw [PQ]
  convert h using 2 with i
  rw [pow_mul, pow_succ']

/-- The double sum `Σ_{a,b≥1} Q^{ab}/(Q)_{a+b}`, over `(a − 1, b − 1)`: it is
`A′₋₁/(Q)∞ + 1` (as `MockTheta.ZS.hasSum_double` for `A′₀`). -/
lemma hasSum_D3 :
    HasSum (fun p : ℕ × ℕ ↦ (X : ℚ⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 2))
      (∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + -1) + 1) := by
  have hs : Summable (fun p : ℕ × ℕ ↦
      (X : ℚ⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 2)) :=
    summable_of_dvd' tendsto_add_cofinite fun p ↦
      dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _
  have h := hasSum_antidiag hs.hasSum
  have h0 := hasSum_Ap (K := ℚ) (-1)
  rw [← hasSum_nat_add_iff' 2] at h0
  have hsum : ∑ i ∈ range 2, (Pinv i * Ωp ((i : ℤ) + -1) : ℚ⟦X⟧) = -1 := by
    rw [sum_range_succ, sum_range_one,
      show (((0 : ℕ) : ℤ) + -1) = Int.negSucc 0 from rfl,
      show (((1 : ℕ) : ℤ) + -1) = ((0 : ℕ) : ℤ) from rfl,
      show (Ωp ((0 : ℕ) : ℤ) : ℚ⟦X⟧) = 0 from rfl]
    simp [Ωp, Pinv]
  rw [hsum] at h0
  suffices e : (fun n : ℕ ↦ Pinv (n + 2) * Ωp (((n + 2 : ℕ) : ℤ) + -1)) =
      (fun n ↦ ∑ p ∈ antidiagonal n,
        (X : ℚ⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 2)) by
    rw [e] at h0
    rw [show ∀ T : ℚ⟦X⟧, T + 1 = T - -1 from fun T ↦ by ring, h0.unique h]; exact hs.hasSum
  funext n
  rw [show (((n + 2 : ℕ) : ℤ) + -1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
  change Pinv (n + 2) * ∑ a ∈ range (n + 1), (X : ℚ⟦X⟧) ^ (2 * ((a + 1) * (n + 1 - a))) = _
  rw [mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a ha ↦ ?_
  have := mem_range.mp ha
  rw [show a + (n - a) + 2 = n + 2 by omega, show n - a + 1 = n + 1 - a by omega, mul_comm]

/-- `𝔖_c = Σ_n Q^{n+1}(Q)_n h_{n+c}` is the sum of its terms. -/
lemma hasSum_Sf (c : ℕ) : HasSum (fun n : ℕ ↦
    (X : ℚ⟦X⟧) ^ (2 * (n + 1)) * ((X ^ 2 : ℚ⟦X⟧); X ^ 2)_n * blc_h (X ^ 2) (n + c))
    (bld_Sf ℚ c) :=
  (bld_summable_Sf c).hasSum

/-- The four identities in `ℚ[[s]]`: Theorem 103 (`MockTheta.ZS.theorem103`) and Corollary 58 (b)
(`MockTheta.BlrRadial.corollary58`). -/
lemma two_mul_Nminus :
    2 * (Nminus 3 1 : ℚ⟦X⟧) = -(PQ * ∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + 0)) ∧
    2 * (Nminus 3 1 : ℚ⟦X⟧) = -bld_Sf ℚ 0 ∧
    2 * (Nminus 1 1 : ℚ⟦X⟧) = PQ * (1 - (∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + -1) + 1)) ∧
    2 * (Nminus 1 1 : ℚ⟦X⟧) = 1 - bld_Sf ℚ 1 := by
  obtain ⟨⟨D, hD, h1⟩, h3⟩ := theorem103 (K := ℚ) two_ne_zero
  obtain ⟨c1, c3⟩ := (corollary58 (K := ℚ) two_ne_zero).2
  refine ⟨?_, c1, ?_, c3⟩
  · rw [h1, hD.unique hasSum_double]
  · rw [h3, Ap]; ring

end SWorld

end BlrConeSums.Bridge

open scoped PowerSeries.WithPiTopology

/- `Challenge.lean` imports only the four Mathlib files above, and there the topology of `ℚ` in
the statement is found through `Rat.instMetricSpace`. With the imports of `MockTheta` the
instance `Rat.instNormedField` is also in scope and would be found first; it gives the same
topology, but a different term. The two priorities below make the statement of `theorem_1_1`
elaborate to the same term as in `Challenge.lean`. -/
attribute [local instance 1100] MetricSpace.toPseudoMetricSpace Rat.instMetricSpace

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

namespace Bridge

/-! ## The substitution `Q ↦ s²` and the transfer to `ℚ[[Q]]` -/

open Filter Topology
open scoped QTheory
open MockTheta.ZS MockTheta.BlrRadial MockTheta.BlrRoots

/-- The substitution `f(Q) ↦ f(s²)`, a homomorphism `ℚ[[Q]] → ℚ[[s]]`. -/
noncomputable abbrev toS : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := expand 2 two_ne_zero

/-- `f(Q) ↦ f(s²)` is injective. -/
lemma toS_injective : Function.Injective toS := fun a b h ↦ by
  ext d
  have := congrArg (coeff (2 * d)) h
  rwa [coeff_expand_mul, coeff_expand_mul] at this

lemma toS_X_pow (n : ℕ) : toS (X ^ n) = X ^ (2 * n) := by
  rw [map_pow, expand_X, ← pow_mul]

lemma toS_one_sub (i : ℕ) : toS (1 - X ^ (i + 1)) = 1 - X ^ (2 * (i + 1)) := by
  rw [map_sub, map_one, toS_X_pow]

/-- `(Q; Q)_n` in `ℚ[[s]]`. -/
lemma toS_qPoch (n : ℕ) : toS (qPoch n) = ((X ^ 2 : ℚ⟦X⟧); X ^ 2)_n := by
  rw [qPoch, qPochhammer, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [toS_one_sub, pow_mul, pow_succ']

/-- `1/(Q; Q)_n` in `ℚ[[s]]`. -/
lemma toS_qPoch_inv (n : ℕ) : toS (qPoch n)⁻¹ = Pinv n := by
  have h1 : qPoch n * (qPoch n)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [qPoch, map_prod])
  have h2 := congrArg toS h1
  rw [map_mul, map_one, toS_qPoch] at h2
  calc toS (qPoch n)⁻¹ = Pinv n * ((X ^ 2 : ℚ⟦X⟧); X ^ 2)_n * toS (qPoch n)⁻¹ := by
        rw [mul_comm (Pinv n), poch_mul_Pinv, one_mul]
    _ = Pinv n := by rw [mul_assoc, h2, mul_one]

/-- `[n; i]_Q` in `ℚ[[s]]`. -/
lemma toS_qBinom {n i : ℕ} (h : i ≤ n) : toS (qBinom n i) = qChoose (X ^ 2 : ℚ⟦X⟧) n i := by
  rw [qBinom, map_mul, map_mul, toS_qPoch, toS_qPoch_inv, toS_qPoch_inv]
  have q1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := (X ^ 2 : ℚ⟦X⟧)) h
  have u1 := poch_mul_Pinv (K := ℚ) i
  have u2 := poch_mul_Pinv (K := ℚ) (n - i)
  linear_combination (-(Pinv i * Pinv (n - i))) * q1 + qChoose (X ^ 2 : ℚ⟦X⟧) n i *
    (((X ^ 2 : ℚ⟦X⟧); X ^ 2)_(n - i) * Pinv (n - i) * u1 + u2)

/-- `h_n` in `ℚ[[s]]`. -/
lemma toS_rogersSzego (n : ℕ) : toS (rogersSzego n) = blc_h (X ^ 2 : ℚ⟦X⟧) n := by
  simp only [rogersSzego, blc_h, blc_H, map_sum, one_pow, mul_one]
  exact sum_congr rfl fun i hi ↦ toS_qBinom (Nat.lt_succ_iff.mp (mem_range.mp hi))

/-- The terms of the double sums `D₁`, `D₃`. -/
lemma toS_dterm (a b m : ℕ) : toS (X ^ ((a + 1) * (b + 1)) * (qPoch m)⁻¹) =
    X ^ (2 * ((a + 1) * (b + 1))) * Pinv m := by
  rw [map_mul, toS_X_pow, toS_qPoch_inv]

/-- The terms of the single sums `S₁` (`c = 0`), `S₃` (`c = 1`). -/
lemma toS_sterm (c n : ℕ) : toS (qPoch n * X ^ (n + 1) * rogersSzego (n + c)) =
    X ^ (2 * (n + 1)) * ((X ^ 2 : ℚ⟦X⟧); X ^ 2)_n * blc_h (X ^ 2) (n + c) := by
  rw [map_mul, map_mul, toS_X_pow, toS_qPoch, toS_rogersSzego, mul_comm (qPochhammer _ _ _)]

/-- The exponent of `s` in the cone sums is even for `α = 1, 3`. -/
lemma even_coneE (α : ℤ) (hα : α = 1 ∨ α = 3) (ν n : ℤ) : Even (coneE α 1 ν n) := by
  obtain ⟨a, ha⟩ := Int.even_mul_succ_self ν
  obtain ⟨b, hb⟩ := Int.even_mul_succ_self n
  rcases hα with rfl | rfl
  · exact ⟨a + ν ^ 2 - b - 2 * n ^ 2, by rw [coneE]; linear_combination ha - hb⟩
  · exact ⟨a + ν ^ 2 - b - 2 * n ^ 2 - n, by rw [coneE]; linear_combination ha - hb⟩

/-- The sign `(−1)^{n+ν}` in the two forms. -/
lemma toS_sign (n ν : ℤ) :
    toS ((-1) ^ (n + ν).natAbs) = (((ν + n).negOnePow : ℤˣ) : ℚ⟦X⟧) := by
  rw [map_pow, map_neg, map_one]
  rcases Int.even_or_odd (n + ν) with he | ho
  · rw [Int.negOnePow_even _ (by rwa [add_comm]), (Int.natAbs_even.2 he).neg_one_pow]
    simp
  · rw [Int.negOnePow_odd _ (by rwa [add_comm]), (Int.natAbs_odd.2 ho).neg_one_pow]
    simp

/-- The exponent of `Q` in `coneTerm`, doubled, is the exponent of `s` in `coneT`. -/
lemma toS_exp (α : ℤ) (hα : α = 1 ∨ α = 3) (ν n : ℤ) :
    2 * ((5 * (6 * ν + 1) ^ 2 - 3 * (10 * n + α) ^ 2 + 3 * α ^ 2 - 5) / 120).toNat =
      (coneE α 1 ν n).toNat := by
  obtain ⟨e, he⟩ := even_coneE α hα ν n
  have hc := coneE_eq α 1 ν n
  rw [show 5 * (6 * ν + 1) ^ 2 - 3 * (10 * n + α) ^ 2 + 3 * α ^ 2 - 5 = 120 * e by
    linarith, Int.mul_ediv_cancel_left _ (by norm_num), he]
  omega

/-- The terms of the cone sums: `coneTerm α (n, ν)` maps to `coneT α 1 (ν, n)`. -/
lemma toS_coneTerm (α : ℤ) (hα : α = 1 ∨ α = 3) (p : ℤ × ℤ) :
    toS (coneTerm α p) = coneT α 1 p.swap := by
  obtain ⟨n, ν⟩ := p
  simp only [coneTerm, coneT, Prod.swap_prod_mk]
  split_ifs with h h1 h2 h2
  · exact absurd h2 h1.not_lt
  · rw [map_mul, map_mul, toS_X_pow, expand_C, one_div, toS_sign, toS_exp α hα]
  · rw [map_mul, map_mul, toS_X_pow, map_one, map_one, toS_sign, toS_exp α hα]
  · exact absurd (lt_of_le_of_ne h h1) h2
  · rw [map_zero]

/-- A net of power series in `Q` whose images in `s = Q^{1/2}` become stationary
coefficientwise converges coefficientwise, and its limit maps to the limit. -/
lemma exists_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℚ⟦X⟧} {S' : ℚ⟦X⟧}
    (h : ∀ d, ∀ᶠ i in l, coeff d (toS (u i)) = coeff d S') :
    ∃ S : ℚ⟦X⟧, toS S = S' ∧ Tendsto u l (𝓝 S) := by
  refine ⟨PowerSeries.mk fun d ↦ coeff (2 * d) S', ?_, ?_⟩
  · ext d
    rw [coeff_expand]
    split_ifs with hd
    · obtain ⟨k, rfl⟩ := hd
      rw [coeff_mk, Nat.mul_div_cancel_left _ two_pos]
    · obtain ⟨i, hi⟩ := (h d).exists
      rw [← hi, coeff_expand_of_not_dvd _ _ _ hd]
  · rw [WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h (2 * d)] with i hi
    rw [coeff_mk, ← hi, coeff_expand_mul]

/-- A family in `ℚ[[Q]]` whose image in `ℚ[[s]]` has a sum for the discrete topology on `ℚ`
(stated coefficientwise) has a sum in `ℚ[[Q]]`, and this maps to the sum of the image. -/
lemma exists_hasSum {ι : Type*} {f g : ι → ℚ⟦X⟧} (hfg : ∀ i, toS (f i) = g i) {S' : ℚ⟦X⟧}
    (h : ∀ d, ∀ᶠ s : Finset ι in atTop, coeff d (∑ i ∈ s, g i) = coeff d S') :
    ∃ S : ℚ⟦X⟧, toS S = S' ∧ HasSum f S := by
  obtain ⟨S, hS, ht⟩ := exists_tendsto (l := atTop) (u := fun s : Finset ι ↦ ∑ i ∈ s, f i)
    (S' := S') (by simpa only [map_sum, hfg] using h)
  exact ⟨S, hS, by rw [HasSum, SummationFilter.unconditional_filter]; exact ht⟩

/-- As `exists_hasSum`, for products. -/
lemma exists_hasProd {ι : Type*} {f g : ι → ℚ⟦X⟧} (hfg : ∀ i, toS (f i) = g i) {S' : ℚ⟦X⟧}
    (h : ∀ d, ∀ᶠ s : Finset ι in atTop, coeff d (∏ i ∈ s, g i) = coeff d S') :
    ∃ S : ℚ⟦X⟧, toS S = S' ∧ HasProd f S := by
  obtain ⟨S, hS, ht⟩ := exists_tendsto (l := atTop) (u := fun s : Finset ι ↦ ∏ i ∈ s, f i)
    (S' := S') (by simpa only [map_prod, hfg] using h)
  exact ⟨S, hS, by rw [HasProd, SummationFilter.unconditional_filter]; exact ht⟩

end Bridge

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
  obtain ⟨t1, tS1, t3, tS3⟩ := Bridge.two_mul_Nminus
  obtain ⟨P₁, hP₁, sP₁⟩ := Bridge.exists_hasSum (f := coneTerm 3)
    (fun p ↦ Bridge.toS_coneTerm 3 (Or.inr rfl) p) (Bridge.coeff_of_hasSum Bridge.hasSum_cone3)
  obtain ⟨P₃, hP₃, sP₃⟩ := Bridge.exists_hasSum (f := coneTerm 1)
    (fun p ↦ Bridge.toS_coneTerm 1 (Or.inl rfl) p) (Bridge.coeff_of_hasSum Bridge.hasSum_cone1)
  obtain ⟨E, hE, sE⟩ := Bridge.exists_hasProd (f := fun i : ℕ ↦ (1 : ℚ⟦X⟧) - X ^ (i + 1))
    Bridge.toS_one_sub (Bridge.coeff_of_hasProd Bridge.hasProd_PQ)
  obtain ⟨D₁, hD₁, sD₁⟩ := Bridge.exists_hasSum
    (f := fun p : ℕ × ℕ ↦ X ^ ((p.1 + 1) * (p.2 + 1)) * (qPoch (p.1 + p.2 + 1))⁻¹)
    (fun p ↦ Bridge.toS_dterm p.1 p.2 _) (Bridge.coeff_of_hasSum MockTheta.ZS.hasSum_double)
  obtain ⟨D₃, hD₃, sD₃⟩ := Bridge.exists_hasSum
    (f := fun p : ℕ × ℕ ↦ X ^ ((p.1 + 1) * (p.2 + 1)) * (qPoch (p.1 + p.2 + 2))⁻¹)
    (fun p ↦ Bridge.toS_dterm p.1 p.2 _) (Bridge.coeff_of_hasSum Bridge.hasSum_D3)
  obtain ⟨S₁, hS₁, sS₁⟩ := Bridge.exists_hasSum
    (f := fun n : ℕ ↦ qPoch n * X ^ (n + 1) * rogersSzego n)
    (Bridge.toS_sterm 0) (Bridge.coeff_of_hasSum (Bridge.hasSum_Sf 0))
  obtain ⟨S₃, hS₃, sS₃⟩ := Bridge.exists_hasSum
    (f := fun n : ℕ ↦ qPoch n * X ^ (n + 1) * rogersSzego (n + 1))
    (Bridge.toS_sterm 1) (Bridge.coeff_of_hasSum (Bridge.hasSum_Sf 1))
  refine ⟨P₁, P₃, E, D₁, D₃, S₁, S₃, sP₁, sP₃, sE, sD₁, sD₃, sS₁, sS₃, ?_, ?_, ?_, ?_⟩ <;>
    apply Bridge.toS_injective <;>
    simp only [map_mul, map_neg, map_sub, map_one, map_ofNat, hP₁, hP₃, hE, hD₁, hD₃, hS₁, hS₃]
  exacts [t1, tS1, t3, tS3]

end BlrConeSums
