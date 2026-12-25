module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import MockTheta.G3Cor102
import Mathlib.Tactic

/-!
# The rational function `G_m` of `g₃` at roots of unity, and the conjecture of Jang and Löbrich

Theorem 3.2, Lemma 2.1 (b) and Corollary 4.1 of hexagon:2612.05061v1 (Theorem C of its
introduction and the corrected Conjecture 2.8 of Jang and Löbrich) — solution.

Let `m ≥ 1` and let `q` be a primitive `m`-th root of unity. With
`(a; q)_n = ∏_{i<n} (1 − a qⁱ)` and `Δ_m(x) = (1 − x^m)(1 − x^{−m})`, the paper defines

* `G_m(x; q) = N_m(x; q)/(1 + x^{3m})`, `N_m(x; q) = Σ_{j=1}^m (−1)^j x^{3j−2} q^{−(3j+1)j/2} (q^j + x)`;
* `F_m^{tail}(x; q) = −x^{−1} + x^{−2}(1 − Δ_m(x))^{−1} Σ_{j=1}^m (q/x; q)_{j−1}(x; q)_j q^j`;
* `F_m^{fwd}(x; q) = (1 − Δ_m(x)^{−1})^{−1} Σ_{j=1}^m q^{j(j−1)}/((x; q)_j (q/x; q)_j)`;
* `F_m^{Sch}(x; q) = (1 − x^m − x^{−m})^{−1} Σ_{n=0}^{m−1} qⁿ (x; q)_n (q/x; q)_n`.

**Theorem 3.2.** The four are equal in `K(x)`; `(1 + x^m)` divides `N_m` in `K[x]`, so the poles of
`G_m` lie on `1 − x^m + x^{2m} = 0`. **Lemma 2.1 (b).** `G_m` is the unique `f ∈ K(x)` with
`f(xq) + x³f(x) + x² + x = 0`. **Corollary 4.1.** For a primitive `3k`-th root of unity `q`:
(a) `G_{3k} = (1 − x^{3k} + x^{6k})^{−1} M_k(x; q)` with
`M_k(x; q) = Σ_{j=1}^k (−1)^j x^{3j−2} q^{−(3j+1)j/2} (q^j(1 + x^{3k}q^k) + x(1 + x^{3k}q^{2k}))`;
(b) at the points `x^{3k} = 1` (see the convention below), this equals
`−x^{−1} + x^{−2} Σ_{j=1}^{3k} (q/x; q)_{j−1}(x; q)_j q^j` (the corrected conjecture), and more
generally `½N_m(x; q) = −x^{−1} + x^{−2} Σ_{j=1}^m (q/x; q)_{j−1}(x; q)_j q^j` at `x^m = 1`;
(c) with `q` in place of `q^j` (the conjecture as printed) the identity holds for `k = 1` and fails
for `k = 2` at `q = x = ζ₆`.

**The domain of (b).** The paper describes the points of (b) as the zeros of
`(x, q/x; q)_∞`. Here "`(x, q/x; q)_∞ = 0`" means that a finite factor vanishes, i.e. that
`(x; q)_n (q/x; q)_n = 0` for some `n`, and for `x ≠ 0` this is equivalent to `x^m = 1`
(part of `corollary_4_1`). It is not the vanishing of the limit of the partial products: for
a complex primitive `m`-th root of unity `q`, each full block of `m` factors of the paired
product is `(1 − x^m)(1 − x^{−m})`, which is `−½` for `x^m = 2`, so there the partial
products tend to `0` although no factor vanishes. The corrected identity is stated, and
proved, at the points `x^m = 1` (`x^{3k} = 1`) only.

The paper works in `ℚ(q)(x)` and with `x ∈ ℂ^×`; here `q, x` lie in an arbitrary field `K`
(with `2 ≠ 0` where `½` occurs), and the identities in `K(x)` are stated for
`x = RatFunc.X`, `q` embedded as a constant. A sum over `j = 1, …, m` is written over
`i = j − 1 ∈ range m`; the exponent `(3j + 1)j/2` is a natural number (`(3j + 1)j` is even).

The definitions and the statements of `theorem_3_2` and `corollary_4_1` are copied verbatim from
`Challenge.lean`. The proofs come from the formalisation `MockTheta` (mock-theta-census, folder
`lean/`): `MockTheta.G3.theorem250_ratFunc`, `MockTheta.G3.theorem250_dvd` and
`MockTheta.G3.lemmaP317_b_ratFunc` (file `MockTheta/G3RatFunc.lean`) and
`MockTheta.G3.corollary102_a`, `_b`, `_c` (file `MockTheta/G3Cor102.lean`). The definitions here
agree with those of `MockTheta` by unfolding (`G = g3_G`, …, with `qPoch` = `qPochhammer` of
RogersRamanujan), and `shift q` is the substitution `MockTheta.G3.g3_subst` (`shift_eq`).
-/

@[expose] public section

open Finset Polynomial

namespace G3JangLoebrich

variable {K : Type*} [Field K]

/-- The `q`-Pochhammer symbol `(a; q)_n = ∏_{i<n} (1 − a qⁱ)`. -/
def qPoch {R : Type*} [CommRing R] (a q : R) (n : ℕ) : R := ∏ i ∈ range n, (1 - a * q ^ i)

/-- `N_m(x; q) = Σ_{j=1}^m (−1)^j x^{3j−2} q^{−(3j+1)j/2} (q^j + x)`. -/
def N (m : ℕ) (q x : K) : K :=
  ∑ i ∈ range m, (-1) ^ (i + 1) * x ^ (3 * (i + 1) - 2) *
    q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2) * (q ^ (i + 1) + x)

/-- `G_m(x; q) = (1 + x^{3m})⁻¹ N_m(x; q)`. -/
def G (m : ℕ) (q x : K) : K := (1 + x ^ (3 * m))⁻¹ * N m q x

/-- `Δ_m(x) = (1 − x^m)(1 − x^{−m})`. -/
def Δ (m : ℕ) (x : K) : K := (1 - x ^ m) * (1 - x⁻¹ ^ m)

/-- `S_m(x, q) = Σ_{j=1}^m (q/x; q)_{j−1} (x; q)_j q^j`. -/
def S (m : ℕ) (q x : K) : K :=
  ∑ i ∈ range m, qPoch (q / x) q i * qPoch x q (i + 1) * q ^ (i + 1)

/-- `T_m(x, q) = Σ_{n=0}^{m−1} qⁿ (x; q)_n (q/x; q)_n`. -/
def T (m : ℕ) (q x : K) : K := ∑ n ∈ range m, q ^ n * qPoch x q n * qPoch (q / x) q n

/-- `F_m^{tail}(x; q) = −x^{−1} + x^{−2} (1 − Δ_m(x))^{−1} S_m(x, q)`. -/
def Ftail (m : ℕ) (q x : K) : K := -x⁻¹ + x⁻¹ ^ 2 * (1 - Δ m x)⁻¹ * S m q x

/-- `F_m^{fwd}(x; q) = (1 − Δ_m(x)^{−1})^{−1} Σ_{j=1}^m q^{j(j−1)} / ((x; q)_j (q/x; q)_j)`. -/
def Ffwd (m : ℕ) (q x : K) : K :=
  (1 - (Δ m x)⁻¹)⁻¹ * ∑ i ∈ range m, q ^ ((i + 1) * i) / (qPoch x q (i + 1) * qPoch (q / x) q (i + 1))

/-- `F_m^{Sch}(x; q) = (1 − x^m − x^{−m})^{−1} T_m(x, q)`. -/
def FSch (m : ℕ) (q x : K) : K := (1 - x ^ m - x⁻¹ ^ m)⁻¹ * T m q x

/-- `N_m(X; q)` as a polynomial in `K[X]`. -/
noncomputable def Npoly (m : ℕ) (q : K) : K[X] :=
  ∑ i ∈ range m, C ((-1) ^ (i + 1) * q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2)) *
    X ^ (3 * (i + 1) - 2) * (C (q ^ (i + 1)) + X)

/-- The substitution `f(X) ↦ f(qX)` on `K(X)`, through the reduced fraction `f = num/denom`. -/
noncomputable def shift (q : K) (f : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (f.num.comp (C q * X)) /
    algebraMap K[X] (RatFunc K) (f.denom.comp (C q * X))

/-- `M_k(x; q) = Σ_{j=1}^k (−1)^j x^{3j−2} q^{−(3j+1)j/2}
(q^j (1 + x^{3k} q^k) + x (1 + x^{3k} q^{2k}))`. -/
def M (k : ℕ) (q x : K) : K :=
  ∑ i ∈ range k, (-1) ^ (i + 1) * x ^ (3 * (i + 1) - 2) *
    q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2) *
    (q ^ (i + 1) * (1 + x ^ (3 * k) * q ^ k) + x * (1 + x ^ (3 * k) * q ^ (2 * k)))

/-- The left-hand side of Conjecture 2.8 of Jang and Löbrich as printed: `q` in place of `q^j`. -/
def JLprinted (k : ℕ) (q x : K) : K :=
  (1 - x ^ (3 * k) + x ^ (6 * k))⁻¹ * ∑ i ∈ range k, (-1) ^ (i + 1) * x ^ (3 * (i + 1) - 2) *
    q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2) *
    (q * (1 + x ^ (3 * k) * q ^ k) + x * (1 + x ^ (3 * k) * q ^ (2 * k)))

/-! ## Bridge to `MockTheta` -/

open MockTheta.G3 in
/-- `shift q` is the substitution `σ_q = g3_subst` of `MockTheta`. -/
lemma shift_eq {q : K} (hq : q ≠ 0) (f : RatFunc K) : shift q f = g3_subst hq f := by
  conv_rhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, g3_subst_algebraMap, g3_subst_algebraMap]
  rfl

/-- **Theorem 3.2** with **Lemma 2.1 (b)** (hexagon:2612.05061v1; Theorem C of its introduction).
For `m ≥ 1` and a primitive `m`-th root of unity `q ∈ K`, in `K(X)`:
`G_m = F_m^{tail} = F_m^{Sch} = F_m^{fwd}`; `(1 + X^m) ∣ N_m(X; q)` in `K[X]`, and
`G_m = P/(1 − X^m + X^{2m})` for a polynomial `P`; and `f ∈ K(X)` solves
`f(Xq) + X³f(X) + X² + X = 0` if and only if `f = G_m`. -/
theorem theorem_3_2 {m : ℕ} {q : K} (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    G m (algebraMap K (RatFunc K) q) RatFunc.X = Ftail m (algebraMap K (RatFunc K) q) RatFunc.X ∧
    Ftail m (algebraMap K (RatFunc K) q) RatFunc.X = FSch m (algebraMap K (RatFunc K) q) RatFunc.X ∧
    FSch m (algebraMap K (RatFunc K) q) RatFunc.X = Ffwd m (algebraMap K (RatFunc K) q) RatFunc.X ∧
    (1 + X ^ m) ∣ Npoly m q ∧
    (∃ P : K[X], G m (algebraMap K (RatFunc K) q) RatFunc.X =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) (1 - X ^ m + X ^ (2 * m))) ∧
    ∀ f : RatFunc K, shift q f + RatFunc.X ^ 3 * f + RatFunc.X ^ 2 + RatFunc.X = 0 ↔
      f = G m (algebraMap K (RatFunc K) q) RatFunc.X := by
  obtain ⟨h1, h2, h3⟩ := MockTheta.G3.theorem250_ratFunc hm hq
  obtain ⟨hd, hG⟩ := MockTheta.G3.theorem250_dvd hm hq
  refine ⟨h1, h2, h3, hd, ⟨_, hG⟩, fun f ↦ ?_⟩
  rw [shift_eq (hq.ne_zero hm.ne')]
  exact MockTheta.G3.lemmaP317_b_ratFunc hm hq f

/-- **Corollary 4.1** (hexagon:2612.05061v1): the corrected Conjecture 2.8 of Jang and Löbrich.
(a) For a primitive `3k`-th root of unity `q`, `G_{3k} = (1 − X^{3k} + X^{6k})⁻¹ M_k` in `K(X)`.
(b) If `2 ≠ 0` in `K`: for `x ≠ 0` some `(x; q)_n (q/x; q)_n` vanishes iff `x^m = 1`; at `x^m = 1`,
`½N_m(x; q) = −x⁻¹ + x⁻² S_m(x, q)`; and for `m = 3k`, `x^{3k} = 1`, the factor
`1 − x^{3k} + x^{6k}` is `1` and `(1 − x^{3k} + x^{6k})⁻¹ M_k(x; q) = −x⁻¹ + x⁻² S_{3k}(x, q)`.
(c) The printed version agrees with `(1 − x³ + x⁶)⁻¹ M_1` for `k = 1`, and for `k = 2` at
`q = x = ζ₆` the right-hand side is `−1` and the printed left-hand side is `−1 − ζ₆ ≠ −1`. -/
theorem corollary_4_1 :
    (∀ {k : ℕ} {q : K}, 0 < k → IsPrimitiveRoot q (3 * k) →
      G (3 * k) (algebraMap K (RatFunc K) q) RatFunc.X =
        (1 - RatFunc.X ^ (3 * k) + RatFunc.X ^ (6 * k))⁻¹ *
          M k (algebraMap K (RatFunc K) q) RatFunc.X) ∧
    ((2 : K) ≠ 0 →
      (∀ {m : ℕ} {q : K}, 0 < m → IsPrimitiveRoot q m → ∀ {x : K}, x ≠ 0 →
        ((∃ n, qPoch x q n * qPoch (q / x) q n = 0) ↔ x ^ m = 1)) ∧
      (∀ {m : ℕ} {q : K}, 0 < m → IsPrimitiveRoot q m → ∀ {x : K}, x ^ m = 1 →
        2⁻¹ * N m q x = -x⁻¹ + x⁻¹ ^ 2 * S m q x) ∧
      (∀ {k : ℕ} {q : K}, 0 < k → IsPrimitiveRoot q (3 * k) → ∀ {x : K}, x ^ (3 * k) = 1 →
        1 - x ^ (3 * k) + x ^ (6 * k) = 1 ∧
        (1 - x ^ (3 * k) + x ^ (6 * k))⁻¹ * M k q x = -x⁻¹ + x⁻¹ ^ 2 * S (3 * k) q x)) ∧
    (∀ q x : K, JLprinted 1 q x = (1 - x ^ (3 * 1) + x ^ (6 * 1))⁻¹ * M 1 q x) ∧
    ∀ {ζ : K}, IsPrimitiveRoot ζ 6 →
      -ζ⁻¹ + ζ⁻¹ ^ 2 * S 6 ζ ζ = -1 ∧ JLprinted 2 ζ ζ = -1 - ζ ∧ -1 - ζ ≠ -1 :=
  ⟨fun hk hq ↦ (MockTheta.G3.corollary102_a hk hq).2, fun h2 ↦ MockTheta.G3.corollary102_b h2,
    (MockTheta.G3.corollary102_c (K := K)).1, (MockTheta.G3.corollary102_c (K := K)).2⟩

end G3JangLoebrich
