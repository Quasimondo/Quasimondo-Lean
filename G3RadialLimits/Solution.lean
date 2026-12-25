module

public import Mathlib
public import MockTheta.N77BJL25
public import MockTheta.N77BJL7
public import MockTheta.G3BoundaryThm

/-!
# Radial limits of `g₃` at all roots of unity

Theorem 5.2, Corollary 5.3, Theorem 7.2 and Corollary 7.3 of hexagon:2612.05061v1 (Theorems A
and B of its introduction): the radial limits of the universal mock theta function `g₃`,
corrected by an explicit quotient of theta functions, at every root of unity.

Fix integers `a, A` and positive integers `b, B` with `(a, b) = 1`, and `B ∤ A` if `b = 1`, and
let `x = ζ_b^a q^A`, `Q = q^B`, with `ζ_b^a = e(a/b)`, `e(θ) = e^{2πiθ}`. For a cusp `h/k`
(`k > 0`, `(h, k) = 1`) the radial limit is taken along `q = ζ_k^h e^{−t}`, `t → 0⁺`. Put
`k′ = k/(k, B)`, `B′ = B/(k, B)`, `X₀ = ζ_b^a ζ_k^{hA}`, `Q₀ = ζ_{k′}^{hB′}` and
`α = {k′(a/b + Ah/k)} ∈ [0, 1)`, so that `X₀^{k′} = e(α)`. With `ε = (−1)^{hB′−1}` and
`Q_h = ε q^{B/2}` the correction is the quotient (4.1)
`M^ε(q) = (Q; Q)_∞² j(Q_h, Q)² / (x j(xQ_h, Q)² j(x, Q))`, `j(x, Q) = (x; Q)_∞ (Q/x; Q)_∞ (Q; Q)_∞`.
The limits are values of the rational functions `G_m`, `F_m^{tail}`, `F_m^{Sch}`, `F_m^{fwd}`
of the entry `G3JangLoebrich` (Theorem 3.2 there) at `x = X₀`, `q = Q₀`, `m = k′`.

* **Theorem 5.2** (`theorem_5_2`, `theorem_5_2_three_dvd`). If `‖α‖ < 1/6`, then
  `g₃(x, Q) − M^ε(q) → G_{k′}(X₀; Q₀)`, and `G_{k′}(X₀; Q₀) = F^{tail}_{k′}(X₀; Q₀) =
  F^{Sch}_{k′}(X₀; Q₀)`, `= F^{fwd}_{k′}(X₀; Q₀)` if `α ≠ 0`. If `k′ = 3ℓ`, the limit is
  `(1 − X₀^{3ℓ} + X₀^{6ℓ})⁻¹ M_ℓ(X₀; Q₀)`, the corrected naive formula of Jang and Löbrich.
* **Corollary 5.3** (`corollary_5_3`, `corollary_5_3_G`). If `α ∉ {1/6, 5/6}`, then for some
  `M` in the fixed set `{0, M⁺, M⁻}` the radial limit of `g₃(x, Q) − M(q)` is
  `F^{Sch}_{k′}(X₀; Q₀)`, which is `G_{k′}(X₀; Q₀)` when moreover `α ≠ 1/2`.
* **Theorem 7.2** (`theorem_7_2`). If `‖α‖ = 1/6`, then `G_{k′}(X₀e^u; Q₀) = R/u + C₀ + o(1)`
  as `u → 0` for some `R, C₀`, and for every such `R, C₀`:
  `g₃(x, Q) − M^ε(q)/2 → C₀ + 3(1/2 − A/B)R`, the constant term of
  `e^{3(1/2 − A/B)u} G_{k′}(X₀e^u; Q₀)`.
* **Corollary 7.3** (`corollary_7_3`). At every cusp there is `M ∈ {0, M⁺, M⁻, M⁺/2, M⁻/2}`
  (`M = 0` for `1/6 < α < 5/6`, `M^ε` for `‖α‖ < 1/6`, `M^ε/2` for `‖α‖ = 1/6`) such that
  `g₃(x, Q) − M(q)` has the radial limit given above.

**Conventions.** `‖α‖ < 1/6` is written `α < 1/6 ∨ 5/6 < α` and `‖α‖ = 1/6` is
`α = 1/6 ∨ α = 5/6`. `q^{B/2}` is `e^{πihB′/k′} e^{−Bt/2}` on the ray. `g₃(x, Q)` is
`Σ_{n≥1} Q^{n(n−1)}/((x; Q)_n (Q/x; Q)_n)`, a `tsum` over `n = i + 1`, and `(x; Q)_∞` is the
limit of the partial products. `G_m` is the quotient `N_m/(1 + x^{3m})` (as in
`G3JangLoebrich`); it is not defined where `1 + X₀^{3k′} = 0`, i.e. at `α = 1/2`, which is why
the limit is stated as `F^{Sch}_{k′}` there (`F^{Sch}_{k′} = G_{k′}` in `K(x)` by Theorem 3.2).
In Theorem 7.2 the Laurent remainder `O(u)` of the paper is weakened to `o(1)` in the
hypothesis on `R, C₀`, which makes the statement stronger, and the existence of `R, C₀` is part
of the statement. The entry states the limits; `M^±` are the explicit functions (4.1) (their
modularity, Lemma 3.1 of Jang and Löbrich, is not part of this entry). The remark on Rhoades'
question is not formalised.

The definitions and the statements are copied verbatim from `Challenge.lean`. The proofs come
from the formalisation `MockTheta` (mock-theta-census, folder `lean/`):
`MockTheta.G3.theorem251_main`, `theorem251_3k`, `g3_corollary103`, `g3_corollary103_G`
(file `MockTheta/G3Radial.lean`), `theorem260` and `corollary104`
(`MockTheta/G3BoundaryThm.lean`), each applied to the identities of Jang and Löbrich that
`MockTheta` proves: `MockTheta.N77.n77_g3_JL7` (identity (7) in the proof of their Lemma 3.6,
`MockTheta/N77BJL7.lean`) and `MockTheta.N77.n77_g3_JL25` (their Theorem 2.5,
`MockTheta/N77BJL25.lean`). The definitions here agree with those of `MockTheta` by unfolding
(`qPoch` and `qPochInf` are `qPochhammer` and `qPochhammerInf` of RogersRamanujan).
-/

@[expose] public section

open Finset Complex Filter Topology SummationFilter
open scoped Real

noncomputable section

namespace G3RadialLimits

/-- The `q`-Pochhammer symbol `(a; q)_n = ∏_{i<n} (1 − a qⁱ)`. -/
def qPoch {R : Type*} [CommRing R] (a q : R) (n : ℕ) : R := ∏ i ∈ range n, (1 - a * q ^ i)

/-- `(a; q)_∞ = ∏_{i≥0} (1 − a qⁱ)`, the limit of the partial products (conditional
product over `ℕ`). -/
noncomputable def qPochInf {R : Type*} [TopologicalSpace R] [CommRing R]
    (a q : R) : R :=
  ∏'[conditional ℕ] i, (1 - a * q ^ i)

section Field

variable {K : Type*} [Field K]

/-- `N_m(x; q) = Σ_{j=1}^m (−1)^j x^{3j−2} q^{−(3j+1)j/2} (q^j + x)`, summed over `j = i + 1`. -/
def g3_N (m : ℕ) (q x : K) : K :=
  ∑ i ∈ range m, (-1) ^ (i + 1) * x ^ (3 * (i + 1) - 2) *
    q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2) * (q ^ (i + 1) + x)

/-- `G_m(x; q) = (1 + x^{3m})⁻¹ N_m(x; q)`. -/
def g3_G (m : ℕ) (q x : K) : K := (1 + x ^ (3 * m))⁻¹ * g3_N m q x

/-- `Δ_m(x) = (1 − x^m)(1 − x^{−m})`. -/
def g3_Δ (m : ℕ) (x : K) : K := (1 - x ^ m) * (1 - x⁻¹ ^ m)

/-- `S_m(x, q) = Σ_{j=1}^m (q/x; q)_{j−1} (x; q)_j q^j`, summed over `j = i + 1`. -/
def g3_S (m : ℕ) (q x : K) : K :=
  ∑ i ∈ range m, qPoch (q / x) q i * qPoch x q (i + 1) * q ^ (i + 1)

/-- `T_m(x, q) = Σ_{n=0}^{m−1} qⁿ (x; q)_n (q/x; q)_n`. -/
def g3_T (m : ℕ) (q x : K) : K := ∑ n ∈ range m, q ^ n * qPoch x q n * qPoch (q / x) q n

/-- `F_m^{tail}(x; q) = −x^{−1} + x^{−2} (1 − Δ_m(x))^{−1} S_m(x, q)`. -/
def g3_Ftail (m : ℕ) (q x : K) : K := -x⁻¹ + x⁻¹ ^ 2 * (1 - g3_Δ m x)⁻¹ * g3_S m q x

/-- `F_m^{fwd}(x; q) = (1 − Δ_m(x)^{−1})^{−1} Σ_{j=1}^m q^{j(j−1)} / ((x; q)_j (q/x; q)_j)`,
summed over `j = i + 1`. -/
def g3_Ffwd (m : ℕ) (q x : K) : K :=
  (1 - (g3_Δ m x)⁻¹)⁻¹ *
    ∑ i ∈ range m, q ^ ((i + 1) * i) / (qPoch x q (i + 1) * qPoch (q / x) q (i + 1))

/-- `F_m^{Sch}(x; q) = (1 − x^m − x^{−m})^{−1} T_m(x, q)`. -/
def g3_FSch (m : ℕ) (q x : K) : K := (1 - x ^ m - x⁻¹ ^ m)⁻¹ * g3_T m q x

/-- `M_k(x; q) = Σ_{j=1}^k (−1)^j x^{3j−2} q^{−(3j+1)j/2}
(q^j (1 + x^{3k} q^k) + x (1 + x^{3k} q^{2k}))`, summed over `j = i + 1`. -/
def g3_M (k : ℕ) (q x : K) : K :=
  ∑ i ∈ range k, (-1) ^ (i + 1) * x ^ (3 * (i + 1) - 2) *
    q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2) *
    (q ^ (i + 1) * (1 + x ^ (3 * k) * q ^ k) + x * (1 + x ^ (3 * k) * q ^ (2 * k)))

end Field

/-- `e(θ) = e^{2πiθ}`. -/
def g3_e (θ : ℝ) : ℂ := cexp ((2 * π * θ : ℝ) * I)

/-- `j(x, Q) = (x; Q)_∞ (Q/x; Q)_∞ (Q; Q)_∞`. -/
def g3_j (x Q : ℂ) : ℂ := qPochInf x Q * qPochInf (Q / x) Q * qPochInf Q Q

/-- `g₃(x, Q) = Σ_{n≥1} Q^{n(n−1)} / ((x; Q)_n (Q/x; Q)_n)`, over `n = i + 1`. -/
def g3_g3 (x Q : ℂ) : ℂ :=
  ∑' i : ℕ, Q ^ ((i + 1) * i) / (qPoch x Q (i + 1) * qPoch (Q / x) Q (i + 1))

/-- The modular form (4.1) in the variables `x = ζ_b^a q^A`, `Q = q^B`, `Q_h = ε q^{B/2}`:
`M = (Q; Q)_∞² j(Q_h, Q)² / (x j(xQ_h, Q)² j(x, Q))`. -/
def g3_Mf (x Q Qh : ℂ) : ℂ :=
  qPochInf Q Q ^ 2 * g3_j Qh Q ^ 2 / (x * g3_j (x * Qh) Q ^ 2 * g3_j x Q)

/-- `k′ = k/(k, B)`. -/
def g3_kp (k B : ℕ) : ℕ := k / Nat.gcd k B

/-- `B′ = B/(k, B)`. -/
def g3_Bp (k B : ℕ) : ℕ := B / Nat.gcd k B

/-- `ε = (−1)^{hB′−1}`. -/
def g3_eps (h : ℤ) (k B : ℕ) : ℂ := (-1 : ℂ) ^ (h * g3_Bp k B - 1)

/-- `α = {k′(a/b + Ah/k)}`. -/
def g3_alpha (a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (h : ℤ) (k : ℕ) : ℝ :=
  Int.fract (g3_kp k B * ((a : ℝ) / b + A * h / k))

/-- `X₀ = ζ_b^a ζ_k^{hA}`. -/
def g3_X0 (a : ℤ) (b : ℕ) (A : ℤ) (h : ℤ) (k : ℕ) : ℂ := g3_e ((a : ℝ) / b + A * h / k)

/-- `Q₀ = ζ_{k′}^{hB′}`. -/
def g3_Q0 (B : ℕ) (h : ℤ) (k : ℕ) : ℂ := g3_e (h * g3_Bp k B / g3_kp k B)

/-- `q = ζ_k^h e^{−t}`. -/
def g3_q (h : ℤ) (k : ℕ) (t : ℝ) : ℂ := g3_e (h / k) * (Real.exp (-t) : ℂ)

/-- `Q_h = ε q^{B/2}` with `q^{B/2} = e^{πihB′/k′} e^{−Bt/2}`. -/
def g3_Qh (B : ℕ) (h : ℤ) (k : ℕ) (t : ℝ) : ℂ :=
  g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B)) * (Real.exp (-(B / 2 * t)) : ℂ)

/-- `q^{B/2} = e^{πihB′/k′} e^{−Bt/2}`. -/
def g3_qhalf (B : ℕ) (h : ℤ) (k : ℕ) (t : ℝ) : ℂ :=
  g3_e (h * g3_Bp k B / (2 * g3_kp k B)) * (Real.exp (-(B / 2 * t)) : ℂ)

/-- The forms `M^ε` of (4.1) along the ray `q = ζ_k^h e^{−t}`, for `ε = ±1`. -/
def g3_Mpm (ε : ℂ) (a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (h : ℤ) (k : ℕ) (t : ℝ) : ℂ :=
  g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (ε * g3_qhalf B h k t)

/-- **Theorem 5.2** (hexagon:2612.05061v1): for `‖α‖ < 1/6`,
`g₃(ζ_b^a q^A, q^B) − M^ε(q) → G_{k′}(X₀; Q₀)` as `q = ζ_k^h e^{−t}`, `t → 0⁺`, and
`G_{k′}(X₀; Q₀) = F^{tail}_{k′}(X₀; Q₀) = F^{Sch}_{k′}(X₀; Q₀)`, `= F^{fwd}_{k′}(X₀; Q₀)` if
`α ≠ 0`. -/
theorem theorem_5_2 {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k) :
    Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) -
      g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t))
      (𝓝[>] 0) (𝓝 (g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) ∧
    g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) =
      g3_Ftail (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) ∧
    g3_Ftail (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) =
      g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) ∧
    (g3_alpha a b A B h k ≠ 0 → g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) =
      g3_Ffwd (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k)) :=
  MockTheta.G3.theorem251_main MockTheta.N77.n77_g3_JL7 hb hab A hB hBA hk hhk hα

/-- **Theorem 5.2**, the case `3 ∣ k′`: for `k′ = 3ℓ` the limit is
`(1 − X₀^{3ℓ} + X₀^{6ℓ})⁻¹ M_ℓ(X₀; Q₀)`. -/
theorem theorem_5_2_three_dvd {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k)
    {ℓ : ℕ} (hℓ : g3_kp k B = 3 * ℓ) :
    Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) -
      g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t))
      (𝓝[>] 0) (𝓝 ((1 - g3_X0 a b A h k ^ (3 * ℓ) + g3_X0 a b A h k ^ (6 * ℓ))⁻¹ *
        g3_M ℓ (g3_Q0 B h k) (g3_X0 a b A h k))) :=
  MockTheta.G3.theorem251_3k MockTheta.N77.n77_g3_JL7 hb hab A hB hBA hk hhk hα hℓ

/-- **Corollary 5.3** (hexagon:2612.05061v1): for `α ∉ {1/6, 5/6}` there is
`M ∈ {0, M⁺, M⁻}` with `g₃(ζ_b^a q^A, q^B) − M(q) → F^{Sch}_{k′}(X₀; Q₀)`. -/
theorem corollary_5_3 {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hab : IsCoprime a b) (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ}
    {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k)
    (hα : g3_alpha a b A B h k ≠ 1 / 6 ∧ g3_alpha a b A B h k ≠ 5 / 6) :
    ∃ M ∈ ({0, g3_Mpm 1 a b A B h k, g3_Mpm (-1) a b A B h k} : Set (ℝ → ℂ)),
      Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
        (𝓝[>] 0) (𝓝 (g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) :=
  MockTheta.G3.g3_corollary103 MockTheta.N77.n77_g3_JL7 MockTheta.N77.n77_g3_JL25
    hb hab A hB hBA hk hhk hα

/-- **Corollary 5.3**, with `G`: for `α ∉ {1/6, 1/2, 5/6}` the limit is `G_{k′}(X₀; Q₀)`. -/
theorem corollary_5_3_G {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hab : IsCoprime a b) (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ}
    {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k)
    (hα : g3_alpha a b A B h k ≠ 1 / 6 ∧ g3_alpha a b A B h k ≠ 5 / 6 ∧
      g3_alpha a b A B h k ≠ 1 / 2) :
    ∃ M ∈ ({0, g3_Mpm 1 a b A B h k, g3_Mpm (-1) a b A B h k} : Set (ℝ → ℂ)),
      Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
        (𝓝[>] 0) (𝓝 (g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) :=
  MockTheta.G3.g3_corollary103_G MockTheta.N77.n77_g3_JL7 MockTheta.N77.n77_g3_JL25
    hb hab A hB hBA hk hhk hα

/-- **Theorem 7.2** (hexagon:2612.05061v1): for `‖α‖ = 1/6` the expansion
`G_{k′}(X₀e^u; Q₀) = R/u + C₀ + o(1)` exists, and for every such `R, C₀`,
`g₃(ζ_b^a q^A, q^B) − M^ε(q)/2 → C₀ + 3(1/2 − A/B)R`, the constant term of
`e^{3(1/2 − A/B)u} G_{k′}(X₀e^u; Q₀)`. -/
theorem theorem_7_2 {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k = 1 / 6 ∨ g3_alpha a b A B h k = 5 / 6) :
    (∃ R C₀ : ℂ, Tendsto (fun u ↦ g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k * cexp u) -
      R / u) (𝓝[≠] 0) (𝓝 C₀)) ∧
    ∀ R C₀ : ℂ, Tendsto (fun u ↦ g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k * cexp u) -
        R / u) (𝓝[≠] 0) (𝓝 C₀) →
      Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) -
        1 / 2 * g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t))
        (𝓝[>] 0) (𝓝 (C₀ + 3 * (1 / 2 - A / B) * R)) ∧
      Tendsto (fun u ↦ cexp (3 * (1 / 2 - A / B) * u) *
          g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k * cexp u) - R / u) (𝓝[≠] 0)
        (𝓝 (C₀ + 3 * (1 / 2 - A / B) * R)) :=
  MockTheta.G3.theorem260 MockTheta.N77.n77_g3_JL7 hb hab A hB hBA hk hhk hα

/-- **Corollary 7.3** (hexagon:2612.05061v1): at every cusp `h/k` there is
`M ∈ {0, M⁺, M⁻, M⁺/2, M⁻/2}`, determined by `α`, such that `g₃(ζ_b^a q^A, q^B) − M(q)` has the
radial limit `F^{Sch}_{k′}(X₀; Q₀)` (`G_{k′}(X₀; Q₀)` if also `α ≠ 1/2`) for `‖α‖ ≠ 1/6`, and
`C₀ + 3(1/2 − A/B)R` for `‖α‖ = 1/6`. -/
theorem corollary_7_3 {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hab : IsCoprime a b) (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ}
    {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k) :
    ∃ M ∈ ({0, g3_Mpm 1 a b A B h k, g3_Mpm (-1) a b A B h k,
        fun t ↦ 1 / 2 * g3_Mpm 1 a b A B h k t, fun t ↦ 1 / 2 * g3_Mpm (-1) a b A B h k t} :
        Set (ℝ → ℂ)),
      (1 / 6 < g3_alpha a b A B h k ∧ g3_alpha a b A B h k < 5 / 6 → M = 0) ∧
      (g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k →
        M = g3_Mpm (g3_eps h k B) a b A B h k) ∧
      (g3_alpha a b A B h k = 1 / 6 ∨ g3_alpha a b A B h k = 5 / 6 →
        M = fun t ↦ 1 / 2 * g3_Mpm (g3_eps h k B) a b A B h k t) ∧
      (g3_alpha a b A B h k ≠ 1 / 6 ∧ g3_alpha a b A B h k ≠ 5 / 6 →
        Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
          (𝓝[>] 0) (𝓝 (g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k)))) ∧
      (g3_alpha a b A B h k ≠ 1 / 6 ∧ g3_alpha a b A B h k ≠ 5 / 6 ∧
          g3_alpha a b A B h k ≠ 1 / 2 →
        Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
          (𝓝[>] 0) (𝓝 (g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k)))) ∧
      (g3_alpha a b A B h k = 1 / 6 ∨ g3_alpha a b A B h k = 5 / 6 → ∀ R C₀ : ℂ,
        Tendsto (fun u ↦ g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k * cexp u) - R / u)
          (𝓝[≠] 0) (𝓝 C₀) →
        Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
          (𝓝[>] 0) (𝓝 (C₀ + 3 * (1 / 2 - A / B) * R))) :=
  MockTheta.G3.corollary104 MockTheta.N77.n77_g3_JL7 MockTheta.N77.n77_g3_JL25
    hb hab A hB hBA hk hhk

end G3RadialLimits
