module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LocalConstants.Local.Character

/-!
# Tate's local constant of a character, and stationary phase

Let `K` be a non-archimedean local field, `ψ` an additive character of `K` of level `ℓ`, and `θ` a
character of `K^×` with conductor exponent `a = a(θ)`. The local constant `ε(θ, 1/2, ψ)` is
*defined* here by Tate's Gauss-sum formula
`ε(θ, 1/2, ψ) = q_K^{-a/2} ∑_{u ∈ U_K/U_K^a} θ⁻¹(c u) ψ(c u)`, with `v_K(c) = ℓ - a`.
For `a = 0` the sum has one term, and the formula gives the usual value `θ(c)⁻¹`, `v_K(c) = ℓ`, for
unramified `θ` (`tateEpsilon_of_conductorExponent_eq_zero`). No comparison with Tate's local
functional equation is made.

## Main definitions

* `LocalConstants.unitQuotientSum K m n f`: the sum `∑_{u ∈ U_K^m/U_K^n} f(u)`.
* `LocalConstants.tateGaussSum θ ψ c`: the right-hand side of Tate's formula, for a given `c`.
* `LocalConstants.tateEpsilon θ ψ`: the local constant `ε(θ, 1/2, ψ)`.

## References

* J. Tate, *Number theoretic background*, §3.
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions `L`*, §§3–5.
* P. Deligne, G. Henniart, *Sur la variation, par torsion, des constantes locales d'équations
  fonctionnelles de fonctions `L`*, Théorème 4.6.
* The depth-bounded local converse paper, §2.3 and Proposition 2.5.
-/

@[expose] public section

open ValuativeRel

namespace LocalConstants

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ### Sums over quotients of the unit filtration -/

variable (K) in
/-- The sum `∑_{u ∈ U_K^m/U_K^n} f(u)`, for `m ≤ n` and a function `f` that is constant on the
cosets of `U_K^n` in `U_K^m`. Each coset is represented by an arbitrary element (`Quotient.out`);
the choice does not matter (`unitQuotientSum_eq_sum`). The quotient is finite
(`relIndex_unitFiltration`, `relIndex_unitFiltration_zero`), so the `finsum` is a genuine sum. -/
noncomputable def unitQuotientSum (m n : ℕ) (f : Kˣ → ℂ) : ℂ :=
  ∑ᶠ x : 𝒰[K] m ⧸ (𝒰[K] n).subgroupOf (𝒰[K] m), f (x.out : 𝒰[K] m)

/-- `∑_{u ∈ U_K^m/U_K^n} f(u)` is the sum of `f` over any system `s` of representatives. -/
theorem unitQuotientSum_eq_sum {m n : ℕ} (hmn : m ≤ n) {f : Kˣ → ℂ}
    (hf : ∀ u ∈ 𝒰[K] m, ∀ v ∈ 𝒰[K] n, f (u * v) = f u) {s : Finset Kˣ}
    (hs : Set.BijOn (QuotientGroup.mk : Kˣ → Kˣ ⧸ 𝒰[K] n) s
      (QuotientGroup.mk '' (𝒰[K] m : Set Kˣ))) :
    unitQuotientSum K m n f = ∑ u ∈ s, f u := by
  sorry

/-! ### The local constant -/

/-- The right-hand side of Tate's formula for a given `c`:
`q_K^{-a/2} ∑_{u ∈ U_K/U_K^a} θ⁻¹(c u) ψ(c u)`, where `a = a(θ)`. -/
noncomputable def tateGaussSum (θ : Kˣ →* ℂˣ) (ψ : AddChar K ℂ) (c : Kˣ) : ℂ :=
  (((Nat.card 𝓀[K] : ℝ) ^ (-(conductorExponent θ : ℝ) / 2) : ℝ) : ℂ) *
    unitQuotientSum K 0 (conductorExponent θ)
      (fun u ↦ ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ψ ((c * u : Kˣ) : K))

/-- **Tate's local constant** `ε(θ, 1/2, ψ)` of a character `θ` of `K^×`, defined by Tate's formula
`q_K^{-a/2} ∑_{u ∈ U_K/U_K^a} θ⁻¹(c u) ψ(c u)`, where `a = a(θ)` and `c` is a chosen element with
`v_K(c) = ℓ - a`, `ℓ` the level of `ψ`. It does not depend on `c`
(`tateEpsilon_eq_tateGaussSum`). -/
noncomputable def tateEpsilon (θ : Kˣ →* ℂˣ) (ψ : AddChar K ℂ) : ℂ :=
  tateGaussSum θ ψ
    (Classical.epsilon fun c : Kˣ ↦ 𝓋[K] (c : K) = (level ψ - conductorExponent θ : ℤ))

variable {θ : Kˣ →* ℂˣ} {ψ : AddChar K ℂ} {l : ℤ}

/-- **Tate's formula**, for every `c` with `v_K(c) = ℓ - a(θ)`. -/
theorem tateEpsilon_eq_tateGaussSum (hθ : IsSmooth θ) (hψ : HasLevel ψ l) {c : Kˣ}
    (hc : 𝓋[K] (c : K) = (l - conductorExponent θ : ℤ)) :
    tateEpsilon θ ψ = tateGaussSum θ ψ c := by
  sorry

/-- The local constant of an unramified character: `ε(θ, 1/2, ψ) = θ(c)⁻¹` with `v_K(c) = ℓ`. -/
theorem tateEpsilon_of_conductorExponent_eq_zero (hθ : IsSmooth θ) (ha : conductorExponent θ = 0)
    (hψ : HasLevel ψ l) {c : Kˣ} (hc : 𝓋[K] (c : K) = l) :
    tateEpsilon θ ψ = ((θ c)⁻¹ : ℂˣ) := by
  sorry

/-- **Change of additive character**: `ε(θ, 1/2, ψ(β ·)) = θ(β) ε(θ, 1/2, ψ)`. -/
theorem tateEpsilon_mulShift (hθ : IsSmooth θ) (hψ : HasLevel ψ l) (β : Kˣ) :
    tateEpsilon θ (ψ.mulShift β) = θ β * tateEpsilon θ ψ := by
  sorry

theorem tateEpsilon_ne_zero (hθ : IsSmooth θ) (hψ : HasLevel ψ l) : tateEpsilon θ ψ ≠ 0 := by
  sorry

/-- The local constant at `s = 1/2` of a unitary character has absolute value one. -/
theorem norm_tateEpsilon (hθ : IsSmooth θ) (hψ : HasLevel ψ l) (h : ∀ x, ‖(θ x : ℂ)‖ = 1) :
    ‖tateEpsilon θ ψ‖ = 1 := by
  sorry

/-! ### Stationary phase and Deligne's twisting formula -/

/-- **Stationary phase.** If `a = a(θ) ≥ 2` and `c` is a leading element of `θ`, then
`ε(θ, 1/2, ψ) = q_K^{a/2 - ⌈a/2⌉} ∑_{u ∈ U_K^⌊a/2⌋/U_K^⌈a/2⌉} θ⁻¹(c u) ψ(c u)`. -/
theorem tateEpsilon_eq_unitQuotientSum (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) {c : Kˣ}
    (hc : IsLeadingElement ψ θ c) :
    tateEpsilon θ ψ =
      (((Nat.card 𝓀[K] : ℝ) ^
        ((conductorExponent θ : ℝ) / 2 - ((conductorExponent θ + 1) / 2 : ℕ)) : ℝ) : ℂ) *
        unitQuotientSum K (conductorExponent θ / 2) ((conductorExponent θ + 1) / 2)
          (fun u ↦ ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ψ ((c * u : Kˣ) : K)) := by
  sorry

section Twist

variable {β : Kˣ →* ℂˣ}

/-- Twisting by `β` with `a(β) ≤ ⌊a(θ)/2⌋` does not change the conductor exponent. -/
theorem conductorExponent_mul_of_le_half (ha : 2 ≤ conductorExponent θ) (hβ : IsSmooth β)
    (hβ' : conductorExponent β ≤ conductorExponent θ / 2) :
    conductorExponent (θ * β) = conductorExponent θ := by
  sorry

/-- Twisting by `β` with `a(β) ≤ ⌊a(θ)/2⌋` does not change the leading elements. -/
theorem IsLeadingElement.mul_of_le_half (ha : 2 ≤ conductorExponent θ) {c : K}
    (hc : IsLeadingElement ψ θ c) (hβ : IsSmooth β)
    (hβ' : conductorExponent β ≤ conductorExponent θ / 2) : IsLeadingElement ψ (θ * β) c := by
  sorry

/-- **Deligne's twisting formula** for characters (Deligne–Henniart, Théorème 4.6, in dimension
one): if `a(θ) ≥ 2`, `c` is a leading element of `θ` and `a(β) ≤ ⌊a(θ)/2⌋`, then
`ε(θβ, 1/2, ψ) = β(c)⁻¹ ε(θ, 1/2, ψ)`. -/
theorem tateEpsilon_mul_of_le_half (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) {c : Kˣ}
    (hc : IsLeadingElement ψ θ c) (hβ : IsSmooth β)
    (hβ' : conductorExponent β ≤ conductorExponent θ / 2) :
    tateEpsilon (θ * β) ψ = ((β c)⁻¹ : ℂˣ) * tateEpsilon θ ψ := by
  sorry

end Twist

end LocalConstants
