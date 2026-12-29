module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The first generalized Bernoulli number of a Dirichlet character

For a Dirichlet character `χ` modulo `C` put `B_{1,χ} = C⁻¹ ∑_{v = 1}^C χ(v) v`. The character need
not be primitive: the value depends on the modulus `C`, through the Euler factors of
`bernoulliOne_eq_mul_prod`.

For the trivial character modulo `1` this formula gives `1`, not the value `1/2` of the general
theory of generalized Bernoulli numbers; statements about `bernoulliOne` therefore assume `χ ≠ 1`
where it matters.

The nonvanishing of `B_{1,χ}` for odd primitive `χ` is an assumption package; see
`LocalConstants.Packages.Bernoulli`.

## References

* L. C. Washington, *Introduction to cyclotomic fields*, Chapter 4.
* N. Aoki, *On multi-quadratic Gauss sums*, Comment. Math. Univ. St. Pauli 59 (2010), Lemma 4.3, and
  K. Momihara, *Powers of Gauss sums in quadratic fields*, J. Number Theory 238 (2022), Lemma 3.3,
  for the Euler-factor formula.
-/

@[expose] public section

namespace LocalConstants

variable {F : Type*} [Field F] {C : ℕ}

/-- The first generalized Bernoulli number `B_{1,χ} = C⁻¹ ∑_{v = 1}^C χ(v) v` of a Dirichlet
character `χ` modulo `C`, primitive or not. -/
def bernoulliOne (χ : DirichletCharacter F C) : F :=
  (C : F)⁻¹ * ∑ v ∈ Finset.Icc 1 C, χ (v : ZMod C) * v

/-- `B_{1,χ}` as a sum over units: `C⁻¹ ∑_{v ∈ (ℤ/C)ˣ} [v]_C χ(v)`, for `C > 1`. -/
theorem bernoulliOne_eq_sum_units [NeZero C] (hC : C ≠ 1) (χ : DirichletCharacter F C) :
    bernoulliOne χ = (C : F)⁻¹ * ∑ v : (ZMod C)ˣ, ((v : ZMod C).val : F) * χ (v : ZMod C) := by
  sorry

/-- `B_{1,χ} = 0` for even nontrivial `χ`. -/
theorem bernoulliOne_eq_zero_of_even [CharZero F] [NeZero C] {χ : DirichletCharacter F C}
    (hχ : χ ≠ 1) (hχ' : χ.Even) : bernoulliOne χ = 0 := by
  sorry

/-- The **imprimitive Bernoulli formula** with Euler factors at the omitted primes: for a nontrivial
Dirichlet character `χ` modulo `C`, with associated primitive character `χ₀` of conductor `c`,
`B_{1,χ} = B_{1,χ₀} ∏_{ℓ ∣ C, ℓ ∤ c} (1 - χ₀(ℓ))`, the product over primes `ℓ`. -/
theorem bernoulliOne_eq_mul_prod [CharZero F] [NeZero C] {χ : DirichletCharacter F C}
    (hχ : χ ≠ 1) :
    bernoulliOne χ = bernoulliOne χ.primitiveCharacter *
      ∏ l ∈ C.primeFactors with ¬ l ∣ χ.conductor,
        (1 - χ.primitiveCharacter (l : ZMod χ.conductor)) := by
  sorry

/-- `L(0, χ) = -B_{1,χ}` for a nontrivial Dirichlet character `χ`. -/
theorem LFunction_zero_eq_neg_bernoulliOne [NeZero C] {χ : DirichletCharacter ℂ C}
    (hχ : χ ≠ 1) : DirichletCharacter.LFunction χ 0 = -bernoulliOne χ := by
  sorry

end LocalConstants
