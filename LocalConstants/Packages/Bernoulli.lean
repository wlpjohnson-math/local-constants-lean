module

public import LocalConstants.Finite.Bernoulli

/-!
# Assumption package (temporary): nonvanishing of odd generalized Bernoulli numbers

`LocalConstants.OddBernoulliNonvanishing` records `B_{1,χ} ≠ 0` for odd primitive Dirichlet
characters `χ`. It is to be replaced by a proof, from `LFunction_zero_eq_neg_bernoulliOne` and
Mathlib's `DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos`.

## References

* L. C. Washington, *Introduction to cyclotomic fields*, Chapter 4.
-/

@[expose] public section

namespace LocalConstants

/-- **Nonvanishing of `B_{1,χ}`** (assumption package). Source: Washington, *Introduction to
cyclotomic fields*, Chapter 4: `L(0, χ) = -B_{1,χ}`, and for odd primitive `χ` the functional
equation relates `L(0, χ)` to `L(1, χ⁻¹) ≠ 0`. -/
structure OddBernoulliNonvanishing : Prop where
  /-- `B_{1,χ} ≠ 0` for every odd primitive Dirichlet character `χ` modulo `C ≥ 1`. -/
  bernoulliOne_ne_zero : ∀ {C : ℕ} [NeZero C] (χ : DirichletCharacter ℂ C),
    χ.IsPrimitive → χ.Odd → bernoulliOne χ ≠ 0

/-- For an odd Dirichlet character `χ` modulo `C`, primitive or not, `B_{1,χ} ≠ 0` if and only if
`χ₀(ℓ) ≠ 1` for every prime `ℓ ∣ C` not dividing the conductor of `χ`, where `χ₀` is the primitive
character inducing `χ`. -/
theorem OddBernoulliNonvanishing.bernoulliOne_ne_zero_iff (h : OddBernoulliNonvanishing) {C : ℕ}
    [NeZero C] {χ : DirichletCharacter ℂ C} (hχ : χ.Odd) :
    bernoulliOne χ ≠ 0 ↔ ∀ l ∈ C.primeFactors, ¬ l ∣ χ.conductor →
      χ.primitiveCharacter (l : ZMod χ.conductor) ≠ 1 := by
  sorry

end LocalConstants
