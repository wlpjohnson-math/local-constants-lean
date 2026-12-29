module

public import LocalConstants.Finite.Bernoulli

import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Assumption package (temporary): nonvanishing of odd generalized Bernoulli numbers

`LocalConstants.OddBernoulliNonvanishing` records `B_{1,χ} ≠ 0` for odd primitive Dirichlet
characters `χ`. It is discharged by `LocalConstants.oddBernoulliNonvanishing`, from
`LFunction_zero_eq_neg_bernoulliOne` and Mathlib's
`DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos`.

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

/-- The package `OddBernoulliNonvanishing` holds: `B_{1,χ} ≠ 0` for every odd primitive Dirichlet
character `χ`, of any modulus `C ≥ 1`. -/
theorem oddBernoulliNonvanishing : OddBernoulliNonvanishing := by
  refine ⟨fun χ hprim hodd h ↦ ?_⟩
  have h1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.Odd, MulChar.one_apply (isUnit_one.neg)] at hodd
    norm_num at hodd
  have h0 : DirichletCharacter.LFunction χ 0 = 0 := by
    rw [LFunction_zero_eq_neg_bernoulliOne h1, h, neg_zero]
  rw [DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hprim (by simp),
    hodd.gammaFactor_def, zero_add] at h0
  exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp) h0.1

/-- For an odd Dirichlet character `χ` modulo `C`, primitive or not, `B_{1,χ} ≠ 0` if and only if
`χ₀(ℓ) ≠ 1` for every prime `ℓ ∣ C` not dividing the conductor of `χ`, where `χ₀` is the primitive
character inducing `χ`. -/
theorem OddBernoulliNonvanishing.bernoulliOne_ne_zero_iff (h : OddBernoulliNonvanishing) {C : ℕ}
    [NeZero C] {χ : DirichletCharacter ℂ C} (hχ : χ.Odd) :
    bernoulliOne χ ≠ 0 ↔ ∀ l ∈ C.primeFactors, ¬ l ∣ χ.conductor →
      χ.primitiveCharacter (l : ZMod χ.conductor) ≠ 1 := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have h1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.Odd, MulChar.one_apply (isUnit_one.neg)] at hχ
    norm_num at hχ
  have hodd : χ.primitiveCharacter.Odd := by
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter
      χ.conductor_dvd_level (-1)
    rw [DirichletCharacter.changeLevel_primitiveCharacter, Units.val_neg, Units.val_one,
      ZMod.cast_neg χ.conductor_dvd_level, ZMod.cast_one χ.conductor_dvd_level] at h2
    exact h2.symm.trans hχ
  rw [bernoulliOne_eq_mul_prod h1, mul_ne_zero_iff_left
    (h.bernoulliOne_ne_zero _ χ.primitiveCharacter_isPrimitive hodd), Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, and_imp]
  exact forall₃_congr fun _ _ _ ↦ sub_ne_zero.trans ne_comm

end LocalConstants
