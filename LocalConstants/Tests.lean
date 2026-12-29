import LocalConstants.Finite.Digits
import LocalConstants.Finite.GaussSum
import LocalConstants.Finite.Stickelberger
import LocalConstants.Finite.Bernoulli
import LocalConstants.Finite.UnitGroupFourier

/-!
# Sanity tests

Small cases and evaluations that check the definitions of this library. Nothing here depends on a
theorem whose proof is still open.
-/

open LocalConstants NumberField

namespace LocalConstantsTests

/-! ### Digit sums -/

-- Example 5.6 of the prime-degree paper: `q = 9`, `n = 9`, `M = 9 ^ 9 - 1 = 3 ^ 18 - 1`. The
-- exponents `27 M / 152` and `87 M / 152` have ternary digit sum `15`; after adding `M / 8`, both
-- have digit sum `18`. `#guard` succeeds silently, which the `#`-command linter would flag.
set_option linter.hashCommand false in
#guard residueDigitSum 3 18 (27 * ((3 ^ 18 - 1) / 152)) = 15
set_option linter.hashCommand false in
#guard residueDigitSum 3 18 (87 * ((3 ^ 18 - 1) / 152)) = 15
set_option linter.hashCommand false in
#guard residueDigitSum 3 18 (27 * ((3 ^ 18 - 1) / 152) + (3 ^ 18 - 1) / 8) = 18
set_option linter.hashCommand false in
#guard residueDigitSum 3 18 (87 * ((3 ^ 18 - 1) / 152) + (3 ^ 18 - 1) / 8) = 18

-- Brute-force checks of the statements of `Digits.lean` for small `p` and `L`: the cyclic shift,
-- the sum of the rotations, the complement formula, adding one, and blocks of digits.
set_option linter.hashCommand false in
#guard ∀ p ∈ [2, 3, 5], ∀ L ∈ [1, 2, 3], ∀ a < p ^ L - 1, ∀ h < 5, ∀ i < L,
  (p ^ h * a % (p ^ L - 1)) / p ^ ((i + h) % L) % p = a / p ^ i % p
set_option linter.hashCommand false in
#guard ∀ p ∈ [2, 3, 5], ∀ L ∈ [1, 2, 3], ∀ a < p ^ L - 1,
  (p - 1) * ∑ h ∈ Finset.range L, p ^ h * a % (p ^ L - 1) = (p.digits a).sum * (p ^ L - 1)
set_option linter.hashCommand false in
#guard ∀ p ∈ ([2, 3, 5] : List ℕ), ∀ L ∈ ([1, 2, 3] : List ℕ), ∀ a ∈ List.range (3 * p ^ L),
  (p ^ L - 1) ∣ a ∨ residueDigitSum p L (a : ℤ) + residueDigitSum p L (-(a : ℤ)) = L * (p - 1)
set_option linter.hashCommand false in
#guard ∀ p ∈ ([2, 3, 5] : List ℕ), ∀ w ∈ List.range 130,
  (p.digits (w + 1)).sum + (p - 1) * padicValNat p (w + 1) = (p.digits w).sum + 1
set_option linter.hashCommand false in
#guard ∀ p ∈ [2, 3, 5], ∀ f < 3, ∀ x < p ^ f, ∀ h < 30,
  (p.digits (x + p ^ f * h)).sum = (p.digits x).sum + (p.digits h).sum

/-- The introduction's example over `𝔽₄` in degree three: the character with exponent `7` modulo
`63` has digit sum `3`, in accordance with the Gauss sum `8 = 2 ^ 3`. -/
theorem residueDigitSum_two_six_seven : residueDigitSum 2 6 7 = 3 := by
  norm_num [residueDigitSum]

/-- The residue is the least nonnegative one: `[-7]_63 = 56` has digit sum `3`. -/
theorem residueDigitSum_two_six_neg_seven : residueDigitSum 2 6 (-7) = 3 := by
  norm_num [residueDigitSum]

/-- Multiples of `M` have digit sum `0`, not `L (p - 1)`. -/
theorem residueDigitSum_modulus : residueDigitSum 3 2 8 = 0 := by
  norm_num [residueDigitSum]

/-- The digit sum as a sum of fractional parts, for `p = 2`, `L = 2`, `a = 1`:
`{1/3} + {2/3} = 1`. -/
theorem sum_fract_two_two_one :
    ∑ h ∈ Finset.range 2, Int.fract ((2 : ℚ) ^ h * ((1 : ℤ) / ((2 : ℚ) ^ 2 - 1))) =
      residueDigitSum 2 2 1 / ((2 : ℚ) - 1) := by
  norm_num [Finset.sum_range_succ, residueDigitSum, Int.fract]

/-! ### Gauss sums -/

/-- For `K = k` the Gauss sum is Mathlib's `gaussSum`. -/
theorem traceGaussSum_self {k R : Type*} [Field k] [Fintype k] [CommRing R] (ψ : AddChar k R)
    (ρ : MulChar k R) : traceGaussSum ψ ρ = gaussSum ρ ψ := by
  simp [traceGaussSum, traceLift, gaussSum]

/-- For `K = k` the norm lift is the identity. -/
theorem normLift_self {k R : Type*} [Field k] [CommRing R] (η : MulChar k R) :
    normLift k η = η := by
  ext x
  simp [normLift, Algebra.norm_self]

/-- The Gauss sum of the quadratic character of `𝔽₃` for the canonical character is `ζ - ζ ^ 2`. -/
theorem gaussSum_quadraticChar_three {R : Type*} [CommRing R] {ζ : R} (hζ : IsPrimitiveRoot ζ 3)
    {ρ : MulChar (ZMod 3) R} (hρ : ρ 2 = -1) :
    traceGaussSum (AddChar.traceChar (ZMod 3) hζ) ρ = ζ - ζ ^ 2 := by
  have v1 : (1 : ZMod 3).val = 1 := by decide
  have v2 : (2 : ZMod 3).val = 2 := by decide
  have hs (f : ZMod 3 → R) : ∑ a, f a = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  rw [traceGaussSum_self, gaussSum, hs]
  simp only [AddChar.traceChar_apply, Algebra.trace_self_apply, hρ, v1, v2, MulChar.map_zero,
    MulChar.map_one]
  simp [sub_eq_add_neg]

/-- The data of Stickelberger's theorem for `K = 𝔽₂` in `ℤ`, the ring of integers of `ℚ`:
`𝔓 = (2)`, the trivial Teichmüller character and `ζ = -1`. -/
theorem nonempty_stickelbergerData_two : Nonempty (StickelbergerData 2 (ZMod 2) ℚ) := by
  let 𝔓 : Ideal (𝓞 ℚ) := (Ideal.span {(2 : ℤ)}).comap Rat.ringOfIntegersEquiv
  have hprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two
  have h𝔓 : 𝔓.IsPrime := Ideal.comap_isPrime _ _
  have h2 : ((2 : ℕ) : 𝓞 ℚ) ∈ 𝔓 := by
    rw [Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  have hchar : CharP (𝓞 ℚ ⧸ 𝔓) 2 := by
    refine (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk 𝔓)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h2
  refine ⟨⟨𝔓, h𝔓, h2, ZMod.castHom (dvd_refl 2) _, 1, fun x ↦ ?_, -1, ?_⟩⟩
  · obtain rfl | rfl : x = 0 ∨ x = 1 := by revert x; decide
    · rw [MulChar.map_zero, map_zero, map_zero]
    · rw [MulChar.map_one, map_one, map_one]
  · exact IsPrimitiveRoot.neg_one 0 (by norm_num)

/-! ### Bernoulli numbers -/

/-- `B_{1,χ₄} = (1 - 3) / 4 = -1/2`. -/
theorem bernoulliOne_χ₄ :
    bernoulliOne (ZMod.χ₄.ringHomComp (Int.castRingHom ℚ) : DirichletCharacter ℚ 4) = -1 / 2 := by
  have h : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have h1 : ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 := by decide
  have h2 : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
  have h3 : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
  have h4 : ZMod.χ₄ ((4 : ℕ) : ZMod 4) = 0 := by decide
  rw [bernoulliOne, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [MulChar.ringHomComp_apply, h1, h2, h3, h4]
  norm_num

/-- The convention for the trivial character modulo `1`: the defining formula gives `1`. -/
theorem bernoulliOne_one : bernoulliOne (1 : DirichletCharacter ℚ 1) = 1 := by
  have h : ((1 : ℕ) : ZMod 1) = 1 := by decide
  simp only [bernoulliOne, Finset.Icc_self, Finset.sum_singleton, h, MulChar.map_one]
  norm_num

/-! ### Fourier analysis on unit groups -/

/-- The coefficient of the constant function `1` at the trivial character is `φ(D)`. -/
theorem unitFourierCoeff_one (D : ℕ) [NeZero D] :
    unitFourierCoeff (fun _ ↦ 1) (1 : DirichletCharacter ℂ D) = D.totient := by
  simp [unitFourierCoeff, ZMod.card_units_eq_totient]

/-- The components of the trivial character are trivial. -/
theorem crtComponent_one {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) (i : ι) :
    crtComponent hm (1 : DirichletCharacter ℂ (∏ i, m i)) i = 1 := by
  ext u
  have h : IsUnit (Function.update (1 : ∀ j, ZMod (m j)) i (u : ZMod (m i))) := by
    rw [Pi.isUnit_iff]
    intro j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have h' := h.map (ZMod.prodEquivPi m hm).symm
  rw [MulChar.one_apply_coe]
  exact MulChar.one_apply h'

end LocalConstantsTests
