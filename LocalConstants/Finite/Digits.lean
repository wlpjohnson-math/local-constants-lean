module

public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Digit sums of residues and fractional parts

For a base `p`, a length `L` and `M = p ^ L - 1`, this file states the classical facts about the
base-`p` digit sum `s_p([a]_M)` of the least nonnegative residue `[a]_M` of an integer `a`:

* multiplication by `p` modulo `M` rotates the digits (`Nat.digit_pow_mul_mod`);
* `s_p([a]_M) / (p - 1) = ∑_{h < L} {p ^ h a / M}` (`sum_fract_pow_mul_div`);
* the complement formula `s_p([a]_M) + s_p([-a]_M) = L (p - 1)`.

It also states Hermite's identity in fractional-part form, that is, the distribution relation of
the first Bernoulli function `{x} - 1/2`. The floor form is Mathlib's `Int.sum_floor_add_div`.

The digit sum of a natural number `n` is Mathlib's `(p.digits n).sum`.
-/

@[expose] public section

namespace LocalConstants

/-- `residueDigitSum p L a = s_p([a]_M)` with `M = p ^ L - 1`: the sum of the base-`p` digits of the
least nonnegative residue `[a]_M` of the integer `a` modulo `M`. Meaningful for `p ≥ 2`, `L ≥ 1`. -/
def residueDigitSum (p L : ℕ) (a : ℤ) : ℕ :=
  (p.digits (a % ((p ^ L - 1 : ℕ) : ℤ)).toNat).sum

end LocalConstants

/-! ### Digits -/

/-- **Cyclic shift.** For `0 ≤ a < p ^ L - 1`, the base-`p` digits of the residue
`[p ^ h * a]_{p ^ L - 1}` are those of `a`, rotated by `h` places: the digit of `a` at position `i`
moves to position `(i + h) mod L`. The digit of `n` at position `j` is `n / p ^ j % p`. -/
theorem Nat.digit_pow_mul_mod {p L a : ℕ} (hp : 1 < p) (ha : a < p ^ L - 1) (h : ℕ) {i : ℕ}
    (hi : i < L) :
    (p ^ h * a % (p ^ L - 1)) / p ^ ((i + h) % L) % p = a / p ^ i % p := by
  sorry

/-- The sum of the `L` cyclic rotations of the digits of `a`:
`∑_{h < L} [p ^ h a]_M = s_p(a) M / (p - 1)` for `0 ≤ a < M = p ^ L - 1`, written without
division. -/
theorem Nat.sub_one_mul_sum_pow_mul_mod {p L a : ℕ} (hp : 1 < p) (ha : a < p ^ L - 1) :
    (p - 1) * ∑ h ∈ Finset.range L, p ^ h * a % (p ^ L - 1) =
      (p.digits a).sum * (p ^ L - 1) := by
  sorry

/-- Adding one: `s_p(w + 1) - s_p(w) = 1 - (p - 1) v_p(w + 1)`, written without subtraction of
digit sums. -/
theorem Nat.sum_digits_succ_add {p : ℕ} [Fact p.Prime] (w : ℕ) :
    (p.digits (w + 1)).sum + (p - 1) * padicValNat p (w + 1) = (p.digits w).sum + 1 := by
  sorry

/-- The digit sum is additive over blocks of digits: `s_p(x + p ^ f h) = s_p(x) + s_p(h)` for
`x < p ^ f`. -/
theorem Nat.sum_digits_add_pow_mul {p f x : ℕ} (hp : 1 < p) (hx : x < p ^ f) (h : ℕ) :
    (p.digits (x + p ^ f * h)).sum = (p.digits x).sum + (p.digits h).sum := by
  sorry

/-! ### Fractional parts -/

/-- **Hermite's identity** for the fractional part:
`∑_{i < ℓ} {x + i / ℓ} = {ℓ x} + (ℓ - 1) / 2`. -/
theorem Int.sum_fract_add_div {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
    [FloorRing F] (x : F) {l : ℕ} (hl : l ≠ 0) :
    ∑ i ∈ Finset.range l, Int.fract (x + i / l) = Int.fract (l * x) + (l - 1) / 2 := by
  sorry

/-- The **distribution relation** of the first Bernoulli function `{x} - 1/2`. -/
theorem Int.sum_fract_sub_half_add_div {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
    [FloorRing F] (x : F) {l : ℕ} (hl : l ≠ 0) :
    ∑ i ∈ Finset.range l, (Int.fract (x + i / l) - 1 / 2) = Int.fract (l * x) - 1 / 2 := by
  sorry

/-! ### Digit sums of residues -/

namespace LocalConstants

variable {p L : ℕ}

/-- The digit sum as a sum of fractional parts:
`∑_{h < L} {p ^ h a / M} = s_p([a]_M) / (p - 1)` with `M = p ^ L - 1`, for every integer `a`. -/
theorem sum_fract_pow_mul_div (hp : 1 < p) (hL : L ≠ 0) (a : ℤ) :
    ∑ h ∈ Finset.range L, Int.fract ((p : ℚ) ^ h * (a / ((p : ℚ) ^ L - 1))) =
      residueDigitSum p L a / ((p : ℚ) - 1) := by
  sorry

/-- `s_p([p a]_M) = s_p([a]_M)`. -/
theorem residueDigitSum_mul_left (hp : 1 < p) (hL : L ≠ 0) (a : ℤ) :
    residueDigitSum p L (p * a) = residueDigitSum p L a := by
  sorry

/-- **Complement formula**: `s_p([a]_M) + s_p([-a]_M) = L (p - 1)` if `M = p ^ L - 1` does not
divide `a`. -/
theorem residueDigitSum_add_neg (hp : 1 < p) (hL : L ≠ 0) {a : ℤ} (ha : ¬ ((p : ℤ) ^ L - 1) ∣ a) :
    residueDigitSum p L a + residueDigitSum p L (-a) = L * (p - 1) := by
  sorry

/-- `s_p([a]_M) ≡ a` modulo `p - 1`. -/
theorem residueDigitSum_modEq (hp : 1 < p) (hL : L ≠ 0) (a : ℤ) :
    (residueDigitSum p L a : ℤ) ≡ a [ZMOD (p : ℤ) - 1] := by
  sorry

end LocalConstants
