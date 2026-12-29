module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas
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

/-- A number below `p ^ L` is the sum of its first `L` digits times powers of `p`, and its digit
sum is the sum of these digits. -/
private lemma eq_sum_digit_and_sum_digits_eq {p : ℕ} (hp : 1 < p) (L n : ℕ) (hn : n < p ^ L) :
    n = ∑ j ∈ Finset.range L, n / p ^ j % p * p ^ j ∧
      (p.digits n).sum = ∑ j ∈ Finset.range L, n / p ^ j % p := by
  have hp0 : 0 < p := by omega
  induction L generalizing n with
  | zero => simp_all
  | succ L ih =>
    obtain ⟨h1, h2⟩ := ih (n / p) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hn))
    have hdiv : ∀ j, n / p ^ (j + 1) = n / p / p ^ j := fun j ↦ by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hdig : (p.digits n).sum = n % p + (p.digits (n / p)).sum := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp
      · rw [Nat.digits_def' hp h, List.sum_cons]
    constructor
    · rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
      simp only [hdiv]
      simp only [pow_succ, ← mul_assoc]
      rw [← Finset.sum_mul, ← h1, Nat.div_add_mod']
    · rw [Finset.sum_range_succ', hdig, h2]
      simp only [hdiv, pow_zero, Nat.div_one, add_comm]

/-- The low and high blocks of the digits of `x + p ^ m * y` with `x < p ^ m`. -/
private lemma digit_add_pow_mul {p m x : ℕ} (hp : 1 < p) (hx : x < p ^ m) (y j : ℕ) :
    (x + p ^ m * y) / p ^ j % p = if j < m then x / p ^ j % p else y / p ^ (j - m) % p := by
  have hp0 : 0 < p := by omega
  split_ifs with h
  · have e : p ^ m * y = p ^ j * (p * (p ^ (m - j - 1) * y)) := by
      rw [← mul_assoc p, ← pow_succ', ← mul_assoc (p ^ j), ← pow_add]
      congr 2
      omega
    rw [e, Nat.add_mul_div_left _ _ (pow_pos hp0 _), Nat.add_mul_mod_self_left]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [Nat.add_sub_cancel_left, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (pow_pos hp0 _), Nat.div_eq_of_lt hx, zero_add]

/-- **Cyclic shift.** For `0 ≤ a < p ^ L - 1`, the base-`p` digits of the residue
`[p ^ h * a]_{p ^ L - 1}` are those of `a`, rotated by `h` places: the digit of `a` at position `i`
moves to position `(i + h) mod L`. The digit of `n` at position `j` is `n / p ^ j % p`. -/
theorem Nat.digit_pow_mul_mod {p L a : ℕ} (hp : 1 < p) (ha : a < p ^ L - 1) (h : ℕ) {i : ℕ}
    (hi : i < L) :
    (p ^ h * a % (p ^ L - 1)) / p ^ ((i + h) % L) % p = a / p ^ i % p := by
  have hp0 : 0 < p := by omega
  have hL : 0 < L := by omega
  have hpow : p ^ h * a % (p ^ L - 1) = p ^ (h % L) * a % (p ^ L - 1) := by
    have h1 : p ^ L ≡ 1 [MOD p ^ L - 1] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp0)).2 dvd_rfl).symm
    have h2 : p ^ h ≡ p ^ (h % L) [MOD p ^ L - 1] := by
      conv_lhs => rw [← Nat.div_add_mod h L, pow_add, pow_mul]
      simpa using (h1.pow (h / L)).mul_right (p ^ (h % L))
    exact h2.mul_right a
  have hidx : (i + h) % L = (i + h % L) % L := by rw [Nat.add_mod_mod]
  rw [hpow, hidx]
  have hh : h % L < L := Nat.mod_lt _ hL
  generalize h % L = e at hh ⊢
  obtain ⟨q, r, har, hrlt⟩ : ∃ q r, a = r + p ^ (L - e) * q ∧ r < p ^ (L - e) :=
    ⟨a / p ^ (L - e), a % p ^ (L - e), (Nat.mod_add_div _ _).symm, Nat.mod_lt _ (pow_pos hp0 _)⟩
  have hsplit : p ^ L = p ^ e * p ^ (L - e) := by rw [← pow_add]; congr 1; omega
  have hqlt : q < p ^ e := by
    refine Nat.lt_of_mul_lt_mul_left (a := p ^ (L - e)) ?_
    rw [mul_comm _ (p ^ e), ← hsplit]
    omega
  have hle : q + p ^ e * r < p ^ L - 1 := by
    have hb : p ^ e * r + p ^ e ≤ p ^ L := by
      rw [hsplit, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hrlt
    rcases lt_or_eq_of_le (show q + p ^ e * r ≤ p ^ L - 1 by omega) with h' | h'
    · exact h'
    exfalso
    have hq' : q + 1 = p ^ e := by omega
    have hr' : r + 1 = p ^ (L - e) := by
      have : p ^ e * (r + 1) = p ^ e * p ^ (L - e) := by rw [← hsplit, mul_add_one]; omega
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp0 _) this
    have : a + 1 = p ^ L := by
      rw [har, hsplit, mul_comm (p ^ e), ← hq', mul_add_one, add_right_comm, hr', add_comm]
    omega
  have hres : p ^ e * a % (p ^ L - 1) = q + p ^ e * r := by
    have : p ^ e * a = (q + p ^ e * r) + (p ^ L - 1) * q := by
      have h1 : (p ^ L - 1) * q + q = p ^ L * q := by
        rw [Nat.sub_one_mul,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (pow_pos hp0 _))]
      conv_lhs => rw [har]
      rw [mul_add, ← mul_assoc, ← hsplit]
      omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hle]
  rw [hres, digit_add_pow_mul hp hqlt]
  conv_rhs => rw [har, digit_add_pow_mul hp hrlt]
  by_cases hie : i + e < L
  · rw [Nat.mod_eq_of_lt hie, ite_eq_right (by omega), Nat.add_sub_cancel, ite_eq_left (by omega)]
  · have : (i + e) % L = i + e - L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this, ite_eq_left (by omega), ite_eq_right (by omega),
      show i - (L - e) = i + e - L by omega]

/-- The sum of the `L` cyclic rotations of the digits of `a`:
`∑_{h < L} [p ^ h a]_M = s_p(a) M / (p - 1)` for `0 ≤ a < M = p ^ L - 1`, written without
division. -/
theorem Nat.sub_one_mul_sum_pow_mul_mod {p L a : ℕ} (hp : 1 < p) (ha : a < p ^ L - 1) :
    (p - 1) * ∑ h ∈ Finset.range L, p ^ h * a % (p ^ L - 1) =
      (p.digits a).sum * (p ^ L - 1) := by
  have hL : NeZero L := ⟨by rintro rfl; simp at ha⟩
  have hres : ∀ h, p ^ h * a % (p ^ L - 1) =
      ∑ i : Fin L, a / p ^ (i : ℕ) % p * p ^ ((i + h : ℕ) % L) := by
    intro h
    have hlt : p ^ h * a % (p ^ L - 1) < p ^ L :=
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.sub_le _ _)
    conv_lhs => rw [(eq_sum_digit_and_sum_digits_eq hp L _ hlt).1]
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Equiv.sum_comp (Equiv.addRight (Fin.ofNat L h)) _).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hv : ((i + Fin.ofNat L h : Fin L) : ℕ) = (i + h : ℕ) % L := by
      simp [Fin.val_add]
    rw [Equiv.coe_addRight, hv, Nat.digit_pow_mul_mod hp ha h i.isLt]
  have hrot : ∀ i : Fin L, ∑ h ∈ Finset.range L, p ^ ((i + h : ℕ) % L) =
      ∑ j ∈ Finset.range L, p ^ j := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range (fun h ↦ p ^ ((i + h : ℕ) % L)),
      ← Fin.sum_univ_eq_sum_range (fun j ↦ p ^ j)]
    refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans
      (Equiv.sum_comp (Equiv.addLeft i) fun j : Fin L ↦ p ^ (j : ℕ))
    simp [Fin.val_add]
  have hgeom : (p - 1) * ∑ j ∈ Finset.range L, p ^ j = p ^ L - 1 := by
    rw [mul_comm, geom_sum_mul_of_one_le hp.le]
  have hs : (p.digits a).sum = ∑ i : Fin L, a / p ^ (i : ℕ) % p := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ a / p ^ i % p)]
    exact (eq_sum_digit_and_sum_digits_eq hp L a (by omega)).2
  simp_rw [hres]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hrot]
  rw [← Finset.sum_mul, ← hs, mul_left_comm, hgeom]

/-- Adding one: `s_p(w + 1) - s_p(w) = 1 - (p - 1) v_p(w + 1)`, written without subtraction of
digit sums. -/
theorem Nat.sum_digits_succ_add {p : ℕ} [Fact p.Prime] (w : ℕ) :
    (p.digits (w + 1)).sum + (p - 1) * padicValNat p (w + 1) = (p.digits w).sum + 1 := by
  have h1 := Nat.Prime.sub_one_mul_multiplicity_factorial (n := w + 1) (p := p) Fact.out
  have h2 := Nat.Prime.sub_one_mul_multiplicity_factorial (n := w) (p := p) Fact.out
  have h3 := Nat.digit_sum_le p w
  have h4 := Nat.digit_sum_le p (w + 1)
  rw [Nat.factorial_succ, Nat.multiplicity_mul w.succ_ne_zero w.factorial_ne_zero, mul_add] at h1
  simp only [Nat.succ_eq_add_one] at h1
  rw [padicValNat_def]
  omega

/-- The digit sum is additive over blocks of digits: `s_p(x + p ^ f h) = s_p(x) + s_p(h)` for
`x < p ^ f`. -/
theorem Nat.sum_digits_add_pow_mul {p f x : ℕ} (hp : 1 < p) (hx : x < p ^ f) (h : ℕ) :
    (p.digits (x + p ^ f * h)).sum = (p.digits x).sum + (p.digits h).sum := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  have hlen : (p.digits x).length ≤ f := (Nat.digits_length_le_iff hp x).2 hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlen
  rw [← Nat.digits_append_zeroes_append_digits hp hh]
  simp

/-! ### Fractional parts -/

/-- **Hermite's identity** for the fractional part:
`∑_{i < ℓ} {x + i / ℓ} = {ℓ x} + (ℓ - 1) / 2`. -/
theorem Int.sum_fract_add_div {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
    [FloorRing F] (x : F) {l : ℕ} (hl : l ≠ 0) :
    ∑ i ∈ Finset.range l, Int.fract (x + i / l) = Int.fract (l * x) + (l - 1) / 2 := by
  have hl' : (l : F) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hfloor : ∑ i ∈ Finset.range l, ⌊x + i / l⌋ = ⌊(l : F) * x⌋ := by
    exact Int.sum_floor_add_div x l
  have hid : ∑ i ∈ Finset.range l, (i : F) = l * (l - 1) / 2 := by
    have h := congrArg (Nat.cast : ℕ → F) (Finset.sum_range_id_mul_two l)
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hl)] at h
    rw [eq_div_iff two_ne_zero, h]
  simp only [Int.fract]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Int.cast_sum, hfloor, ← Finset.sum_div,
    hid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- The **distribution relation** of the first Bernoulli function `{x} - 1/2`. -/
theorem Int.sum_fract_sub_half_add_div {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
    [FloorRing F] (x : F) {l : ℕ} (hl : l ≠ 0) :
    ∑ i ∈ Finset.range l, (Int.fract (x + i / l) - 1 / 2) = Int.fract (l * x) - 1 / 2 := by
  rw [Finset.sum_sub_distrib, Int.sum_fract_add_div x hl, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-! ### Digit sums of residues -/

namespace LocalConstants

variable {p L : ℕ}

private lemma pow_sub_one_pos (hp : 1 < p) (hL : L ≠ 0) : 0 < p ^ L - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow hL hp)

private lemma cast_pow_sub_one {R : Type*} [Ring R] (hp : 1 < p) :
    ((p ^ L - 1 : ℕ) : R) = (p : R) ^ L - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one]

/-- The digit sum as a sum of fractional parts:
`∑_{h < L} {p ^ h a / M} = s_p([a]_M) / (p - 1)` with `M = p ^ L - 1`, for every integer `a`. -/
theorem sum_fract_pow_mul_div (hp : 1 < p) (hL : L ≠ 0) (a : ℤ) :
    ∑ h ∈ Finset.range L, Int.fract ((p : ℚ) ^ h * (a / ((p : ℚ) ^ L - 1))) =
      residueDigitSum p L a / ((p : ℚ) - 1) := by
  have hM := pow_sub_one_pos hp hL
  set r := (a % ((p ^ L - 1 : ℕ) : ℤ)).toNat with hr
  have hr0 : (r : ℤ) = a % ((p ^ L - 1 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hrlt : r < p ^ L - 1 := by
    have := Int.emod_lt_of_pos a (b := ((p ^ L - 1 : ℕ) : ℤ)) (by omega)
    omega
  have hMq : ((p ^ L - 1 : ℕ) : ℚ) = (p : ℚ) ^ L - 1 := cast_pow_sub_one hp
  have hMq0 : ((p ^ L - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hterm : ∀ h, Int.fract ((p : ℚ) ^ h * (a / ((p : ℚ) ^ L - 1))) =
      ((p ^ h * r % (p ^ L - 1) : ℕ) : ℚ) / ((p ^ L - 1 : ℕ) : ℚ) := by
    intro h
    obtain ⟨k, hk⟩ : ∃ k : ℤ, a = r + ((p ^ L - 1 : ℕ) : ℤ) * k :=
      ⟨a / ((p ^ L - 1 : ℕ) : ℤ), by rw [hr0, Int.emod_add_mul_ediv]⟩
    have e : (p : ℚ) ^ h * (a / ((p : ℚ) ^ L - 1)) =
        ((p ^ h * r : ℕ) : ℚ) / ((p ^ L - 1 : ℕ) : ℚ) + (((p : ℤ) ^ h * k : ℤ) : ℚ) := by
      have hk' : (a : ℚ) = r + ((p ^ L - 1 : ℕ) : ℚ) * k := by exact_mod_cast hk
      rw [← hMq, hk', Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      field_simp
    rw [e, Int.fract_add_intCast, Int.fract_div_natCast_eq_div_natCast_mod]
  have hsum := congrArg (Nat.cast : ℕ → ℚ) (Nat.sub_one_mul_sum_pow_mul_mod hp hrlt)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hp.le, Nat.cast_one] at hsum
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.ne')
  rw [Finset.sum_congr rfl fun h _ ↦ hterm h, ← Finset.sum_div, residueDigitSum, ← hr,
    div_eq_div_iff hMq0 hp1, mul_comm, hsum]

/-- `s_p([p a]_M) = s_p([a]_M)`. -/
theorem residueDigitSum_mul_left (hp : 1 < p) (hL : L ≠ 0) (a : ℤ) :
    residueDigitSum p L (p * a) = residueDigitSum p L a := by
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.ne')
  have hM : (p : ℚ) ^ L - 1 ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast (Nat.one_lt_pow hL hp).ne')
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, ∀ h,
      f h = Int.fract ((p : ℚ) ^ h * (a / ((p : ℚ) ^ L - 1))) := ⟨_, fun _ ↦ rfl⟩
  have hper : f L = f 0 := by
    have : (p : ℚ) ^ L * (a / ((p : ℚ) ^ L - 1)) = a / ((p : ℚ) ^ L - 1) + (a : ℚ) := by
      field_simp
      ring
    rw [hf, hf, this, Int.fract_add_intCast, pow_zero, one_mul]
  have hshift : ∑ h ∈ Finset.range L, f (h + 1) = ∑ h ∈ Finset.range L, f h := by
    have h1 := Finset.sum_range_succ' f L
    have h2 := Finset.sum_range_succ f L
    linarith
  have h1 := sum_fract_pow_mul_div hp hL (p * a)
  have h2 := sum_fract_pow_mul_div hp hL a
  have e : ∀ h ∈ Finset.range L,
      Int.fract ((p : ℚ) ^ h * (((p * a : ℤ) : ℚ) / ((p : ℚ) ^ L - 1))) = f (h + 1) := by
    intro h _
    rw [hf, Int.cast_mul, Int.cast_natCast, pow_succ, mul_div_assoc, mul_assoc]
  rw [Finset.sum_congr rfl e, hshift, Finset.sum_congr rfl fun h _ ↦ hf h] at h1
  have := h1.symm.trans h2
  rw [div_left_inj₀ hp1] at this
  exact_mod_cast this

/-- **Complement formula**: `s_p([a]_M) + s_p([-a]_M) = L (p - 1)` if `M = p ^ L - 1` does not
divide `a`. -/
theorem residueDigitSum_add_neg (hp : 1 < p) (hL : L ≠ 0) {a : ℤ} (ha : ¬ ((p : ℤ) ^ L - 1) ∣ a) :
    residueDigitSum p L a + residueDigitSum p L (-a) = L * (p - 1) := by
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.ne')
  have hMq : (p : ℚ) ^ L - 1 ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast (Nat.one_lt_pow hL hp).ne')
  have hco : IsCoprime ((p : ℤ) ^ L - 1) p := by
    refine ⟨-1, (p : ℤ) ^ (L - 1), ?_⟩
    rw [pow_sub_one_mul hL]
    ring
  have hne : ∀ h, Int.fract ((p : ℚ) ^ h * (a / ((p : ℚ) ^ L - 1))) ≠ 0 := by
    intro h h0
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.1 h0
    refine ha (IsCoprime.dvd_of_dvd_mul_left (hco.pow_right (n := h)) ⟨z, ?_⟩)
    rw [eq_comm, ← mul_div_assoc, div_eq_iff hMq] at hz
    rw [mul_comm _ z]
    exact_mod_cast hz
  have hterm : ∀ h ∈ Finset.range L,
      Int.fract ((p : ℚ) ^ h * (a / ((p : ℚ) ^ L - 1))) +
        Int.fract ((p : ℚ) ^ h * (((-a : ℤ) : ℚ) / ((p : ℚ) ^ L - 1))) = 1 := by
    intro h _
    rw [Int.cast_neg, neg_div, mul_neg, Int.fract_neg (hne h), add_sub_cancel]
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, sum_fract_pow_mul_div hp hL, sum_fract_pow_mul_div hp hL,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← add_div, div_eq_iff hp1] at hsum
  have : ((residueDigitSum p L a + residueDigitSum p L (-a) : ℕ) : ℚ) =
      ((L * (p - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_add, hsum, Nat.cast_mul, Nat.cast_sub hp.le, Nat.cast_one]
  exact_mod_cast this

/-- `s_p([a]_M) ≡ a` modulo `p - 1`. -/
theorem residueDigitSum_modEq (hp : 1 < p) (hL : L ≠ 0) (a : ℤ) :
    (residueDigitSum p L a : ℤ) ≡ a [ZMOD (p : ℤ) - 1] := by
  have hM := pow_sub_one_pos hp hL
  have hr0 : (((a % ((p ^ L - 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ) = a % ((p ^ L - 1 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have h1 : (1 : ℤ) ≡ p [ZMOD (p : ℤ) - 1] := Int.modEq_iff_dvd.2 dvd_rfl
  have h2 : ∀ n : ℕ, ((p.digits n).sum : ℤ) ≡ n [ZMOD (p : ℤ) - 1] := by
    intro n
    have h3 : ∀ l : List ℕ, ((l.sum : ℕ) : ℤ) ≡ (Nat.ofDigits p l : ℕ) [ZMOD (p : ℤ) - 1] := by
      intro l
      induction l with
      | nil => simp [Nat.ofDigits]
      | cons d l ih =>
        rw [List.sum_cons, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
        refine Int.ModEq.add_left _ (ih.trans ?_)
        simpa using h1.mul_right ((Nat.ofDigits p l : ℕ) : ℤ)
    simpa [Nat.ofDigits_digits] using h3 (p.digits n)
  refine (h2 _).trans ?_
  rw [hr0, cast_pow_sub_one hp]
  refine Int.ModEq.of_dvd ?_ (Int.mod_modEq a ((p : ℤ) ^ L - 1))
  simpa using sub_dvd_pow_sub_pow (p : ℤ) 1 L

end LocalConstants
