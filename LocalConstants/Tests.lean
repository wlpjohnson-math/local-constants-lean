import LocalConstants.Finite.Digits
import LocalConstants.Finite.GaussSum
import LocalConstants.Finite.Stickelberger
import LocalConstants.Finite.Bernoulli
import LocalConstants.Finite.UnitGroupFourier
import LocalConstants.Local.Kummer
import LocalConstants.Local.TateConstant

/-!
# Sanity tests

Small cases and evaluations that check the definitions of this library. The tests of the finite part
depend on no open theorem. The tests of the local part that use a theorem whose proof is still open
say so in their docstring.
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

/-! ### Local fields: unit filtration and normalized valuation -/

section Local

open ValuativeRel

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem addValuation_three : Padic.addValuation (3 : ℚ_[3]) = ((1 : ℤ) : WithTop ℤ) := by
  rw [Padic.addValuation.apply (by norm_num)]
  exact congrArg _ (Padic.valuation_p (p := 3))

/-- In `ℚ_3`, `4 = 1 + 3` lies in `U^1`. -/
theorem four_mem_unitFiltration_one :
    Units.mk0 (4 : ℚ_[3]) (by norm_num) ∈ unitFiltration Padic.addValuation 1 := by
  rw [mem_unitFiltration_of_pos one_pos, Units.val_mk0, show (4 : ℚ_[3]) - 1 = 3 by norm_num,
    addValuation_three]
  rfl

/-- In `ℚ_3`, `4 = 1 + 3` does not lie in `U^2`. -/
theorem four_notMem_unitFiltration_two :
    Units.mk0 (4 : ℚ_[3]) (by norm_num) ∉ unitFiltration Padic.addValuation 2 := by
  rw [mem_unitFiltration_of_pos two_pos, Units.val_mk0, show (4 : ℚ_[3]) - 1 = 3 by norm_num,
    addValuation_three, WithTop.coe_le_coe]
  norm_num

/-- In `ℚ_3`, `3` is not in `U^0 = 𝒪^×`. -/
theorem three_notMem_unitFiltration_zero :
    Units.mk0 (3 : ℚ_[3]) (by norm_num) ∉ unitFiltration Padic.addValuation 0 := by
  rw [mem_unitFiltration_zero, Units.val_mk0, addValuation_three, ← WithTop.coe_zero,
    WithTop.coe_inj]
  norm_num

/-- `1/3 ∈ 𝔭^(-1)` in `ℚ_3`: the fractional ideals are indexed by `ℤ`. -/
theorem inv_three_mem_primeZPow : (3 : ℚ_[3])⁻¹ ∈ primeZPow Padic.addValuation (-1) := by
  have h : (3 : ℚ_[3])⁻¹ ≠ 0 := by norm_num
  rw [mem_primeZPow, Padic.addValuation.apply h, Padic.valuation_inv, WithTop.coe_le_coe]
  exact (congrArg Neg.neg (Padic.valuation_p (p := 3))).ge

/-- On `ℚ_p` the normalized valuation is Mathlib's `Padic.addValuation`. (Uses
`eq_normalizedValuation`.) -/
theorem normalizedValuation_padic (p : ℕ) [Fact p.Prime] :
    𝓋[ℚ_[p]] = Padic.addValuation := by
  refine (eq_normalizedValuation (fun x ↦ ?_) ⟨(p : ℚ_[p]), ?_⟩).symm
  · have h := (Padic.norm_lt_norm_iff_mulValuation_lt (x := 1) (y := x)).not
    rw [map_one, norm_one, not_lt, not_lt] at h
    rw [Valuation.mem_integer_iff,
      (isEquiv (valuation ℚ_[p]) (Padic.mulValuation (p := p))).le_one_iff_le_one, ← h,
      Padic.norm_le_one_iff_val_nonneg]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Padic.addValuation.apply hx]
      exact WithTop.coe_le_coe
  · rw [Padic.addValuation.apply (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    exact congrArg _ Padic.valuation_p

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- `K/K` is tame, with `e = 1`. (Uses `normalizedValuation_algebraMap`.) -/
theorem ramificationIdx_self [ValuativeExtension K K] : ramificationIdx K K = 1 := by
  obtain ⟨x, hx⟩ := exists_normalizedValuation_eq K 1
  have h := normalizedValuation_algebraMap K (x : K)
  rw [Algebra.algebraMap_self, RingHom.id_apply, hx, ← WithTop.coe_nsmul, WithTop.coe_inj] at h
  simpa using h.symm

/-! ### Characters of local fields -/

/-- `⌈a/2⌉` is `(a + 1) / 2` and `⌊a/2⌋` is `a / 2`, in `ℕ`. -/
theorem ceil_half (a : ℕ) : ⌈(a : ℚ) / 2⌉₊ = (a + 1) / 2 := by
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ two_pos]
    exact_mod_cast (by omega : a ≤ (a + 1) / 2 * 2)
  · have h : a ≤ ⌈(a : ℚ) / 2⌉₊ * 2 := by
      have := Nat.le_ceil ((a : ℚ) / 2)
      rw [div_le_iff₀ two_pos] at this
      exact_mod_cast this
    omega

/-- The trivial character is smooth, with `a = 0` and `d = 0`. -/
theorem conductorExponent_one : IsSmooth (1 : Kˣ →* ℂˣ) ∧
    conductorExponent (1 : Kˣ →* ℂˣ) = 0 ∧ depth (1 : Kˣ →* ℂˣ) = 0 := by
  have h : conductorExponent (1 : Kˣ →* ℂˣ) = 0 := Nat.sInf_eq_zero.2 (Or.inl fun _ _ ↦ rfl)
  exact ⟨⟨0, fun _ _ ↦ rfl⟩, h, by rw [depth, h]⟩

/-- The trivial additive character has no level. -/
theorem not_hasLevel_one (l : ℤ) : ¬ HasLevel (1 : AddChar K ℂ) l :=
  fun ⟨_, _, _, h⟩ ↦ h (one_apply _)

/-- A sum over the trivial quotient `U^m/U^m` has one term. -/
theorem unitQuotientSum_self (m : ℕ) (f : Kˣ → ℂ) (z : ℂ) (hf : ∀ u ∈ 𝒰[K] m, f u = z) :
    unitQuotientSum K m m f = z := by
  have : Subsingleton (𝒰[K] m ⧸ (𝒰[K] m).subgroupOf (𝒰[K] m)) := by
    rw [Subgroup.subgroupOf_self]
    exact QuotientGroup.subsingleton_quotient_top
  rw [unitQuotientSum, finsum_eq_single _ ((1 : 𝒰[K] m) : 𝒰[K] m ⧸ _)
    fun x hx ↦ absurd (Subsingleton.elim _ _) hx]
  exact hf _ (Subtype.property _)

/-- `ε(1, 1/2, ψ) = 1`, from the definition. (Uses `HasLevel.level_eq` and
`exists_normalizedValuation_eq`.) -/
theorem tateEpsilon_one {ψ : AddChar K ℂ} {l : ℤ} (hψ : HasLevel ψ l) :
    tateEpsilon (1 : Kˣ →* ℂˣ) ψ = 1 := by
  have h := Classical.epsilon_spec (exists_normalizedValuation_eq K l)
  rw [tateEpsilon, tateGaussSum, conductorExponent_one.2.1, hψ.level_eq,
    unitQuotientSum_self 0 _ 1]
  · simp
  · intro u hu
    have h1 : ψ ((Classical.epsilon (fun c : Kˣ ↦ 𝓋[K] (c : K) = l) * u : Kˣ) : K) = 1 := by
      refine hψ.1 _ ?_
      rw [mem_primeZPow, Units.val_mul, AddValuation.map_mul, h, hu.1, add_zero]
    simpa using h1

/-- The parameters of Construction 3.1 of the depth-bounded paper: `a(ξ) = W + 1` and `a(μ) = 2`
satisfy the hypotheses of Deligne's formula exactly when `W ≥ 3`. -/
theorem two_le_half_iff (W : ℕ) : 2 ≤ (W + 1) / 2 ↔ 3 ≤ W := by
  omega

end Local

end LocalConstantsTests
