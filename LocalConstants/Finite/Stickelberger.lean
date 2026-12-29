module

public import LocalConstants.Finite.Digits
public import LocalConstants.Finite.GaussSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Multiplicity

/-!
# The Teichmüller character and the choices in Stickelberger's theorem

Let `K` be a finite field with `q = p ^ L` elements and `M = q - 1`. Stickelberger's theorem
concerns the Gauss sums of `K` in the ring of integers of `ℚ(ζ_{pM})`, at a prime `𝔓` above `p`. The
structure `LocalConstants.StickelbergerData p K E` fixes the choices it needs in the ring of
integers `𝓞 E` of a field `E`: the prime `𝔓`, the identification of `K` with a subfield of the
residue field `𝓞 E ⧸ 𝔓`, the Teichmüller character `ω` with `ω(x) ≡ x` modulo `𝔓`, and a primitive
`p`-th root of unity `ζ`.

The valuation `S.val` is normalized by `v_𝔓(p) = 1`.

This file states the facts that do not depend on Stickelberger's theorem. The theorem itself is an
assumption package; see `LocalConstants.Packages.Stickelberger`.

## References

* L. C. Washington, *Introduction to cyclotomic fields*, Section 6.2.
-/

@[expose] public section

open NumberField

namespace LocalConstants

/-- The choices in Stickelberger's theorem for a finite field `K` of characteristic `p`, in the ring
of integers `𝓞 E` of a field `E` (in the applications `E = ℚ(ζ_{p(|K| - 1)})`). -/
structure StickelbergerData (p : ℕ) (K : Type*) [Field K] (E : Type*) [Field E] where
  /-- A prime ideal `𝔓` of `𝓞 E`. -/
  𝔓 : Ideal (𝓞 E)
  /-- `𝔓` is prime. -/
  isPrime : 𝔓.IsPrime
  /-- `𝔓` lies above `p`. -/
  natCast_mem : (p : 𝓞 E) ∈ 𝔓
  /-- The identification of `K` with a subfield of the residue field at `𝔓`. -/
  residueMap : K →+* 𝓞 E ⧸ 𝔓
  /-- The Teichmüller character `ω` of `K`. -/
  ω : MulChar K (𝓞 E)
  /-- `ω(x) ≡ x` modulo `𝔓`. -/
  mk_ω : ∀ x : K, Ideal.Quotient.mk 𝔓 (ω x) = residueMap x
  /-- A `p`-th root of unity `ζ`. -/
  ζ : 𝓞 E
  /-- `ζ` is a primitive `p`-th root of unity. -/
  isPrimitiveRoot_ζ : IsPrimitiveRoot ζ p

namespace StickelbergerData

section Defs

variable {p : ℕ} {K : Type*} [Field K] {E : Type*} [Field E] (S : StickelbergerData p K E)

/-- The canonical additive character `ψ₀(x) = ζ ^ Tr_{k/𝔽_p}(x)` of a field `k` of characteristic
`p`, for the chosen root of unity `ζ`. -/
noncomputable def addChar [NeZero p] (k : Type*) [Field k] [Algebra (ZMod p) k] :
    AddChar k (𝓞 E) :=
  AddChar.traceChar k S.isPrimitiveRoot_ζ

/-- The valuation `v_𝔓` normalized by `v_𝔓(p) = 1`: the exponent of `𝔓` in the ideal `(x)` divided
by the exponent of `𝔓` in `(p)`. It is meaningful for `x ≠ 0` when `E` is a number field (`val 0`
is a junk value). -/
noncomputable def val (x : 𝓞 E) : ℚ :=
  (multiplicity S.𝔓 (Ideal.span {x}) : ℚ) / multiplicity S.𝔓 (Ideal.span {(p : 𝓞 E)})

end Defs

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {E : Type*} [Field E]

private lemma span_natCast_ne_bot [NumberField E] : Ideal.span {(p : 𝓞 E)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
  exact (Fact.out : p.Prime).ne_zero

private lemma 𝔓_ne_bot [NumberField E] (S : StickelbergerData p K E) : S.𝔓 ≠ ⊥ :=
  ne_bot_of_le_ne_bot span_natCast_ne_bot
    ((Ideal.span_singleton_le_iff_mem _).2 S.natCast_mem)

/-- The exponent of `𝔓` in `(p)` is nonzero. -/
lemma multiplicity_natCast_ne_zero [NumberField E] (S : StickelbergerData p K E) :
    multiplicity S.𝔓 (Ideal.span {(p : 𝓞 E)}) ≠ 0 := by
  have hfin : FiniteMultiplicity S.𝔓 (Ideal.span {(p : 𝓞 E)}) :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime S.𝔓_ne_bot S.isPrime)
      span_natCast_ne_bot
  rw [Ne, multiplicity_eq_zero hfin, not_not, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact S.natCast_mem

/-- `val` is normalized: `v_𝔓(p) = 1`. -/
theorem val_natCast_self [NumberField E] (S : StickelbergerData p K E) :
    S.val (p : 𝓞 E) = 1 :=
  div_self (Nat.cast_ne_zero.2 S.multiplicity_natCast_ne_zero)

omit [Fact p.Prime] in
/-- The Teichmüller character preserves the orders of elements. -/
private lemma orderOf_ω_apply (S : StickelbergerData p K E) (g : Kˣ) :
    orderOf (S.ω (g : K)) = orderOf g := by
  have := S.isPrime
  refine orderOf_eq_orderOf_iff.2 fun n ↦ ⟨fun h ↦ Units.ext ?_, fun h ↦ ?_⟩
  · refine S.residueMap.injective ?_
    rw [Units.val_pow_eq_pow_val, map_pow, ← S.mk_ω, ← map_pow, h, Units.val_one, map_one,
      map_one]
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, map_one]

omit [Fact p.Prime] in
private lemma orderOf_ω_of_generator [Finite K] (S : StickelbergerData p K E) {g : Kˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : orderOf S.ω = orderOf g := by
  rw [← orderOf_ω_apply S g]
  refine orderOf_eq_orderOf_iff.2 fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [MulChar.eq_iff hg, MulChar.pow_apply' _ hn, MulChar.one_apply_coe]

/-- The Teichmüller character generates the character group: every multiplicative character of `K`
is `ω ^ (-a)` for some integer `a`, which is unique modulo `|K| - 1` by `orderOf_ω`. -/
theorem exists_eq_zpow_neg [Finite K] (S : StickelbergerData p K E) (ρ : MulChar K (𝓞 E)) :
    ∃ a : ℤ, ρ = S.ω ^ (-a) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  have hprim : IsPrimitiveRoot (S.ω (g : K)) (orderOf g) :=
    orderOf_ω_apply S g ▸ IsPrimitiveRoot.orderOf _
  have hρ : ρ (g : K) ^ orderOf g = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hρ
  refine ⟨-i, (MulChar.eq_iff hg _ _).2 ?_⟩
  rw [neg_neg, zpow_natCast, MulChar.pow_apply_coe, hi]

/-- For `k` prime to `n` there is an automorphism of the ring of integers of `ℚ(ζ_n)` raising the
`n`-th roots of unity to the power `k`. -/
private lemma exists_ringEquiv_of_coprime [NumberField E] {n k : ℕ} (hn : n ≠ 0)
    [IsCyclotomicExtension {n} ℚ E] (hk : k.Coprime n) :
    ∃ σ : 𝓞 E ≃+* 𝓞 E, ∀ y : 𝓞 E, y ^ n = 1 → σ y = y ^ k := by
  have : NeZero n := ⟨hn⟩
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn)
  have hμ := IsCyclotomicExtension.zeta_spec n ℚ E
  set σ := (IsCyclotomicExtension.autEquivPow E hirr).symm (ZMod.unitOfCoprime k hk) with hσ
  have hσμ : σ (IsCyclotomicExtension.zeta n ℚ E) = IsCyclotomicExtension.zeta n ℚ E ^ k := by
    have h1 : hμ.autToPow ℚ σ = ZMod.unitOfCoprime k hk :=
      (IsCyclotomicExtension.autEquivPow E hirr).apply_symm_apply _
    rw [← hμ.autToPow_spec ℚ σ, h1, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      ← pow_eq_pow_mod k hμ.pow_eq_one]
  refine ⟨NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv, fun y hy ↦ ?_⟩
  refine RingOfIntegers.ext ?_
  have hy' : (y : E) ^ n = 1 := by
    rw [← map_pow, hy, map_one]
  obtain ⟨i, -, hi⟩ := hμ.eq_pow_of_pow_eq_one hy'
  change σ (y : E) = algebraMap (𝓞 E) E (y ^ k)
  rw [map_pow]
  change σ (y : E) = (y : E) ^ k
  rw [← hi, map_pow, hσμ, ← pow_mul, ← pow_mul, mul_comm]

variable [Fintype K]

/-- `|K| - 1` is prime to the characteristic. -/
private lemma coprime_card_sub_one [Algebra (ZMod p) K] : (Fintype.card K - 1).Coprime p := by
  have hpp : p.Prime := Fact.out
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have h1 : p ∣ Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    exact dvd_pow_self p Module.finrank_pos.ne'
  refine ((Nat.Prime.coprime_iff_not_dvd hpp).2 fun h ↦ hpp.one_lt.ne' ?_).symm
  have h2 : p ∣ Fintype.card K - 1 + 1 := by
    rwa [Nat.sub_add_cancel Fintype.card_pos]
  exact Nat.dvd_one.1 ((Nat.dvd_add_right h).1 h2)

/-- The choices exist for every prime `𝔓` above `p` of the cyclotomic field `ℚ(ζ_{pM})`, where
`M = |K| - 1`. -/
theorem exists_of_isPrime [Algebra (ZMod p) K] [NumberField E]
    [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] {𝔓 : Ideal (𝓞 E)} (h𝔓 : 𝔓.IsPrime)
    (hp : (p : 𝓞 E) ∈ 𝔓) :
    ∃ S : StickelbergerData p K E, S.𝔓 = 𝔓 := by
  classical
  have hpp : p.Prime := Fact.out
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  set M := Fintype.card K - 1 with hM
  set L := Module.finrank (ZMod p) K with hL
  have hL0 : L ≠ 0 := Module.finrank_pos.ne'
  have hcard : Fintype.card K = p ^ L := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hM0 : 0 < M := Nat.sub_pos_of_lt Fintype.one_lt_card
  have : NeZero (p * M) := ⟨Nat.mul_ne_zero hpp.ne_zero hM0.ne'⟩
  have hMp : ¬ p ∣ M := fun h ↦ by
    have h1 : p ∣ M + 1 := by
      rw [show M + 1 = p ^ L by omega]
      exact dvd_pow_self p hL0
    exact hpp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 h1))
  have hμ := IsCyclotomicExtension.zeta_spec (p * M) ℚ E
  have hη := hμ.toInteger_isPrimitiveRoot
  have hζ : IsPrimitiveRoot (hμ.toInteger ^ M) p := hη.pow (NeZero.pos _) (mul_comm p M)
  have hξ0 : IsPrimitiveRoot (hμ.toInteger ^ p) M := hη.pow (NeZero.pos _) rfl
  have h𝔓0 : 𝔓 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot, Nat.cast_eq_zero] at hp
    exact hpp.ne_zero hp
  have : 𝔓.IsMaximal := h𝔓.isMaximal h𝔓0
  let : Field (𝓞 E ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have : Finite (𝓞 E ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 h𝔓0
  have : CharP (𝓞 E ⧸ 𝔓) p := (CharP.charP_iff_prime_eq_zero hpp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    exact hp)
  let : Algebra (ZMod p) (𝓞 E ⧸ 𝔓) := ZMod.algebra _ p
  set ξ0 := hμ.toInteger ^ p with hξ0def
  set ξ := Ideal.Quotient.mk 𝔓 ξ0 with hξdef
  -- roots of unity of order prime to `p` stay distinct in the residue field
  have hξ : IsPrimitiveRoot ξ M := by
    refine IsPrimitiveRoot.mk_of_lt ξ hM0 (by rw [← map_pow, hξ0.pow_eq_one, map_one])
      fun i hi0 hiM h ↦ hMp ?_
    obtain ⟨n, hn⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    have hmem : ((n : 𝓞 E) + 1) ∈ 𝔓 := by
      rw [← IsPrimitiveRoot.prod_one_sub_pow_eq_order (hn ▸ hξ0)]
      refine 𝔓.mem_of_dvd (Finset.dvd_prod_of_mem (fun k ↦ 1 - ξ0 ^ (k + 1))
        (Finset.mem_range.2 (show i - 1 < n by omega))) ?_
      rw [show i - 1 + 1 = i by omega, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one,
        map_pow, ← hξdef, h, sub_self]
    rw [← CharP.cast_eq_zero_iff (𝓞 E ⧸ 𝔓) p, hn,
      ← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_add_one]
    exact hmem
  -- embed `K` into the residue field
  have : Module.Finite (ZMod p) (𝓞 E ⧸ 𝔓) := Module.Finite.of_finite
  have := Fintype.ofFinite (𝓞 E ⧸ 𝔓)
  have hdvd : L ∣ Module.finrank (ZMod p) (𝓞 E ⧸ 𝔓) := by
    set f := Module.finrank (ZMod p) (𝓞 E ⧸ 𝔓) with hf
    have hcardF : Fintype.card (𝓞 E ⧸ 𝔓) = p ^ f := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have hξ0' : ξ ≠ 0 := hξ.ne_zero hM0.ne'
    have h1 : M ∣ p ^ f - 1 := by
      refine hξ.dvd_of_pow_eq_one _ ?_
      rw [← hcardF, FiniteField.pow_card_sub_one_eq_one ξ hξ0']
    have h2 : p ^ Nat.gcd L f - 1 = p ^ L - 1 := by
      rw [← Nat.pow_sub_one_gcd_pow_sub_one, ← hcard, ← hM]
      exact Nat.gcd_eq_left h1
    have h3 : Nat.gcd L f = L := by
      have h4 := Nat.one_le_pow (Nat.gcd L f) p hpp.pos
      have h5 := Nat.one_le_pow L p hpp.pos
      exact Nat.pow_right_injective hpp.two_le (show p ^ Nat.gcd L f = p ^ L by omega)
    exact h3 ▸ Nat.gcd_dvd_right L f
  obtain ⟨r⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K)
    (L := 𝓞 E ⧸ 𝔓) hdvd
  -- the Teichmüller character
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcardu : Fintype.card Kˣ = M := by rw [Fintype.card_units]
  have : NeZero M := ⟨hM0.ne'⟩
  obtain ⟨j, -, hj⟩ := hξ.eq_pow_of_pow_eq_one (ξ := r g) (by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hcardu, pow_card_eq_one, Units.val_one,
      map_one])
  have hunit : IsUnit (ξ0 ^ j) := (hξ0.isUnit hM0.ne').pow j
  have hroot : hunit.unit ∈ rootsOfUnity (Fintype.card Kˣ) (𝓞 E) := by
    rw [mem_rootsOfUnity]
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hcardu, ← pow_mul, mul_comm, pow_mul,
      hξ0.pow_eq_one, one_pow, Units.val_one]
  set ω : MulChar K (𝓞 E) := MulChar.ofRootOfUnity hroot hg with hω
  have hωg : ω (g : K) = ξ0 ^ j := by
    rw [hω, MulChar.ofRootOfUnity_spec, IsUnit.unit_spec]
  have hmk : ∀ x : K, Ideal.Quotient.mk 𝔓 (ω x) = r x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [MulChar.map_zero, map_zero, map_zero]
    obtain ⟨n, hn⟩ := (IsOfFinOrder.mem_powers_iff_mem_zpowers (isOfFinOrder_of_finite g)).2
      (hg (Units.mk0 x hx))
    have hxg : x = (g : K) ^ n := by
      rw [← Units.val_pow_eq_pow_val]
      exact (congrArg Units.val hn).symm
    rw [hxg, map_pow, map_pow, map_pow, hωg, map_pow, ← hξdef, hj]
  exact ⟨⟨𝔓, h𝔓, hp, r.toRingHom, ω, hmk, _, hζ⟩, rfl⟩

section

variable (S : StickelbergerData p K E)

/-- The Teichmüller character has order `|K| - 1`. -/
theorem orderOf_ω : orderOf S.ω = Fintype.card K - 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  rw [orderOf_ω_of_generator S hg, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
    Nat.card_eq_fintype_card]

variable [Algebra (ZMod p) K] [NumberField E]
  [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E]

/-- For `u` prime to `M = |K| - 1` there is an automorphism `σ_u` of `ℤ[ζ_{pM}]` which fixes `ζ_p`
and raises the values of `ω` to the power `u`. -/
theorem exists_ringEquiv_pow {u : ℕ} (hu : u.Coprime (Fintype.card K - 1)) :
    ∃ σ : 𝓞 E ≃+* 𝓞 E, σ S.ζ = S.ζ ∧ ∀ x : Kˣ, σ (S.ω x) = S.ω x ^ u := by
  classical
  have hpp : p.Prime := Fact.out
  have hMp := coprime_card_sub_one (p := p) (K := K)
  have hM0 : Fintype.card K - 1 ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hMp u 1
  have hk : k.Coprime (p * (Fintype.card K - 1)) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · have := hk2.gcd_eq
      rwa [Nat.gcd_one_left] at this
    · exact hk1.gcd_eq.trans hu
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_of_coprime (E := E)
    (Nat.mul_ne_zero hpp.ne_zero hM0) hk
  refine ⟨σ, ?_, fun x ↦ ?_⟩
  · have hζ := S.isPrimitiveRoot_ζ.pow_eq_one
    rw [hσ _ (by rw [pow_mul, hζ, one_pow]), pow_eq_pow_mod k hζ, hk2,
      ← pow_eq_pow_mod 1 hζ, pow_one]
  · have hω : S.ω (x : K) ^ (Fintype.card K - 1) = 1 := by
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one _ x.ne_zero, map_one]
    rw [hσ _ (by rw [mul_comm, pow_mul, hω, one_pow]), pow_eq_pow_mod k hω, hk1,
      ← pow_eq_pow_mod u hω]

/-- The automorphisms fixing `ζ_p` act transitively on the primes of `ℚ(ζ_{pM})` above `p`: each of
them is `σ⁻¹(𝔓)` for such a `σ`. -/
theorem exists_eq_comap {𝔮 : Ideal (𝓞 E)} (h𝔮 : 𝔮.IsPrime) (hp : (p : 𝓞 E) ∈ 𝔮) :
    ∃ σ : 𝓞 E ≃+* 𝓞 E, σ S.ζ = S.ζ ∧ 𝔮 = S.𝔓.comap σ := by
  classical
  have hpp : p.Prime := Fact.out
  have hMp := coprime_card_sub_one (p := p) (K := K)
  set M := Fintype.card K - 1 with hM
  have hM0 : M ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have hn : p * M ≠ 0 := Nat.mul_ne_zero hpp.ne_zero hM0
  have : NeZero (p * M) := ⟨hn⟩
  have := S.isPrime
  -- some automorphism carries `𝔮` to `𝔓`
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {p * M} ℚ E
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime p
  have hlies : ∀ P : Ideal (𝓞 E), P.IsPrime → (p : 𝓞 E) ∈ P →
      P.LiesOver (Ideal.span {(p : ℤ)}) := by
    intro P hP hmem
    refine ⟨this.eq_of_le (Ideal.IsPrime.under ℤ P).ne_top ?_⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact hmem
  have := hlies S.𝔓 S.isPrime S.natCast_mem
  have := hlies 𝔮 h𝔮 hp
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) S.𝔓 𝔮
    (E ≃ₐ[ℚ] E)
  set θ : 𝓞 E ≃+* 𝓞 E := (MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) τ).symm with hθ
  have h𝔮θ : 𝔮 = S.𝔓.comap θ := by
    rw [← hτ, hθ]
    exact Ideal.map_comap_of_equiv (MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) τ)
  -- correct the action on `ζ` by an automorphism which preserves `𝔓`
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hθζ : IsPrimitiveRoot (θ S.ζ) p := S.isPrimitiveRoot_ζ.map_of_injective θ.injective
  obtain ⟨t, -, ht⟩ := S.isPrimitiveRoot_ζ.eq_pow_of_pow_eq_one hθζ.pow_eq_one
  have htp : t.Coprime p := by
    rw [← S.isPrimitiveRoot_ζ.pow_iff_coprime hpp.pos, ht]
    exact hθζ
  obtain ⟨t', ht'⟩ : ∃ t', t * t' ≡ 1 [MOD p] := by
    refine ⟨((t : ZMod p)⁻¹).val, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one,
      ZMod.coe_mul_inv_eq_one t htp]
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hMp 1 t'
  have hk : k.Coprime (p * M) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · have h1 : (t * t').gcd p = 1 := ht'.gcd_eq.trans (Nat.gcd_one_left p)
      have h2 : t'.Coprime p := Nat.Coprime.coprime_mul_left h1
      exact hk2.gcd_eq.trans h2
    · have h := hk1.gcd_eq
      rwa [Nat.gcd_one_left] at h
  obtain ⟨ρ, hρ⟩ := exists_ringEquiv_of_coprime (E := E) hn hk
  -- `ρ` acts trivially on the residue field at `𝔓`
  have hres : (Ideal.Quotient.mk S.𝔓).comp (ρ : 𝓞 E →+* 𝓞 E) = Ideal.Quotient.mk S.𝔓 := by
    have hμ := IsCyclotomicExtension.zeta_spec (p * M) ℚ E
    have hη := hμ.toInteger_isPrimitiveRoot
    have : CharP (𝓞 E ⧸ S.𝔓) p := (CharP.charP_iff_prime_eq_zero hpp).2 (by
      rw [← map_natCast (Ideal.Quotient.mk S.𝔓), Ideal.Quotient.eq_zero_iff_mem]
      exact S.natCast_mem)
    have hηM : Ideal.Quotient.mk S.𝔓 hμ.toInteger ^ M = 1 := by
      refine sub_eq_zero.1 (pow_eq_zero_iff hpp.ne_zero |>.1 ?_)
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm M p, ← map_pow, hη.pow_eq_one, map_one,
        sub_self]
    have hgen : Ideal.Quotient.mk S.𝔓 (ρ hμ.toInteger) =
        Ideal.Quotient.mk S.𝔓 hμ.toInteger := by
      rw [hρ _ hη.pow_eq_one, map_pow, pow_eq_pow_mod k hηM, hk1, ← pow_eq_pow_mod 1 hηM,
        pow_one]
    have h : ((Ideal.Quotient.mk S.𝔓).comp (ρ : 𝓞 E →+* 𝓞 E)).toIntAlgHom =
        (Ideal.Quotient.mk S.𝔓).toIntAlgHom := by
      refine hμ.integralPowerBasis.algHom_ext ?_
      rw [hμ.integralPowerBasis_gen]
      exact hgen
    exact RingHom.ext fun x ↦ DFunLike.congr_fun h x
  have h𝔓ρ : S.𝔓.comap ρ = S.𝔓 := by
    ext x
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hres x))
  refine ⟨θ.trans ρ, ?_, ?_⟩
  · have hζ := S.isPrimitiveRoot_ζ.pow_eq_one
    have htk : t * k ≡ 1 [MOD p] := (Nat.ModEq.mul_left t hk2).trans ht'
    rw [RingEquiv.trans_apply, ← ht, map_pow, hρ _ (by rw [pow_mul, hζ, one_pow]), ← pow_mul,
      mul_comm, pow_eq_pow_mod (t * k) hζ, htk, ← pow_eq_pow_mod 1 hζ, pow_one]
  · conv_lhs => rw [h𝔮θ, ← h𝔓ρ]
    rfl

/-- Principal ideals supported above `p` are determined by valuations: if `x` and `y` divide powers
of `p`, then `(x) = (y)` if and only if `v_𝔓(σ x) = v_𝔓(σ y)` for every automorphism `σ` fixing
`ζ_p`. -/
theorem span_singleton_eq_iff_val {x y : 𝓞 E} {m : ℕ} (hx : x ∣ (p : 𝓞 E) ^ m)
    (hy : y ∣ (p : 𝓞 E) ^ m) :
    Ideal.span {x} = Ideal.span {y} ↔
      ∀ σ : 𝓞 E ≃+* 𝓞 E, σ S.ζ = S.ζ → S.val (σ x) = S.val (σ y) := by
  classical
  have hp0 : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hspan : ∀ (σ : 𝓞 E ≃+* 𝓞 E) (z : 𝓞 E),
      Ideal.map σ (Ideal.span {z}) = Ideal.span {σ z} := fun σ z ↦ by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  constructor
  · intro h σ _
    rw [val, val, ← hspan, ← hspan, h]
  intro h
  have hne : ∀ z : 𝓞 E, z ∣ (p : 𝓞 E) ^ m → Ideal.span {z} ≠ ⊥ := fun z hz h0 ↦ by
    rw [Ideal.span_singleton_eq_bot] at h0
    rw [h0, zero_dvd_iff] at hz
    exact pow_ne_zero m hp0 hz
  have hmem : ∀ (𝔮 : Ideal (𝓞 E)), 𝔮.IsPrime → ∀ z : 𝓞 E, z ∣ (p : 𝓞 E) ^ m →
      𝔮 ∣ Ideal.span {z} → (p : 𝓞 E) ∈ 𝔮 := by
    intro 𝔮 h𝔮 z hz hdvd
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
    exact h𝔮.mem_of_pow_mem m (𝔮.mem_of_dvd hz hdvd)
  have hmult : ∀ 𝔮 : Ideal (𝓞 E), Prime 𝔮 →
      multiplicity 𝔮 (Ideal.span {x}) = multiplicity 𝔮 (Ideal.span {y}) := by
    intro 𝔮 h𝔮
    have h𝔮p : 𝔮.IsPrime := Ideal.isPrime_of_prime h𝔮
    by_cases hp𝔮 : (p : 𝓞 E) ∈ 𝔮
    · obtain ⟨σ, hσ, rfl⟩ := S.exists_eq_comap h𝔮p hp𝔮
      have key : ∀ z : 𝓞 E, multiplicity (S.𝔓.comap σ) (Ideal.span {z}) =
          multiplicity S.𝔓 (Ideal.span {σ z}) := fun z ↦ by
        refine multiplicity_eq_of_emultiplicity_eq
          (emultiplicity_eq_emultiplicity_iff.2 fun n ↦ ?_)
        have hpow : (S.𝔓.comap (σ : 𝓞 E →+* 𝓞 E)) ^ n =
            (S.𝔓 ^ n).comap (σ : 𝓞 E →+* 𝓞 E) := by
          rw [← Ideal.map_symm, ← Ideal.map_symm, Ideal.map_pow]
        rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
          Ideal.span_singleton_le_iff_mem, hpow, Ideal.mem_comap]
        rfl
      have h1 := h σ hσ
      rw [val, val, div_left_inj₀ (Nat.cast_ne_zero.2 S.multiplicity_natCast_ne_zero),
        Nat.cast_inj] at h1
      rw [key, key, h1]
    · rw [multiplicity_eq_zero_of_not_dvd fun hd ↦ hp𝔮 (hmem 𝔮 h𝔮p x hx hd),
        multiplicity_eq_zero_of_not_dvd fun hd ↦ hp𝔮 (hmem 𝔮 h𝔮p y hy hd)]
  open UniqueFactorizationMonoid in
  refine associated_iff_eq.1 ((associated_iff_normalizedFactors_eq_normalizedFactors
    (hne x hx) (hne y hy)).2 (Multiset.ext.2 fun 𝔮 ↦ ?_))
  by_cases h𝔮 : Prime 𝔮
  · have key : ∀ z : 𝓞 E, Ideal.span {z} ≠ ⊥ → (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {z})).count 𝔮 = multiplicity 𝔮 (Ideal.span {z}) := fun z hz ↦ by
      rw [multiplicity_eq_of_emultiplicity_eq_some
        (UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors h𝔮.irreducible hz),
        normalize_eq]
    rw [key x (hne x hx), key y (hne y hy), hmult 𝔮 h𝔮]
  · rw [Multiset.count_eq_zero_of_notMem fun hm ↦
        h𝔮 (UniqueFactorizationMonoid.prime_of_normalized_factor _ hm),
      Multiset.count_eq_zero_of_notMem fun hm ↦
        h𝔮 (UniqueFactorizationMonoid.prime_of_normalized_factor _ hm)]

end

end StickelbergerData

end LocalConstants
