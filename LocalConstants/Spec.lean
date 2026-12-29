import LocalConstants.Finite.Digits
import LocalConstants.Finite.GaussSum
import LocalConstants.Finite.HasseDavenport
import LocalConstants.Finite.Stickelberger
import LocalConstants.Finite.Bernoulli
import LocalConstants.Finite.UnitGroupFourier
import LocalConstants.Packages.Stickelberger
import LocalConstants.Packages.Bernoulli
import LocalConstants.Packages.HasseDavenport

/-!
# Specification

The definitions and statements submitted for approval, frozen for audit.

* Each `spec_<name>` restates a statement in full and is proved by direct reference to the project
  theorem `<name>`.
* Each definition used in a statement, including each assumption package, is pinned by a
  `#guard_msgs in #print` of its current form.
* Each theorem has a `#print axioms` guard expecting exactly the standard axioms it uses, among
  `propext`, `Classical.choice` and `Quot.sound`; the guards of a stage are enabled at that
  stage's proof gate.

This file changes only at gates: new spec theorems and definition guards at a statement gate,
uncommented axiom guards at a proof gate.

Status: the finite part (F0) is at its statement gate. Its theorems are stated and not yet proved.
-/

set_option linter.style.longLine false

open LocalConstants NumberField

/-! ## Definitions (F0) -/

/--
info: def LocalConstants.residueDigitSum : ℕ → ℕ → ℤ → ℕ :=
fun p L a ↦ (p.digits (a % ↑(p ^ L - 1)).toNat).sum
-/
#guard_msgs in
#print residueDigitSum

/--
info: def LocalConstants.traceLift.{u_1, u_2, u_3} : {k : Type u_1} →
  [inst : Field k] →
    (K : Type u_2) →
      [inst_1 : Field K] → [Algebra k K] → {R : Type u_3} → [inst_3 : CommRing R] → AddChar k R → AddChar K R :=
fun {k} [Field k] K [Field K] [Algebra k K] {R} [CommRing R] ψ ↦ ψ.compAddMonoidHom (Algebra.trace k K).toAddMonoidHom
-/
#guard_msgs in
#print traceLift

/--
info: def LocalConstants.normLift.{u_1, u_2, u_3} : {k : Type u_1} →
  [inst : Field k] →
    (K : Type u_2) →
      [inst_1 : Field K] →
        [inst_2 : Algebra k K] →
          {R : Type u_3} → [inst_3 : CommRing R] → [FiniteDimensional k K] → MulChar k R → MulChar K R :=
fun {k} [Field k] K [Field K] [Algebra k K] {R} [CommRing R] [FiniteDimensional k K] η ↦
  { toFun := fun x ↦ η ((Algebra.norm k) x), map_one' := ⋯, map_mul' := ⋯, map_nonunit' := ⋯ }
-/
#guard_msgs in
#print normLift

/--
info: def LocalConstants.traceGaussSum.{u_1, u_2, u_3} : {k : Type u_1} →
  [inst : Field k] →
    {K : Type u_2} →
      [inst_1 : Field K] →
        [Algebra k K] → {R : Type u_3} → [inst_3 : CommRing R] → [Fintype K] → AddChar k R → MulChar K R → R :=
fun {k} [Field k] {K} [Field K] [Algebra k K] {R} [CommRing R] [Fintype K] ψ ρ ↦ gaussSum ρ (traceLift K ψ)
-/
#guard_msgs in
#print traceGaussSum

/--
info: structure LocalConstants.StickelbergerData.{u_1, u_2} (p : ℕ) (K : Type u_1) [Field K] (E : Type u_2) [Field E] :
  Type (max u_1 u_2)
number of parameters: 5
fields:
  LocalConstants.StickelbergerData.𝔓 : Ideal (𝓞 E)
  LocalConstants.StickelbergerData.isPrime : self.𝔓.IsPrime
  LocalConstants.StickelbergerData.natCast_mem : ↑p ∈ self.𝔓
  LocalConstants.StickelbergerData.residueMap : K →+* 𝓞 E ⧸ self.𝔓
  LocalConstants.StickelbergerData.ω : MulChar K (𝓞 E)
  LocalConstants.StickelbergerData.mk_ω : ∀ (x : K), (Ideal.Quotient.mk self.𝔓) (self.ω x) = self.residueMap x
  LocalConstants.StickelbergerData.ζ : 𝓞 E
  LocalConstants.StickelbergerData.isPrimitiveRoot_ζ : IsPrimitiveRoot self.ζ p
constructor:
  LocalConstants.StickelbergerData.mk.{u_1, u_2} {p : ℕ} {K : Type u_1} [Field K] {E : Type u_2} [Field E]
    (𝔓 : Ideal (𝓞 E)) (isPrime : 𝔓.IsPrime) (natCast_mem : ↑p ∈ 𝔓) (residueMap : K →+* 𝓞 E ⧸ 𝔓) (ω : MulChar K (𝓞 E))
    (mk_ω : ∀ (x : K), (Ideal.Quotient.mk 𝔓) (ω x) = residueMap x) (ζ : 𝓞 E) (isPrimitiveRoot_ζ : IsPrimitiveRoot ζ p) :
    StickelbergerData p K E
-/
#guard_msgs in
#print StickelbergerData

/--
info: def LocalConstants.StickelbergerData.addChar.{u_1, u_2, u_3} : {p : ℕ} →
  {K : Type u_1} →
    [inst : Field K] →
      {E : Type u_2} →
        [inst_1 : Field E] →
          StickelbergerData p K E →
            [NeZero p] → (k : Type u_3) → [inst : Field k] → [Algebra (ZMod p) k] → AddChar k (𝓞 E) :=
fun {p} {K} [Field K] {E} [Field E] S [NeZero p] k [Field k] [Algebra (ZMod p) k] ↦ AddChar.traceChar k ⋯
-/
#guard_msgs in
#print StickelbergerData.addChar

/--
info: def LocalConstants.StickelbergerData.val.{u_1, u_2} : {p : ℕ} →
  {K : Type u_1} → [inst : Field K] → {E : Type u_2} → [inst_1 : Field E] → StickelbergerData p K E → 𝓞 E → ℚ :=
fun {p} {K} [Field K] {E} [Field E] S x ↦ ↑(multiplicity S.𝔓 (Ideal.span {x})) / ↑(multiplicity S.𝔓 (Ideal.span {↑p}))
-/
#guard_msgs in
#print StickelbergerData.val

/--
info: def LocalConstants.bernoulliOne.{u_1} : {F : Type u_1} → [inst : Field F] → {C : ℕ} → DirichletCharacter F C → F :=
fun {F} [Field F] {C} χ ↦ (↑C)⁻¹ * ∑ v ∈ Finset.Icc 1 C, χ ↑v * ↑v
-/
#guard_msgs in
#print bernoulliOne

/--
info: def LocalConstants.crtComponent.{u_1, u_2} : {ι : Type u_1} →
  [inst : Fintype ι] →
    [DecidableEq ι] →
      {m : ι → ℕ} →
        {R : Type u_2} →
          [inst_2 : CommMonoidWithZero R] →
            Pairwise (Function.onFun Nat.Coprime m) →
              DirichletCharacter R (∏ i, m i) → (i : ι) → DirichletCharacter R (m i) :=
fun {ι} [Fintype ι] [DecidableEq ι] {m} {R} [CommMonoidWithZero R] hm χ i ↦
  { toFun := fun x ↦ χ ((ZMod.prodEquivPi m hm).symm (Function.update 1 i x)), map_one' := ⋯, map_mul' := ⋯,
    map_nonunit' := ⋯ }
-/
#guard_msgs in
#print crtComponent

/--
info: def LocalConstants.unitFourierCoeff.{u_1} : {D : ℕ} →
  [NeZero D] → {R : Type u_1} → [inst : CommRing R] → ((ZMod D)ˣ → R) → DirichletCharacter R D → R :=
fun {D} [NeZero D] {R} [CommRing R] g χ ↦ ∑ v, g v * χ⁻¹ ↑v
-/
#guard_msgs in
#print unitFourierCoeff

/-! ## Assumption packages (F0) -/

/--
info: structure LocalConstants.StickelbergerFactorization.{u, v} : Prop
number of parameters: 0
fields:
  LocalConstants.StickelbergerFactorization.val_gaussSum : ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {K : Type u}
      [inst_1 : Field K] [inst_2 : Fintype K] [inst_3 : Algebra (ZMod p) K] {E : Type v} [inst_4 : Field E]
      [inst_5 : NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] (S : StickelbergerData p K E)
      (a : ℤ),
      S.val (gaussSum (S.ω ^ (-a)) (S.addChar K)) = ↑(residueDigitSum p (Module.finrank (ZMod p) K) a) / (↑p - 1)
constructor:
  LocalConstants.StickelbergerFactorization.mk.{u, v}
    (val_gaussSum :
      ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {K : Type u} [inst_1 : Field K] [inst_2 : Fintype K]
        [inst_3 : Algebra (ZMod p) K] {E : Type v} [inst_4 : Field E] [inst_5 : NumberField E]
        [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] (S : StickelbergerData p K E) (a : ℤ),
        S.val (gaussSum (S.ω ^ (-a)) (S.addChar K)) = ↑(residueDigitSum p (Module.finrank (ZMod p) K) a) / (↑p - 1)) :
    StickelbergerFactorization
-/
#guard_msgs in
#print StickelbergerFactorization

/--
info: structure LocalConstants.StickelbergerCongruence.{u, v} : Prop
number of parameters: 0
fields:
  LocalConstants.StickelbergerCongruence.prod_factorial_mul_gaussSum_add_mem : ∀ {p : ℕ} [inst : Fact (Nat.Prime p)]
      {K : Type u} [inst_1 : Field K] [inst_2 : Fintype K] [inst_3 : Algebra (ZMod p) K] {E : Type v} [inst_4 : Field E]
      [inst_5 : NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] (S : StickelbergerData p K E),
      ∀ a < Fintype.card K - 1,
        ↑(List.map Nat.factorial (p.digits a)).prod * gaussSum (S.ω ^ (-↑a)) (S.addChar K) +
            (S.ζ - 1) ^ (p.digits a).sum ∈
          S.𝔓 ^ ((p.digits a).sum + 1)
constructor:
  LocalConstants.StickelbergerCongruence.mk.{u, v}
    (prod_factorial_mul_gaussSum_add_mem :
      ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {K : Type u} [inst_1 : Field K] [inst_2 : Fintype K]
        [inst_3 : Algebra (ZMod p) K] {E : Type v} [inst_4 : Field E] [inst_5 : NumberField E]
        [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] (S : StickelbergerData p K E),
        ∀ a < Fintype.card K - 1,
          ↑(List.map Nat.factorial (p.digits a)).prod * gaussSum (S.ω ^ (-↑a)) (S.addChar K) +
              (S.ζ - 1) ^ (p.digits a).sum ∈
            S.𝔓 ^ ((p.digits a).sum + 1)) :
    StickelbergerCongruence
-/
#guard_msgs in
#print StickelbergerCongruence

/--
info: structure LocalConstants.OddBernoulliNonvanishing : Prop
number of parameters: 0
fields:
  LocalConstants.OddBernoulliNonvanishing.bernoulliOne_ne_zero : ∀ {C : ℕ} [NeZero C] (χ : DirichletCharacter ℂ C),
      χ.IsPrimitive → χ.Odd → bernoulliOne χ ≠ 0
constructor:
  LocalConstants.OddBernoulliNonvanishing.mk
    (bernoulliOne_ne_zero :
      ∀ {C : ℕ} [NeZero C] (χ : DirichletCharacter ℂ C), χ.IsPrimitive → χ.Odd → bernoulliOne χ ≠ 0) :
    OddBernoulliNonvanishing
-/
#guard_msgs in
#print OddBernoulliNonvanishing

/--
info: structure LocalConstants.HasseDavenportProduct.{u} : Prop
number of parameters: 0
fields:
  LocalConstants.HasseDavenportProduct.prod_gaussSum : ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {K : Type u}
      [inst_1 : Field K] [inst_2 : Fintype K] [inst_3 : Algebra (ZMod p) K] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
      (ρ ξ : MulChar K ℂ),
      ∏ i ∈ Finset.range (orderOf ξ), gaussSum (ρ * ξ ^ i) (AddChar.traceChar K hζ) =
        -(ρ ↑(orderOf ξ))⁻¹ ^ orderOf ξ * gaussSum (ρ ^ orderOf ξ) (AddChar.traceChar K hζ) *
          ∏ i ∈ Finset.range (orderOf ξ), gaussSum (ξ ^ i) (AddChar.traceChar K hζ)
constructor:
  LocalConstants.HasseDavenportProduct.mk.{u}
    (prod_gaussSum :
      ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {K : Type u} [inst_1 : Field K] [inst_2 : Fintype K]
        [inst_3 : Algebra (ZMod p) K] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (ρ ξ : MulChar K ℂ),
        ∏ i ∈ Finset.range (orderOf ξ), gaussSum (ρ * ξ ^ i) (AddChar.traceChar K hζ) =
          -(ρ ↑(orderOf ξ))⁻¹ ^ orderOf ξ * gaussSum (ρ ^ orderOf ξ) (AddChar.traceChar K hζ) *
            ∏ i ∈ Finset.range (orderOf ξ), gaussSum (ξ ^ i) (AddChar.traceChar K hζ)) :
    HasseDavenportProduct
-/
#guard_msgs in
#print HasseDavenportProduct

/-! ## Statements: digits and fractional parts (F0) -/

theorem spec_Nat_digit_pow_mul_mod {p L a : ℕ} (hp : 1 < p) (ha : a < p ^ L - 1) (h : ℕ) {i : ℕ}
    (hi : i < L) :
    (p ^ h * a % (p ^ L - 1)) / p ^ ((i + h) % L) % p = a / p ^ i % p :=
  Nat.digit_pow_mul_mod hp ha h hi

theorem spec_Nat_sub_one_mul_sum_pow_mul_mod {p L a : ℕ} (hp : 1 < p) (ha : a < p ^ L - 1) :
    (p - 1) * ∑ h ∈ Finset.range L, p ^ h * a % (p ^ L - 1) =
      (p.digits a).sum * (p ^ L - 1) :=
  Nat.sub_one_mul_sum_pow_mul_mod hp ha

theorem spec_Nat_sum_digits_succ_add {p : ℕ} [Fact p.Prime] (w : ℕ) :
    (p.digits (w + 1)).sum + (p - 1) * padicValNat p (w + 1) = (p.digits w).sum + 1 :=
  Nat.sum_digits_succ_add w

theorem spec_Nat_sum_digits_add_pow_mul {p f x : ℕ} (hp : 1 < p) (hx : x < p ^ f) (h : ℕ) :
    (p.digits (x + p ^ f * h)).sum = (p.digits x).sum + (p.digits h).sum :=
  Nat.sum_digits_add_pow_mul hp hx h

theorem spec_Int_sum_fract_add_div {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
    [FloorRing F] (x : F) {l : ℕ} (hl : l ≠ 0) :
    ∑ i ∈ Finset.range l, Int.fract (x + i / l) = Int.fract (l * x) + (l - 1) / 2 :=
  Int.sum_fract_add_div x hl

theorem spec_Int_sum_fract_sub_half_add_div {F : Type*} [Field F] [LinearOrder F]
    [IsOrderedRing F] [FloorRing F] (x : F) {l : ℕ} (hl : l ≠ 0) :
    ∑ i ∈ Finset.range l, (Int.fract (x + i / l) - 1 / 2) = Int.fract (l * x) - 1 / 2 :=
  Int.sum_fract_sub_half_add_div x hl

theorem spec_sum_fract_pow_mul_div {p L : ℕ} (hp : 1 < p) (hL : L ≠ 0) (a : ℤ) :
    ∑ h ∈ Finset.range L, Int.fract ((p : ℚ) ^ h * (a / ((p : ℚ) ^ L - 1))) =
      residueDigitSum p L a / ((p : ℚ) - 1) :=
  sum_fract_pow_mul_div hp hL a

theorem spec_residueDigitSum_mul_left {p L : ℕ} (hp : 1 < p) (hL : L ≠ 0) (a : ℤ) :
    residueDigitSum p L (p * a) = residueDigitSum p L a :=
  residueDigitSum_mul_left hp hL a

theorem spec_residueDigitSum_add_neg {p L : ℕ} (hp : 1 < p) (hL : L ≠ 0) {a : ℤ}
    (ha : ¬ ((p : ℤ) ^ L - 1) ∣ a) :
    residueDigitSum p L a + residueDigitSum p L (-a) = L * (p - 1) :=
  residueDigitSum_add_neg hp hL ha

theorem spec_residueDigitSum_modEq {p L : ℕ} (hp : 1 < p) (hL : L ≠ 0) (a : ℤ) :
    (residueDigitSum p L a : ℤ) ≡ a [ZMOD (p : ℤ) - 1] :=
  residueDigitSum_modEq hp hL a

/-! ## Statements: Gauss sums (F0) -/

theorem spec_normLift_normLift {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F]
    [Algebra F K] [Algebra k K] [IsScalarTower k F K] [FiniteDimensional k F]
    [FiniteDimensional F K] [FiniteDimensional k K] {R : Type*} [CommRing R] (η : MulChar k R) :
    normLift K (normLift F η) = normLift K η :=
  normLift_normLift η

theorem spec_traceGaussSum_eq_sum_units {k K : Type*} [Field k] [Field K] [Fintype K] [Algebra k K]
    {R : Type*} [CommRing R] [DecidableEq K] (ψ : AddChar k R) (ρ : MulChar K R) :
    traceGaussSum ψ ρ = ∑ x : Kˣ, ρ x * ψ (Algebra.trace k K x) :=
  traceGaussSum_eq_sum_units ψ ρ

theorem spec_traceGaussSum_traceLift {k K : Type*} [Field k] [Field K] [Fintype K] [Algebra k K]
    {R : Type*} [CommRing R] (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (ψ : AddChar k R) (ρ : MulChar K R) :
    traceGaussSum (traceLift F ψ) ρ = traceGaussSum ψ ρ :=
  traceGaussSum_traceLift F ψ ρ

theorem spec_traceGaussSum_mulShift {k K : Type*} [Field k] [Field K] [Fintype K] [Algebra k K]
    {R : Type*} [CommRing R] (ψ : AddChar k R) (ρ : MulChar K R) (c : kˣ) :
    traceGaussSum (ψ.mulShift c) ρ = ρ⁻¹ (algebraMap k K c) * traceGaussSum ψ ρ :=
  traceGaussSum_mulShift ψ ρ c

theorem spec_traceGaussSum_pow_card {k K : Type*} [Field k] [Field K] [Fintype K] [Algebra k K]
    {R : Type*} [CommRing R] (ψ : AddChar k R) (ρ : MulChar K R) :
    traceGaussSum ψ (ρ ^ Nat.card k) = traceGaussSum ψ ρ :=
  traceGaussSum_pow_card ψ ρ

theorem spec_traceGaussSum_traceChar_pow {k K : Type*} [Field k] [Field K] [Fintype K]
    [Algebra k K] {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] {ζ : R}
    (hζ : IsPrimitiveRoot ζ p) (ρ : MulChar K R) :
    traceGaussSum (AddChar.traceChar k hζ) (ρ ^ p) = traceGaussSum (AddChar.traceChar k hζ) ρ :=
  traceGaussSum_traceChar_pow hζ ρ

theorem spec_existsUnique_eq_mulShift_traceChar {k : Type*} [Field k] {R : Type*} [CommRing R]
    [Finite k] [IsDomain R] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] {ζ : R}
    (hζ : IsPrimitiveRoot ζ p) {ψ : AddChar k R} (hψ : ψ ≠ 1) :
    ∃! c : kˣ, ψ = (AddChar.traceChar k hζ).mulShift c :=
  existsUnique_eq_mulShift_traceChar hζ hψ

theorem spec_traceGaussSum_one {k K : Type*} [Field k] [Field K] [Fintype K] [Algebra k K]
    {R : Type*} [CommRing R] [IsDomain R] {ψ : AddChar k R} (hψ : ψ ≠ 1) :
    traceGaussSum ψ (1 : MulChar K R) = -1 :=
  traceGaussSum_one hψ

theorem spec_map_traceGaussSum {k K : Type*} [Field k] [Field K] [Fintype K] [Algebra k K]
    {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] (σ : R →+* R') (ψ : AddChar k R)
    (ρ : MulChar K R) :
    σ (traceGaussSum ψ ρ) = traceGaussSum (σ.toMonoidHom.compAddChar ψ) (ρ.ringHomComp σ) :=
  map_traceGaussSum σ ψ ρ

theorem spec_map_traceGaussSum_eq_pow {k K : Type*} [Field k] [Field K] [Fintype K] [Algebra k K]
    {R : Type*} [CommRing R] (σ : R →+* R) {ψ : AddChar k R} {ρ : MulChar K R} (u : ℕ)
    (hψ : ∀ y, σ (ψ y) = ψ y) (hρ : ∀ x : Kˣ, σ (ρ x) = ρ x ^ u) :
    σ (traceGaussSum ψ ρ) = traceGaussSum ψ (ρ ^ u) :=
  map_traceGaussSum_eq_pow σ u hψ hρ

theorem spec_traceGaussSum_mul_conj {k K : Type*} [Field k] [Field K] [Fintype K] [Algebra k K]
    {ψ : AddChar k ℂ} {ρ : MulChar K ℂ} (hψ : ψ ≠ 1) (hρ : ρ ≠ 1) :
    traceGaussSum ψ ρ * starRingEnd ℂ (traceGaussSum ψ ρ) =
      (Nat.card k : ℂ) ^ Module.finrank k K :=
  traceGaussSum_mul_conj hψ hρ

theorem spec_traceGaussSum_of_finrank_eq_two {k K : Type*} [Field k] [Field K] [Fintype K]
    [Algebra k K] {R : Type*} [CommRing R] [IsDomain R] (hK : Module.finrank k K = 2)
    {ψ : AddChar k R} (hψ : ψ ≠ 1) {ρ : MulChar K R} (hρ : ρ ≠ 1)
    (hρk : ∀ c : kˣ, ρ (algebraMap k K c) = 1) {z : K} (hz : z ≠ 0)
    (hz' : Algebra.trace k K z = 0) :
    traceGaussSum ψ ρ = Nat.card k * ρ z :=
  traceGaussSum_of_finrank_eq_two hK hψ hρ hρk hz hz'

theorem spec_traceGaussSum_of_finrank_eq_two_of_charTwo {k K : Type*} [Field k] [Field K]
    [Fintype K] [Algebra k K] {R : Type*} [CommRing R] [IsDomain R] [CharP k 2]
    (hK : Module.finrank k K = 2) {ψ : AddChar k R} (hψ : ψ ≠ 1) {ρ : MulChar K R} (hρ : ρ ≠ 1)
    (hρk : ∀ c : kˣ, ρ (algebraMap k K c) = 1) :
    traceGaussSum ψ ρ = Nat.card k :=
  traceGaussSum_of_finrank_eq_two_of_charTwo hK hψ hρ hρk

theorem spec_traceGaussSum_of_finrank_eq_two_of_odd {k K : Type*} [Field k] [Field K] [Fintype K]
    [Algebra k K] {R : Type*} [CommRing R] [IsDomain R] (hk : ringChar k ≠ 2)
    (hK : Module.finrank k K = 2) {ψ : AddChar k R} (hψ : ψ ≠ 1) {ρ : MulChar K R} (hρ : ρ ≠ 1)
    (hρk : ∀ c : kˣ, ρ (algebraMap k K c) = 1) :
    traceGaussSum ψ ρ =
      if Odd ((Nat.card k + 1) / orderOf ρ) then -(Nat.card k : R) else Nat.card k :=
  traceGaussSum_of_finrank_eq_two_of_odd hk hK hψ hρ hρk

theorem spec_traceGaussSum_semiprimitive {K : Type*} [Field K] [Fintype K] {R : Type*} [CommRing R]
    [IsDomain R] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {t s : ℕ}
    (hK : Module.finrank (ZMod p) K = 2 * t * s) {ψ : AddChar (ZMod p) R} (hψ : ψ ≠ 1)
    {ρ : MulChar K R} (hρ : ρ ≠ 1) (hN : orderOf ρ ∣ p ^ t + 1) :
    traceGaussSum ψ ρ =
      (-1) ^ (if p = 2 then s - 1 else s - 1 + s * ((p ^ t + 1) / orderOf ρ)) *
        (p : R) ^ (t * s) :=
  traceGaussSum_semiprimitive hK hψ hρ hN

theorem spec_neg_traceGaussSum_normLift {k K E : Type*} [Field k] [Field K] [Field E] [Fintype K]
    [Fintype E] [Algebra k K] [Algebra K E] [Algebra k E] [IsScalarTower k K E]
    {R : Type*} [CommRing R] [IsDomain R] {ψ : AddChar k R} (hψ : ψ ≠ 1) (ρ : MulChar K R) :
    -traceGaussSum ψ (normLift E ρ) = (-traceGaussSum ψ ρ) ^ Module.finrank K E :=
  neg_traceGaussSum_normLift hψ ρ

theorem spec_HasseDavenportProduct_prod_traceGaussSum.{u} (h : HasseDavenportProduct.{u})
    {k : Type*} [Field k] {K : Type u} [Field K] [Fintype K] [Algebra k K] {ψ : AddChar k ℂ}
    (hψ : ψ ≠ 1) (ρ ξ : MulChar K ℂ) :
    ∏ i ∈ Finset.range (orderOf ξ), traceGaussSum ψ (ρ * ξ ^ i) =
      -(ρ (orderOf ξ : K))⁻¹ ^ orderOf ξ * traceGaussSum ψ (ρ ^ orderOf ξ) *
        ∏ i ∈ Finset.range (orderOf ξ), traceGaussSum ψ (ξ ^ i) :=
  h.prod_traceGaussSum hψ ρ ξ

/-! ## Statements: the Teichmüller character and Stickelberger's theorem (F0) -/

theorem spec_StickelbergerData_val_natCast_self {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {E : Type*} [Field E] [NumberField E] (S : StickelbergerData p K E) :
    S.val (p : 𝓞 E) = 1 :=
  S.val_natCast_self

theorem spec_StickelbergerData_exists_eq_zpow_neg {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {E : Type*} [Field E] [Finite K] (S : StickelbergerData p K E) (ρ : MulChar K (𝓞 E)) :
    ∃ a : ℤ, ρ = S.ω ^ (-a) :=
  S.exists_eq_zpow_neg ρ

theorem spec_StickelbergerData_exists_of_isPrime {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {E : Type*} [Field E] [Fintype K] [Algebra (ZMod p) K] [NumberField E]
    [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] {𝔓 : Ideal (𝓞 E)} (h𝔓 : 𝔓.IsPrime)
    (hp : (p : 𝓞 E) ∈ 𝔓) :
    ∃ S : StickelbergerData p K E, S.𝔓 = 𝔓 :=
  StickelbergerData.exists_of_isPrime h𝔓 hp

theorem spec_StickelbergerData_orderOf_ω {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {E : Type*}
    [Field E] [Fintype K] (S : StickelbergerData p K E) :
    orderOf S.ω = Fintype.card K - 1 :=
  S.orderOf_ω

theorem spec_StickelbergerData_exists_ringEquiv_pow {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {E : Type*} [Field E] [Fintype K] (S : StickelbergerData p K E) [Algebra (ZMod p) K]
    [NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] {u : ℕ}
    (hu : u.Coprime (Fintype.card K - 1)) :
    ∃ σ : 𝓞 E ≃+* 𝓞 E, σ S.ζ = S.ζ ∧ ∀ x : Kˣ, σ (S.ω x) = S.ω x ^ u :=
  S.exists_ringEquiv_pow hu

theorem spec_StickelbergerData_exists_eq_comap {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {E : Type*} [Field E] [Fintype K] (S : StickelbergerData p K E) [Algebra (ZMod p) K]
    [NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] {𝔮 : Ideal (𝓞 E)}
    (h𝔮 : 𝔮.IsPrime) (hp : (p : 𝓞 E) ∈ 𝔮) :
    ∃ σ : 𝓞 E ≃+* 𝓞 E, σ S.ζ = S.ζ ∧ 𝔮 = S.𝔓.comap σ :=
  S.exists_eq_comap h𝔮 hp

theorem spec_StickelbergerData_span_singleton_eq_iff_val {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] {E : Type*} [Field E] [Fintype K] (S : StickelbergerData p K E) [Algebra (ZMod p) K]
    [NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] {x y : 𝓞 E} {m : ℕ}
    (hx : x ∣ (p : 𝓞 E) ^ m) (hy : y ∣ (p : 𝓞 E) ^ m) :
    Ideal.span {x} = Ideal.span {y} ↔
      ∀ σ : 𝓞 E ≃+* 𝓞 E, σ S.ζ = S.ζ → S.val (σ x) = S.val (σ y) :=
  S.span_singleton_eq_iff_val hx hy

theorem spec_StickelbergerFactorization_val_traceGaussSum.{u, v}
    (h : StickelbergerFactorization.{u, v}) {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {K : Type u} [Field K] [Fintype K] [Algebra (ZMod p) K] [Algebra k K] {E : Type v} [Field E]
    [NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E]
    (S : StickelbergerData p K E) {ψ : AddChar k (𝓞 E)} (hψ : ψ ≠ 1) (a : ℤ) :
    S.val (traceGaussSum ψ (S.ω ^ (-a))) =
      residueDigitSum p (Module.finrank (ZMod p) K) a / ((p : ℚ) - 1) :=
  h.val_traceGaussSum S hψ a

theorem spec_StickelbergerFactorization_val_traceGaussSum_eq_sum_fract.{u, v}
    (h : StickelbergerFactorization.{u, v}) {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {K : Type u} [Field K] [Fintype K] [Algebra (ZMod p) K] [Algebra k K] {E : Type v} [Field E]
    [NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E]
    (S : StickelbergerData p K E) {ψ : AddChar k (𝓞 E)} (hψ : ψ ≠ 1) (a : ℤ) :
    S.val (traceGaussSum ψ (S.ω ^ (-a))) =
      ∑ i ∈ Finset.range (Module.finrank (ZMod p) K),
        Int.fract ((p : ℚ) ^ i * (a / ((p : ℚ) ^ Module.finrank (ZMod p) K - 1))) :=
  h.val_traceGaussSum_eq_sum_fract S hψ a

theorem spec_StickelbergerFactorization_multiplicity_traceGaussSum.{u, v}
    (h : StickelbergerFactorization.{u, v}) {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {K : Type u} [Field K] [Fintype K] [Algebra (ZMod p) K] [Algebra k K] {E : Type v} [Field E]
    [NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E]
    (S : StickelbergerData p K E) {ψ : AddChar k (𝓞 E)} (hψ : ψ ≠ 1) (a : ℤ) :
    multiplicity S.𝔓 (Ideal.span {traceGaussSum ψ (S.ω ^ (-a))}) =
      residueDigitSum p (Module.finrank (ZMod p) K) a :=
  h.multiplicity_traceGaussSum S hψ a

/-! ## Statements: generalized Bernoulli numbers (F0) -/

theorem spec_bernoulliOne_eq_sum_units {F : Type*} [Field F] {C : ℕ} [NeZero C] (hC : C ≠ 1)
    (χ : DirichletCharacter F C) :
    bernoulliOne χ = (C : F)⁻¹ * ∑ v : (ZMod C)ˣ, ((v : ZMod C).val : F) * χ (v : ZMod C) :=
  bernoulliOne_eq_sum_units hC χ

theorem spec_bernoulliOne_eq_zero_of_even {F : Type*} [Field F] {C : ℕ} [CharZero F] [NeZero C]
    {χ : DirichletCharacter F C} (hχ : χ ≠ 1) (hχ' : χ.Even) : bernoulliOne χ = 0 :=
  bernoulliOne_eq_zero_of_even hχ hχ'

theorem spec_bernoulliOne_eq_mul_prod {F : Type*} [Field F] {C : ℕ} [CharZero F] [NeZero C]
    {χ : DirichletCharacter F C} (hχ : χ ≠ 1) :
    bernoulliOne χ = bernoulliOne χ.primitiveCharacter *
      ∏ l ∈ C.primeFactors with ¬ l ∣ χ.conductor,
        (1 - χ.primitiveCharacter (l : ZMod χ.conductor)) :=
  bernoulliOne_eq_mul_prod hχ

theorem spec_LFunction_zero_eq_neg_bernoulliOne {C : ℕ} [NeZero C] {χ : DirichletCharacter ℂ C}
    (hχ : χ ≠ 1) : DirichletCharacter.LFunction χ 0 = -bernoulliOne χ :=
  LFunction_zero_eq_neg_bernoulliOne hχ

theorem spec_OddBernoulliNonvanishing_bernoulliOne_ne_zero_iff (h : OddBernoulliNonvanishing)
    {C : ℕ} [NeZero C] {χ : DirichletCharacter ℂ C} (hχ : χ.Odd) :
    bernoulliOne χ ≠ 0 ↔ ∀ l ∈ C.primeFactors, ¬ l ∣ χ.conductor →
      χ.primitiveCharacter (l : ZMod χ.conductor) ≠ 1 :=
  h.bernoulliOne_ne_zero_iff hχ

/-! ## Statements: Fourier analysis on unit groups (F0) -/

theorem spec_prod_changeLevel_crtComponent {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {R : Type*} [CommMonoidWithZero R] (hm : Pairwise (Function.onFun Nat.Coprime m))
    (χ : DirichletCharacter R (∏ i, m i)) :
    ∏ i, DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
      (crtComponent hm χ i) = χ :=
  prod_changeLevel_crtComponent hm χ

theorem spec_crtComponent_prod_changeLevel {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {R : Type*} [CommMonoidWithZero R] (hm : Pairwise (Function.onFun Nat.Coprime m))
    (φ : ∀ i, DirichletCharacter R (m i)) (i : ι) :
    crtComponent hm (∏ j, DirichletCharacter.changeLevel
      (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (φ j)) i = φ i :=
  crtComponent_prod_changeLevel hm φ i

theorem spec_conductor_eq_prod_conductor_crtComponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} {R : Type*} [CommMonoidWithZero R]
    (hm : Pairwise (Function.onFun Nat.Coprime m)) (h0 : ∀ i, m i ≠ 0)
    (χ : DirichletCharacter R (∏ i, m i)) :
    χ.conductor = ∏ i, (crtComponent hm χ i).conductor :=
  conductor_eq_prod_conductor_crtComponent hm h0 χ

theorem spec_apply_neg_one_eq_prod_crtComponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (hm : Pairwise (Function.onFun Nat.Coprime m)) {R : Type*} [CommRing R]
    (χ : DirichletCharacter R (∏ i, m i)) :
    χ (-1) = ∏ i, crtComponent hm χ i (-1) :=
  apply_neg_one_eq_prod_crtComponent hm χ

theorem spec_eq_sum_unitFourierCoeff {D : ℕ} [NeZero D] (g : (ZMod D)ˣ → ℂ) (v : (ZMod D)ˣ) :
    g v = (D.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ D, unitFourierCoeff g χ * χ (v : ZMod D) :=
  eq_sum_unitFourierCoeff g v

theorem spec_unitFourierCoeff_mul_left {D : ℕ} [NeZero D] {R : Type*} [CommRing R]
    (g : (ZMod D)ˣ → R) (a : (ZMod D)ˣ) (χ : DirichletCharacter R D) :
    unitFourierCoeff (fun v ↦ g (a * v)) χ = χ (a : ZMod D) * unitFourierCoeff g χ :=
  unitFourierCoeff_mul_left g a χ

theorem spec_conductor_dvd_of_unitFourierCoeff_ne_zero {D : ℕ} [NeZero D] {R : Type*} [CommRing R]
    [IsDomain R] {D' : ℕ} (hD : D' ∣ D) {g : (ZMod D)ˣ → R}
    (hg : ∀ u v, ZMod.unitsMap hD u = ZMod.unitsMap hD v → g u = g v)
    {χ : DirichletCharacter R D} (h : unitFourierCoeff g χ ≠ 0) :
    χ.conductor ∣ D' :=
  conductor_dvd_of_unitFourierCoeff_ne_zero hD hg h

theorem spec_mem_iff_forall_dirichletCharacter {D : ℕ} [NeZero D] (H : Subgroup (ZMod D)ˣ)
    (v : (ZMod D)ˣ) :
    v ∈ H ↔ ∀ χ : DirichletCharacter ℂ D, (∀ u ∈ H, χ (u : ZMod D) = 1) → χ (v : ZMod D) = 1 :=
  mem_iff_forall_dirichletCharacter H v

/-! ## Axiom guards (F0; to be enabled at the F0 proof gate)

Each guard expects exactly the standard axioms. If a proof turns out to use fewer, the expected
message is adjusted when the guard is enabled. -/

/-
/-- info: 'Nat.digit_pow_mul_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Nat.digit_pow_mul_mod

/-- info: 'Nat.sub_one_mul_sum_pow_mul_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Nat.sub_one_mul_sum_pow_mul_mod

/-- info: 'Nat.sum_digits_succ_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Nat.sum_digits_succ_add

/-- info: 'Nat.sum_digits_add_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Nat.sum_digits_add_pow_mul

/-- info: 'Int.sum_fract_add_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Int.sum_fract_add_div

/-- info: 'Int.sum_fract_sub_half_add_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Int.sum_fract_sub_half_add_div

/-- info: 'LocalConstants.sum_fract_pow_mul_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_fract_pow_mul_div

/-- info: 'LocalConstants.residueDigitSum_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residueDigitSum_mul_left

/-- info: 'LocalConstants.residueDigitSum_add_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residueDigitSum_add_neg

/-- info: 'LocalConstants.residueDigitSum_modEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residueDigitSum_modEq

/-- info: 'LocalConstants.normLift_normLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normLift_normLift

/-- info: 'LocalConstants.traceGaussSum_eq_sum_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_eq_sum_units

/-- info: 'LocalConstants.traceGaussSum_traceLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_traceLift

/-- info: 'LocalConstants.traceGaussSum_mulShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_mulShift

/-- info: 'LocalConstants.traceGaussSum_pow_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_pow_card

/-- info: 'LocalConstants.traceGaussSum_traceChar_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_traceChar_pow

/-- info: 'LocalConstants.existsUnique_eq_mulShift_traceChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_eq_mulShift_traceChar

/-- info: 'LocalConstants.traceGaussSum_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_one

/-- info: 'LocalConstants.map_traceGaussSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_traceGaussSum

/-- info: 'LocalConstants.map_traceGaussSum_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_traceGaussSum_eq_pow

/-- info: 'LocalConstants.traceGaussSum_mul_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_mul_conj

/-- info: 'LocalConstants.traceGaussSum_of_finrank_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_of_finrank_eq_two

/-- info: 'LocalConstants.traceGaussSum_of_finrank_eq_two_of_charTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_of_finrank_eq_two_of_charTwo

/-- info: 'LocalConstants.traceGaussSum_of_finrank_eq_two_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_of_finrank_eq_two_of_odd

/-- info: 'LocalConstants.traceGaussSum_semiprimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traceGaussSum_semiprimitive

/-- info: 'LocalConstants.neg_traceGaussSum_normLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_traceGaussSum_normLift

/-- info: 'LocalConstants.HasseDavenportProduct.prod_traceGaussSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasseDavenportProduct.prod_traceGaussSum

/-- info: 'LocalConstants.StickelbergerData.val_natCast_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerData.val_natCast_self

/-- info: 'LocalConstants.StickelbergerData.exists_eq_zpow_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerData.exists_eq_zpow_neg

/-- info: 'LocalConstants.StickelbergerData.exists_of_isPrime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerData.exists_of_isPrime

/-- info: 'LocalConstants.StickelbergerData.orderOf_ω' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerData.orderOf_ω

/-- info: 'LocalConstants.StickelbergerData.exists_ringEquiv_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerData.exists_ringEquiv_pow

/-- info: 'LocalConstants.StickelbergerData.exists_eq_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerData.exists_eq_comap

/-- info: 'LocalConstants.StickelbergerData.span_singleton_eq_iff_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerData.span_singleton_eq_iff_val

/-- info: 'LocalConstants.StickelbergerFactorization.val_traceGaussSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerFactorization.val_traceGaussSum

/-- info: 'LocalConstants.StickelbergerFactorization.val_traceGaussSum_eq_sum_fract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerFactorization.val_traceGaussSum_eq_sum_fract

/-- info: 'LocalConstants.StickelbergerFactorization.multiplicity_traceGaussSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StickelbergerFactorization.multiplicity_traceGaussSum

/-- info: 'LocalConstants.bernoulliOne_eq_sum_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bernoulliOne_eq_sum_units

/-- info: 'LocalConstants.bernoulliOne_eq_zero_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bernoulliOne_eq_zero_of_even

/-- info: 'LocalConstants.bernoulliOne_eq_mul_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bernoulliOne_eq_mul_prod

/-- info: 'LocalConstants.LFunction_zero_eq_neg_bernoulliOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LFunction_zero_eq_neg_bernoulliOne

/-- info: 'LocalConstants.OddBernoulliNonvanishing.bernoulliOne_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OddBernoulliNonvanishing.bernoulliOne_ne_zero_iff

/-- info: 'LocalConstants.prod_changeLevel_crtComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_changeLevel_crtComponent

/-- info: 'LocalConstants.crtComponent_prod_changeLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms crtComponent_prod_changeLevel

/-- info: 'LocalConstants.conductor_eq_prod_conductor_crtComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conductor_eq_prod_conductor_crtComponent

/-- info: 'LocalConstants.apply_neg_one_eq_prod_crtComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms apply_neg_one_eq_prod_crtComponent

/-- info: 'LocalConstants.eq_sum_unitFourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_sum_unitFourierCoeff

/-- info: 'LocalConstants.unitFourierCoeff_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unitFourierCoeff_mul_left

/-- info: 'LocalConstants.conductor_dvd_of_unitFourierCoeff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conductor_dvd_of_unitFourierCoeff_ne_zero

/-- info: 'LocalConstants.mem_iff_forall_dirichletCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_iff_forall_dirichletCharacter
-/

/-! ## Non-vacuity

`LocalConstantsTests.nonempty_stickelbergerData_two` (in `Tests.lean`) constructs a
`StickelbergerData` for `K = 𝔽₂`; existence in general is
`spec_StickelbergerData_exists_of_isPrime`. -/
