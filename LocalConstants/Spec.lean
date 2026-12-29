import LocalConstants.Finite.Digits
import LocalConstants.Finite.GaussSum
import LocalConstants.Finite.HasseDavenport
import LocalConstants.Finite.Stickelberger
import LocalConstants.Finite.Bernoulli
import LocalConstants.Finite.UnitGroupFourier
import LocalConstants.Local.LocalField
import LocalConstants.Local.Kummer
import LocalConstants.Local.Character
import LocalConstants.Local.TateConstant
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

Status: the finite part (F0) is at its proof gate. Its theorems are proved. The local part (L0)
is at its statement gate: its statements, and `oddBernoulliNonvanishing`, await their proofs, and
their axiom guards are commented out.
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

/-! ## Statement: the package `OddBernoulliNonvanishing` is discharged (L0) -/

theorem spec_oddBernoulliNonvanishing : OddBernoulliNonvanishing :=
  oddBernoulliNonvanishing

/-! ## Definitions (L0) -/

/--
info: def LocalConstants.unitFiltration.{u_1} : {K : Type u_1} →
  [inst : Field K] → AddValuation K (WithTop ℤ) → ℕ → Subgroup Kˣ :=
fun {K} [Field K] v m ↦ { carrier := {u | v ↑u = 0 ∧ ↑↑m ≤ v (↑u - 1)}, mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs in
#print unitFiltration

/--
info: def LocalConstants.primeZPow.{u_1} : {K : Type u_1} →
  [inst : Field K] → AddValuation K (WithTop ℤ) → ℤ → AddSubgroup K :=
fun {K} [Field K] v m ↦ { carrier := {x | ↑m ≤ v x}, add_mem' := ⋯, zero_mem' := ⋯, neg_mem' := ⋯ }
-/
#guard_msgs in
#print primeZPow

/--
info: def LocalConstants.normalizedValuation.{u_1} : (K : Type u_1) →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] →
      [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → AddValuation K (WithTop ℤ) :=
fun K [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] ↦
  AddValuation.of
    (fun x ↦
      if x = 0 then ⊤
      else ↑(-((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) ((ValuativeRel.valuation K) x)).log))
    ⋯ ⋯ ⋯ ⋯
-/
#guard_msgs in
#print normalizedValuation

/--
info: def LocalConstants.ramificationIdx.{u_1, u_2} : (K : Type u_1) →
  (L : Type u_2) →
    [inst : Field K] →
      [inst_1 : ValuativeRel K] →
        [inst_2 : Field L] →
          [inst_3 : ValuativeRel L] →
            [inst_4 : TopologicalSpace L] →
              [IsNonarchimedeanLocalField L] → [inst_6 : Algebra K L] → [ValuativeExtension K L] → ℕ :=
fun K L [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] ↦
  (IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation L).integer).ramificationIdx ↥(ValuativeRel.valuation K).integer
-/
#guard_msgs in
#print LocalConstants.ramificationIdx

/--
info: def LocalConstants.IsTame.{u_1, u_2} : (K : Type u_1) →
  (L : Type u_2) →
    [inst : Field K] →
      [inst_1 : ValuativeRel K] →
        [inst_2 : TopologicalSpace K] →
          [IsNonarchimedeanLocalField K] →
            [inst_4 : Field L] →
              [inst_5 : ValuativeRel L] →
                [inst_6 : TopologicalSpace L] →
                  [IsNonarchimedeanLocalField L] → [inst_8 : Algebra K L] → [ValuativeExtension K L] → Prop :=
fun K L [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] ↦
  ¬ringChar (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) ∣ ramificationIdx K L
-/
#guard_msgs in
#print IsTame

/--
info: def LocalConstants.IsSmooth.{u_1} : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] → [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → (Kˣ →* ℂˣ) → Prop :=
fun {K} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] θ ↦
  ∃ m, ∀ u ∈ unitFiltration 𝓋[K] m, θ u = 1
-/
#guard_msgs in
#print IsSmooth

/--
info: def LocalConstants.conductorExponent.{u_1} : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] → [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → (Kˣ →* ℂˣ) → ℕ :=
fun {K} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] θ ↦
  sInf {a | ∀ u ∈ unitFiltration 𝓋[K] a, θ u = 1}
-/
#guard_msgs in
#print conductorExponent

/--
info: def LocalConstants.depth.{u_1} : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] → [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → (Kˣ →* ℂˣ) → ℕ :=
fun {K} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] θ ↦ conductorExponent θ - 1
-/
#guard_msgs in
#print LocalConstants.depth

/--
info: def LocalConstants.HasLevel.{u_1} : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] →
      [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → AddChar K ℂ → ℤ → Prop :=
fun {K} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] ψ l ↦
  (∀ x ∈ primeZPow 𝓋[K] l, ψ x = 1) ∧ ∃ x ∈ primeZPow 𝓋[K] (l - 1), ψ x ≠ 1
-/
#guard_msgs in
#print HasLevel

/--
info: def LocalConstants.level.{u_1} : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] → [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → AddChar K ℂ → ℤ :=
fun {K} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] ψ ↦
  sInf {l | ∀ x ∈ primeZPow 𝓋[K] l, ψ x = 1}
-/
#guard_msgs in
#print LocalConstants.level

/--
info: def LocalConstants.IsLeadingElement.{u_1} : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] →
      [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → AddChar K ℂ → (Kˣ →* ℂˣ) → K → Prop :=
fun {K} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] ψ θ c ↦
  ∀ u ∈ unitFiltration 𝓋[K] ((conductorExponent θ + 1) / 2), ↑(θ u) = ψ (c * (↑u - 1))
-/
#guard_msgs in
#print IsLeadingElement

/--
info: def LocalConstants.normPullback.{u_1, u_2} : {K : Type u_1} →
  [inst : Field K] → (L : Type u_2) → [inst_1 : Field L] → [Algebra K L] → (Kˣ →* ℂˣ) → Lˣ →* ℂˣ :=
fun {K} [Field K] L [Field L] [Algebra K L] θ ↦ θ.comp (Units.map (Algebra.norm K))
-/
#guard_msgs in
#print normPullback

/--
info: def LocalConstants.unitQuotientSum.{u_1} : (K : Type u_1) →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] → [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → ℕ → ℕ → (Kˣ → ℂ) → ℂ :=
fun K [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] m n f ↦
  ∑ᶠ (x : ↥(unitFiltration 𝓋[K] m) ⧸ (unitFiltration 𝓋[K] n).subgroupOf (unitFiltration 𝓋[K] m)), f ↑(Quotient.out x)
-/
#guard_msgs in
#print unitQuotientSum

/--
info: def LocalConstants.tateGaussSum.{u_1} : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] →
      [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → (Kˣ →* ℂˣ) → AddChar K ℂ → Kˣ → ℂ :=
fun {K} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] θ ψ c ↦
  ↑(↑(Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer)) ^ (-↑(conductorExponent θ) / 2)) *
    unitQuotientSum K 0 (conductorExponent θ) fun u ↦ ↑(θ⁻¹ (c * u)) * ψ ↑(c * u)
-/
#guard_msgs in
#print tateGaussSum

/--
info: def LocalConstants.tateEpsilon.{u_1} : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : ValuativeRel K] →
      [inst_2 : TopologicalSpace K] → [IsNonarchimedeanLocalField K] → (Kˣ →* ℂˣ) → AddChar K ℂ → ℂ :=
fun {K} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] θ ψ ↦
  tateGaussSum θ ψ (Classical.epsilon fun c ↦ 𝓋[K] ↑c = ↑(level ψ - ↑(conductorExponent θ)))
-/
#guard_msgs in
#print tateEpsilon

section L0

/-! The standing context of the local part: `K` is a non-archimedean local field, `L` a finite
extension of `K`, and `M` a finite extension of `L`. A theorem depends only on the fields that occur
in its statement. -/

open ValuativeRel Polynomial

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra L M] [ValuativeExtension L M] [FiniteDimensional L M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M] [IsScalarTower K L M]

/-! ## Statements: local fields and unit filtrations (L0) -/

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem spec_mem_unitFiltration_zero {v : AddValuation K (WithTop ℤ)} {u : Kˣ} :
    u ∈ unitFiltration v 0 ↔ v (u : K) = 0 :=
  mem_unitFiltration_zero

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem spec_mem_unitFiltration_of_pos {v : AddValuation K (WithTop ℤ)} {m : ℕ} (hm : 0 < m)
    {u : Kˣ} : u ∈ unitFiltration v m ↔ ((m : ℤ) : WithTop ℤ) ≤ v ((u : K) - 1) :=
  mem_unitFiltration_of_pos hm

theorem spec_zero_le_normalizedValuation_iff {x : K} : 0 ≤ 𝓋[K] x ↔ x ∈ 𝒪[K] :=
  zero_le_normalizedValuation_iff

theorem spec_mem_maximalIdeal_pow_iff {x : 𝒪[K]} {m : ℕ} :
    x ∈ 𝓂[K] ^ m ↔ ((m : ℤ) : WithTop ℤ) ≤ 𝓋[K] (x : K) :=
  mem_maximalIdeal_pow_iff

variable (K) in
theorem spec_exists_normalizedValuation_eq (m : ℤ) : ∃ x : Kˣ, 𝓋[K] (x : K) = m :=
  exists_normalizedValuation_eq K m

theorem spec_eq_normalizedValuation {w : AddValuation K (WithTop ℤ)}
    (hw : ∀ x, 0 ≤ w x ↔ x ∈ 𝒪[K]) (h1 : ∃ x, w x = 1) : w = 𝓋[K] :=
  eq_normalizedValuation hw h1

theorem spec_relIndex_unitFiltration {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (𝒰[K] n).relIndex (𝒰[K] m) = Nat.card 𝓀[K] ^ (n - m) :=
  relIndex_unitFiltration hm hmn

theorem spec_relIndex_unitFiltration_zero {n : ℕ} (hn : 1 ≤ n) :
    (𝒰[K] n).relIndex (𝒰[K] 0) = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (n - 1) :=
  relIndex_unitFiltration_zero hn

theorem spec_existsUnique_eq_zpow_mul_rootsOfUnity_mul {ϖ : Kˣ} (hϖ : 𝓋[K] (ϖ : K) = 1) (x : Kˣ) :
    ∃! y : ℤ × rootsOfUnity (Nat.card 𝓀[K] - 1) K × 𝒰[K] 1,
      x = ϖ ^ y.1 * (y.2.1 : Kˣ) * (y.2.2 : Kˣ) :=
  existsUnique_eq_zpow_mul_rootsOfUnity_mul hϖ x

theorem spec_eq_one_of_pow_eq_one_of_mem_unitFiltration {n : ℕ} (hn : ¬ ringChar 𝓀[K] ∣ n)
    {ζ : Kˣ} (hζ : ζ ^ n = 1) (hζ' : ζ ∈ 𝒰[K] 1) : ζ = 1 :=
  eq_one_of_pow_eq_one_of_mem_unitFiltration hn hζ hζ'

/-! ## Statements: extensions, traces and norms (L0) -/

theorem spec_exists_isNonarchimedeanLocalField (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    ∃ (_ : ValuativeRel L) (_ : TopologicalSpace L),
      IsNonarchimedeanLocalField L ∧ ValuativeExtension K L :=
  exists_isNonarchimedeanLocalField K L

variable (K L) in
theorem spec_ramificationIdx_pos : 0 < LocalConstants.ramificationIdx K L :=
  ramificationIdx_pos K L

variable (L) in
theorem spec_normalizedValuation_algebraMap (x : K) :
    𝓋[L] (algebraMap K L x) = LocalConstants.ramificationIdx K L • 𝓋[K] x :=
  normalizedValuation_algebraMap L x

variable (K L) in
theorem spec_exists_card_residueField_eq_pow :
    ∃ f : ℕ, Nat.card 𝓀[L] = Nat.card 𝓀[K] ^ f ∧
      LocalConstants.ramificationIdx K L * f = Module.finrank K L :=
  exists_card_residueField_eq_pow K L

theorem spec_normalizedValuation_algEquiv (g : L ≃ₐ[K] L) (x : L) : 𝓋[L] (g x) = 𝓋[L] x :=
  normalizedValuation_algEquiv g x

variable (K L) in
theorem spec_map_algebraMap_unitFiltration_le (m : ℕ) :
    (𝒰[K] m).map (Units.map (algebraMap K L : K →* L)) ≤
      𝒰[L] (LocalConstants.ramificationIdx K L * m) :=
  map_algebraMap_unitFiltration_le K L m

theorem spec_IsTame_map_trace_primeZPow (h : IsTame K L) (m : ℤ) :
    (𝔭[L] m).map (Algebra.trace K L).toAddMonoidHom =
      𝔭[K] ⌈(m : ℚ) / LocalConstants.ramificationIdx K L⌉ :=
  h.map_trace_primeZPow m

variable (K) in
theorem spec_exists_norm_one_add_eq {m : ℕ} (hm : 1 ≤ m) {x : L} (hx : x ∈ 𝔭[L] m) :
    ∃ u ∈ 𝒰[K] ⌈(2 * m : ℚ) / LocalConstants.ramificationIdx K L⌉₊,
      Algebra.norm K (1 + x) = (1 + Algebra.trace K L x) * (u : K) :=
  exists_norm_one_add_eq K hm hx

variable (K L) in
theorem spec_map_norm_unitFiltration_le (m : ℕ) :
    (𝒰[L] m).map (Units.map (Algebra.norm K)) ≤
      𝒰[K] ⌈(m : ℚ) / LocalConstants.ramificationIdx K L⌉₊ :=
  map_norm_unitFiltration_le K L m

variable (K L M) in
theorem spec_ramificationIdx_mul_ramificationIdx :
    LocalConstants.ramificationIdx K L * LocalConstants.ramificationIdx L M =
      LocalConstants.ramificationIdx K M :=
  ramificationIdx_mul_ramificationIdx K L M

variable (K L M) in
theorem spec_isTame_iff_of_tower : IsTame K M ↔ IsTame K L ∧ IsTame L M :=
  isTame_iff_of_tower K L M

theorem spec_IsTame_of_sup_eq_top {L' : Type*} [Field L'] [ValuativeRel L'] [TopologicalSpace L']
    [IsNonarchimedeanLocalField L'] [Algebra K L'] [ValuativeExtension K L']
    [FiniteDimensional K L'] [Algebra L' M] [ValuativeExtension L' M] [FiniteDimensional L' M]
    [IsScalarTower K L' M] (h : IsTame K L) (h' : IsTame K L')
    (hM : (algebraMap L M).fieldRange ⊔ (algebraMap L' M).fieldRange = ⊤) : IsTame K M :=
  h.of_sup_eq_top h' hM

/-! ## Statements: adjoining a root of a uniformizer (L0) -/

theorem spec_irreducible_X_pow_sub_C_of_normalizedValuation_eq_one {n : ℕ} (hn : n ≠ 0) {ϖ : K}
    (hϖ : 𝓋[K] ϖ = 1) : Irreducible (X ^ n - C ϖ : K[X]) :=
  irreducible_X_pow_sub_C_of_normalizedValuation_eq_one hn hϖ

theorem spec_finrank_eq_of_pow_eq_uniformizer {n : ℕ} {ϖ : K} {t : L} (hϖ : 𝓋[K] ϖ = 1)
    (ht : t ^ n = algebraMap K L ϖ) (hL : IntermediateField.adjoin K {t} = ⊤) :
    Module.finrank K L = n :=
  finrank_eq_of_pow_eq_uniformizer hϖ ht hL

theorem spec_ramificationIdx_eq_of_pow_eq_uniformizer {n : ℕ} {ϖ : K} {t : L} (hϖ : 𝓋[K] ϖ = 1)
    (ht : t ^ n = algebraMap K L ϖ) (hL : IntermediateField.adjoin K {t} = ⊤) :
    LocalConstants.ramificationIdx K L = n :=
  ramificationIdx_eq_of_pow_eq_uniformizer hϖ ht hL

theorem spec_card_residueField_eq_of_pow_eq_uniformizer {n : ℕ} {ϖ : K} {t : L} (hϖ : 𝓋[K] ϖ = 1)
    (ht : t ^ n = algebraMap K L ϖ) (hL : IntermediateField.adjoin K {t} = ⊤) :
    Nat.card 𝓀[L] = Nat.card 𝓀[K] :=
  card_residueField_eq_of_pow_eq_uniformizer hϖ ht hL

theorem spec_normalizedValuation_eq_one_of_pow_eq_uniformizer {n : ℕ} {ϖ : K} {t : L}
    (hϖ : 𝓋[K] ϖ = 1) (ht : t ^ n = algebraMap K L ϖ)
    (hL : IntermediateField.adjoin K {t} = ⊤) : 𝓋[L] t = 1 :=
  normalizedValuation_eq_one_of_pow_eq_uniformizer hϖ ht hL

theorem spec_isTame_iff_of_pow_eq_uniformizer {n : ℕ} {ϖ : K} {t : L} (hϖ : 𝓋[K] ϖ = 1)
    (ht : t ^ n = algebraMap K L ϖ) (hL : IntermediateField.adjoin K {t} = ⊤) :
    IsTame K L ↔ ¬ ringChar 𝓀[K] ∣ n :=
  isTame_iff_of_pow_eq_uniformizer hϖ ht hL

theorem spec_isGalois_and_exists_generator_of_pow_eq_uniformizer {n : ℕ} {ϖ : K} {t : L}
    (hϖ : 𝓋[K] ϖ = 1) (ht : t ^ n = algebraMap K L ϖ)
    (hL : IntermediateField.adjoin K {t} = ⊤) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    IsGalois K L ∧
      ∃ g : L ≃ₐ[K] L, g t = algebraMap K L ζ * t ∧ ∀ h, h ∈ Subgroup.zpowers g :=
  isGalois_and_exists_generator_of_pow_eq_uniformizer hϖ ht hL hζ

theorem spec_trace_zpow_eq_zero_of_pow_eq_uniformizer {n : ℕ} {ϖ : K} {t : L} (hϖ : 𝓋[K] ϖ = 1)
    (ht : t ^ n = algebraMap K L ϖ) (hL : IntermediateField.adjoin K {t} = ⊤) {j : ℤ}
    (hj : ¬ (n : ℤ) ∣ j) : Algebra.trace K L (t ^ j) = 0 :=
  trace_zpow_eq_zero_of_pow_eq_uniformizer hϖ ht hL hj

/-! ## Statements: characters, conductors and levels (L0) -/

theorem spec_isSmooth_iff_continuous {θ : Kˣ →* ℂˣ} : IsSmooth θ ↔ Continuous θ :=
  isSmooth_iff_continuous

theorem spec_IsSmooth_mul {θ η : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (hη : IsSmooth η) :
    IsSmooth (θ * η) :=
  hθ.mul hη

theorem spec_IsSmooth_inv {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) : IsSmooth θ⁻¹ :=
  hθ.inv

theorem spec_conductorExponent_le_iff {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) {m : ℕ} :
    conductorExponent θ ≤ m ↔ ∀ u ∈ 𝒰[K] m, θ u = 1 :=
  conductorExponent_le_iff hθ

theorem spec_conductorExponent_inv (θ : Kˣ →* ℂˣ) :
    conductorExponent θ⁻¹ = conductorExponent θ :=
  conductorExponent_inv θ

theorem spec_conductorExponent_mul_le {θ η : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (hη : IsSmooth η) :
    conductorExponent (θ * η) ≤ max (conductorExponent θ) (conductorExponent η) :=
  conductorExponent_mul_le hθ hη

theorem spec_conductorExponent_mul_of_ne {θ η : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (hη : IsSmooth η)
    (h : conductorExponent θ ≠ conductorExponent η) :
    conductorExponent (θ * η) = max (conductorExponent θ) (conductorExponent η) :=
  conductorExponent_mul_of_ne hθ hη h

theorem spec_existsUnique_character_extension {ϖ : Kˣ} (hϖ : 𝓋[K] (ϖ : K) = 1) (z : ℂˣ)
    (η : rootsOfUnity (Nat.card 𝓀[K] - 1) K →* ℂˣ) (χ : 𝒰[K] 1 →* ℂˣ) :
    ∃! θ : Kˣ →* ℂˣ, θ ϖ = z ∧ (∀ ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K, θ (ζ : Kˣ) = η ζ) ∧
      ∀ u : 𝒰[K] 1, θ (u : Kˣ) = χ u :=
  existsUnique_character_extension hϖ z η χ

theorem spec_HasLevel_level_eq {ψ : AddChar K ℂ} {l : ℤ} (h : HasLevel ψ l) :
    LocalConstants.level ψ = l :=
  h.level_eq

theorem spec_exists_hasLevel_iff {ψ : AddChar K ℂ} :
    (∃ l, HasLevel ψ l) ↔ Continuous ψ ∧ ψ ≠ 1 :=
  exists_hasLevel_iff

variable (K) in
theorem spec_exists_hasLevel_one : ∃ ψ : AddChar K ℂ, HasLevel ψ 1 :=
  exists_hasLevel_one K

theorem spec_HasLevel_mulShift {ψ : AddChar K ℂ} {l : ℤ} (h : HasLevel ψ l) {β : K} {m : ℤ}
    (hβ : 𝓋[K] β = m) : HasLevel (ψ.mulShift β) (l - m) :=
  h.mulShift hβ

/-! ## Statements: leading elements (L0) -/

theorem spec_exists_isLeadingElement {ψ : AddChar K ℂ} {l : ℤ} {θ : Kˣ →* ℂˣ}
    (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) : ∃ c : Kˣ, IsLeadingElement ψ θ c :=
  exists_isLeadingElement hψ ha

theorem spec_IsLeadingElement_normalizedValuation_eq {ψ : AddChar K ℂ} {l : ℤ} {θ : Kˣ →* ℂˣ}
    (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) {c : K} (hc : IsLeadingElement ψ θ c) :
    𝓋[K] c = (l - conductorExponent θ : ℤ) :=
  hc.normalizedValuation_eq hψ ha

theorem spec_IsLeadingElement_isLeadingElement_iff {ψ : AddChar K ℂ} {l : ℤ} {θ : Kˣ →* ℂˣ}
    (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) {c : Kˣ} (hc : IsLeadingElement ψ θ c)
    (c' : Kˣ) :
    IsLeadingElement ψ θ c' ↔ c⁻¹ * c' ∈ 𝒰[K] (conductorExponent θ / 2) :=
  hc.isLeadingElement_iff hψ ha c'

theorem spec_exists_character_of_isLeadingElement {ψ : AddChar K ℂ} {l : ℤ} (hψ : HasLevel ψ l)
    {a : ℕ} (ha : 2 ≤ a) {c : K} (hc : 𝓋[K] c = (l - a : ℤ)) {ϖ : Kˣ} (hϖ : 𝓋[K] (ϖ : K) = 1)
    (z : ℂˣ) (η : rootsOfUnity (Nat.card 𝓀[K] - 1) K →* ℂˣ) :
    ∃ θ : Kˣ →* ℂˣ, conductorExponent θ = a ∧ IsLeadingElement ψ θ c ∧ θ ϖ = z ∧
      ∀ ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K, θ (ζ : Kˣ) = η ζ :=
  exists_character_of_isLeadingElement hψ ha hc hϖ z η

/-! ## Statements: pullback along the norm (L0) -/

theorem spec_IsTame_hasLevel_traceLift (h : IsTame K L) {ψ : AddChar K ℂ} {l : ℤ}
    (hψ : HasLevel ψ l) :
    HasLevel (traceLift L ψ) (LocalConstants.ramificationIdx K L * (l - 1) + 1) :=
  h.hasLevel_traceLift hψ

variable (L) in
theorem spec_IsSmooth_normPullback {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) :
    IsSmooth (normPullback L θ) :=
  hθ.normPullback L

theorem spec_IsTame_depth_normPullback (h : IsTame K L) {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) :
    LocalConstants.depth (normPullback L θ) =
      LocalConstants.ramificationIdx K L * LocalConstants.depth θ :=
  h.depth_normPullback hθ

theorem spec_normPullback_apply_eq {ψ : AddChar K ℂ} {θ : Kˣ →* ℂˣ}
    (hθ : 1 ≤ LocalConstants.depth θ) {b : K} (hb : IsLeadingElement ψ θ b) {u : Lˣ}
    (hu : ((LocalConstants.ramificationIdx K L * LocalConstants.depth θ : ℕ) : WithTop ℤ) <
      2 • 𝓋[L] ((u : L) - 1)) :
    (normPullback L θ u : ℂ) = traceLift L ψ (algebraMap K L b * ((u : L) - 1)) :=
  normPullback_apply_eq hθ hb hu

theorem spec_IsTame_isLeadingElement_normPullback (h : IsTame K L) {ψ : AddChar K ℂ}
    {θ : Kˣ →* ℂˣ} (hθ : 1 ≤ LocalConstants.depth θ) {b : K} (hb : IsLeadingElement ψ θ b) :
    IsLeadingElement (traceLift L ψ) (normPullback L θ) (algebraMap K L b) :=
  h.isLeadingElement_normPullback hθ hb

variable (L) in
theorem spec_normPullback_apply_eq_one {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ)
    (ha : conductorExponent θ ≤ 1) {u : Lˣ} (hu : u ∈ 𝒰[L] 1) : normPullback L θ u = 1 :=
  normPullback_apply_eq_one L hθ ha hu

/-! ## Statements: Tate's local constant (L0) -/

theorem spec_unitQuotientSum_eq_sum {m n : ℕ} (hmn : m ≤ n) {f : Kˣ → ℂ}
    (hf : ∀ u ∈ 𝒰[K] m, ∀ v ∈ 𝒰[K] n, f (u * v) = f u) {s : Finset Kˣ}
    (hs : Set.BijOn (QuotientGroup.mk : Kˣ → Kˣ ⧸ 𝒰[K] n) s
      (QuotientGroup.mk '' (𝒰[K] m : Set Kˣ))) :
    unitQuotientSum K m n f = ∑ u ∈ s, f u :=
  unitQuotientSum_eq_sum hmn hf hs

theorem spec_tateEpsilon_eq_tateGaussSum {θ : Kˣ →* ℂˣ} {ψ : AddChar K ℂ} {l : ℤ}
    (hθ : IsSmooth θ) (hψ : HasLevel ψ l) {c : Kˣ}
    (hc : 𝓋[K] (c : K) = (l - conductorExponent θ : ℤ)) :
    tateEpsilon θ ψ = tateGaussSum θ ψ c :=
  tateEpsilon_eq_tateGaussSum hθ hψ hc

theorem spec_tateEpsilon_of_conductorExponent_eq_zero {θ : Kˣ →* ℂˣ} {ψ : AddChar K ℂ} {l : ℤ}
    (hθ : IsSmooth θ) (ha : conductorExponent θ = 0) (hψ : HasLevel ψ l) {c : Kˣ}
    (hc : 𝓋[K] (c : K) = l) :
    tateEpsilon θ ψ = ((θ c)⁻¹ : ℂˣ) :=
  tateEpsilon_of_conductorExponent_eq_zero hθ ha hψ hc

theorem spec_tateEpsilon_mulShift {θ : Kˣ →* ℂˣ} {ψ : AddChar K ℂ} {l : ℤ} (hθ : IsSmooth θ)
    (hψ : HasLevel ψ l) (β : Kˣ) :
    tateEpsilon θ (ψ.mulShift β) = θ β * tateEpsilon θ ψ :=
  tateEpsilon_mulShift hθ hψ β

theorem spec_tateEpsilon_ne_zero {θ : Kˣ →* ℂˣ} {ψ : AddChar K ℂ} {l : ℤ} (hθ : IsSmooth θ)
    (hψ : HasLevel ψ l) : tateEpsilon θ ψ ≠ 0 :=
  tateEpsilon_ne_zero hθ hψ

theorem spec_norm_tateEpsilon {θ : Kˣ →* ℂˣ} {ψ : AddChar K ℂ} {l : ℤ} (hθ : IsSmooth θ)
    (hψ : HasLevel ψ l) (h : ∀ x, ‖(θ x : ℂ)‖ = 1) : ‖tateEpsilon θ ψ‖ = 1 :=
  norm_tateEpsilon hθ hψ h

/-! ## Statements: stationary phase and Deligne's twisting formula (L0) -/

theorem spec_tateEpsilon_eq_unitQuotientSum {θ : Kˣ →* ℂˣ} {ψ : AddChar K ℂ} {l : ℤ}
    (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) {c : Kˣ} (hc : IsLeadingElement ψ θ c) :
    tateEpsilon θ ψ =
      (((Nat.card 𝓀[K] : ℝ) ^
        ((conductorExponent θ : ℝ) / 2 - ((conductorExponent θ + 1) / 2 : ℕ)) : ℝ) : ℂ) *
        unitQuotientSum K (conductorExponent θ / 2) ((conductorExponent θ + 1) / 2)
          (fun u ↦ ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ψ ((c * u : Kˣ) : K)) :=
  tateEpsilon_eq_unitQuotientSum hψ ha hc

theorem spec_conductorExponent_mul_of_le_half {θ β : Kˣ →* ℂˣ} (ha : 2 ≤ conductorExponent θ)
    (hβ : IsSmooth β) (hβ' : conductorExponent β ≤ conductorExponent θ / 2) :
    conductorExponent (θ * β) = conductorExponent θ :=
  conductorExponent_mul_of_le_half ha hβ hβ'

theorem spec_IsLeadingElement_mul_of_le_half {θ β : Kˣ →* ℂˣ} {ψ : AddChar K ℂ}
    (ha : 2 ≤ conductorExponent θ) {c : K} (hc : IsLeadingElement ψ θ c) (hβ : IsSmooth β)
    (hβ' : conductorExponent β ≤ conductorExponent θ / 2) : IsLeadingElement ψ (θ * β) c :=
  hc.mul_of_le_half ha hβ hβ'

theorem spec_tateEpsilon_mul_of_le_half {θ β : Kˣ →* ℂˣ} {ψ : AddChar K ℂ} {l : ℤ}
    (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) {c : Kˣ} (hc : IsLeadingElement ψ θ c)
    (hβ : IsSmooth β) (hβ' : conductorExponent β ≤ conductorExponent θ / 2) :
    tateEpsilon (θ * β) ψ = ((β c)⁻¹ : ℂˣ) * tateEpsilon θ ψ :=
  tateEpsilon_mul_of_le_half hψ ha hc hβ hβ'

end L0

/-! ## Axiom guards (F0)

Each guard expects exactly the standard axioms it uses. -/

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

/--
info: 'LocalConstants.StickelbergerFactorization.val_traceGaussSum_eq_sum_fract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StickelbergerFactorization.val_traceGaussSum_eq_sum_fract

/--
info: 'LocalConstants.StickelbergerFactorization.multiplicity_traceGaussSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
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

/--
info: 'LocalConstants.OddBernoulliNonvanishing.bernoulliOne_ne_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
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

/-! ## Axiom guards (L0)

To be enabled at the proof gate of the local part. -/

-- /-- info: 'LocalConstants.oddBernoulliNonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms oddBernoulliNonvanishing

-- /-- info: 'LocalConstants.mem_unitFiltration_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mem_unitFiltration_zero

-- /-- info: 'LocalConstants.mem_unitFiltration_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mem_unitFiltration_of_pos

-- /-- info: 'LocalConstants.zero_le_normalizedValuation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms zero_le_normalizedValuation_iff

-- /-- info: 'LocalConstants.mem_maximalIdeal_pow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms mem_maximalIdeal_pow_iff

-- /-- info: 'LocalConstants.exists_normalizedValuation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_normalizedValuation_eq

-- /-- info: 'LocalConstants.eq_normalizedValuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms eq_normalizedValuation

-- /-- info: 'LocalConstants.relIndex_unitFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms relIndex_unitFiltration

-- /-- info: 'LocalConstants.relIndex_unitFiltration_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms relIndex_unitFiltration_zero

-- /-- info: 'LocalConstants.existsUnique_eq_zpow_mul_rootsOfUnity_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms existsUnique_eq_zpow_mul_rootsOfUnity_mul

-- /-- info: 'LocalConstants.eq_one_of_pow_eq_one_of_mem_unitFiltration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms eq_one_of_pow_eq_one_of_mem_unitFiltration

-- /-- info: 'LocalConstants.exists_isNonarchimedeanLocalField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_isNonarchimedeanLocalField

-- /-- info: 'LocalConstants.ramificationIdx_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms ramificationIdx_pos

-- /-- info: 'LocalConstants.normalizedValuation_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms normalizedValuation_algebraMap

-- /-- info: 'LocalConstants.exists_card_residueField_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_card_residueField_eq_pow

-- /-- info: 'LocalConstants.normalizedValuation_algEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms normalizedValuation_algEquiv

-- /-- info: 'LocalConstants.map_algebraMap_unitFiltration_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms map_algebraMap_unitFiltration_le

-- /-- info: 'LocalConstants.IsTame.map_trace_primeZPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsTame.map_trace_primeZPow

-- /-- info: 'LocalConstants.exists_norm_one_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_norm_one_add_eq

-- /-- info: 'LocalConstants.map_norm_unitFiltration_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms map_norm_unitFiltration_le

-- /-- info: 'LocalConstants.ramificationIdx_mul_ramificationIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms ramificationIdx_mul_ramificationIdx

-- /-- info: 'LocalConstants.isTame_iff_of_tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms isTame_iff_of_tower

-- /-- info: 'LocalConstants.IsTame.of_sup_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsTame.of_sup_eq_top

-- /--
-- info: 'LocalConstants.irreducible_X_pow_sub_C_of_normalizedValuation_eq_one' depends on axioms: [propext,
--  Classical.choice,
--  Quot.sound]
-- -/
-- #guard_msgs in
-- #print axioms irreducible_X_pow_sub_C_of_normalizedValuation_eq_one

-- /-- info: 'LocalConstants.finrank_eq_of_pow_eq_uniformizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms finrank_eq_of_pow_eq_uniformizer

-- /-- info: 'LocalConstants.ramificationIdx_eq_of_pow_eq_uniformizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms ramificationIdx_eq_of_pow_eq_uniformizer

-- /-- info: 'LocalConstants.card_residueField_eq_of_pow_eq_uniformizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms card_residueField_eq_of_pow_eq_uniformizer

-- /--
-- info: 'LocalConstants.normalizedValuation_eq_one_of_pow_eq_uniformizer' depends on axioms: [propext,
--  Classical.choice,
--  Quot.sound]
-- -/
-- #guard_msgs in
-- #print axioms normalizedValuation_eq_one_of_pow_eq_uniformizer

-- /-- info: 'LocalConstants.isTame_iff_of_pow_eq_uniformizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms isTame_iff_of_pow_eq_uniformizer

-- /--
-- info: 'LocalConstants.isGalois_and_exists_generator_of_pow_eq_uniformizer' depends on axioms: [propext,
--  Classical.choice,
--  Quot.sound]
-- -/
-- #guard_msgs in
-- #print axioms isGalois_and_exists_generator_of_pow_eq_uniformizer

-- /-- info: 'LocalConstants.trace_zpow_eq_zero_of_pow_eq_uniformizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms trace_zpow_eq_zero_of_pow_eq_uniformizer

-- /-- info: 'LocalConstants.isSmooth_iff_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms isSmooth_iff_continuous

-- /-- info: 'LocalConstants.IsSmooth.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsSmooth.mul

-- /-- info: 'LocalConstants.IsSmooth.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsSmooth.inv

-- /-- info: 'LocalConstants.conductorExponent_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms conductorExponent_le_iff

-- /-- info: 'LocalConstants.conductorExponent_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms conductorExponent_inv

-- /-- info: 'LocalConstants.conductorExponent_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms conductorExponent_mul_le

-- /-- info: 'LocalConstants.conductorExponent_mul_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms conductorExponent_mul_of_ne

-- /-- info: 'LocalConstants.existsUnique_character_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms existsUnique_character_extension

-- /-- info: 'LocalConstants.HasLevel.level_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms HasLevel.level_eq

-- /-- info: 'LocalConstants.exists_hasLevel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_hasLevel_iff

-- /-- info: 'LocalConstants.exists_hasLevel_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_hasLevel_one

-- /-- info: 'LocalConstants.HasLevel.mulShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms HasLevel.mulShift

-- /-- info: 'LocalConstants.exists_isLeadingElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_isLeadingElement

-- /-- info: 'LocalConstants.IsLeadingElement.normalizedValuation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsLeadingElement.normalizedValuation_eq

-- /-- info: 'LocalConstants.IsLeadingElement.isLeadingElement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsLeadingElement.isLeadingElement_iff

-- /-- info: 'LocalConstants.exists_character_of_isLeadingElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms exists_character_of_isLeadingElement

-- /-- info: 'LocalConstants.IsTame.hasLevel_traceLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsTame.hasLevel_traceLift

-- /-- info: 'LocalConstants.IsSmooth.normPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsSmooth.normPullback

-- /-- info: 'LocalConstants.IsTame.depth_normPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsTame.depth_normPullback

-- /-- info: 'LocalConstants.normPullback_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms normPullback_apply_eq

-- /-- info: 'LocalConstants.IsTame.isLeadingElement_normPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsTame.isLeadingElement_normPullback

-- /-- info: 'LocalConstants.normPullback_apply_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms normPullback_apply_eq_one

-- /-- info: 'LocalConstants.unitQuotientSum_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms unitQuotientSum_eq_sum

-- /-- info: 'LocalConstants.tateEpsilon_eq_tateGaussSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms tateEpsilon_eq_tateGaussSum

-- /-- info: 'LocalConstants.tateEpsilon_of_conductorExponent_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms tateEpsilon_of_conductorExponent_eq_zero

-- /-- info: 'LocalConstants.tateEpsilon_mulShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms tateEpsilon_mulShift

-- /-- info: 'LocalConstants.tateEpsilon_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms tateEpsilon_ne_zero

-- /-- info: 'LocalConstants.norm_tateEpsilon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms norm_tateEpsilon

-- /-- info: 'LocalConstants.tateEpsilon_eq_unitQuotientSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms tateEpsilon_eq_unitQuotientSum

-- /-- info: 'LocalConstants.conductorExponent_mul_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms conductorExponent_mul_of_le_half

-- /-- info: 'LocalConstants.IsLeadingElement.mul_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms IsLeadingElement.mul_of_le_half

-- /-- info: 'LocalConstants.tateEpsilon_mul_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
-- #guard_msgs in
-- #print axioms tateEpsilon_mul_of_le_half

/-! ## Non-vacuity

`LocalConstantsTests.nonempty_stickelbergerData_two` (in `Tests.lean`) constructs a
`StickelbergerData` for `K = 𝔽₂`; existence in general is
`spec_StickelbergerData_exists_of_isPrime`. -/
