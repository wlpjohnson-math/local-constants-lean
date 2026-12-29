module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.NumberTheory.AddCharacter.Trace
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic
public import LocalConstants.Finite.Lifting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.IntegralDomain

/-!
# Gauss sums over extensions of finite fields

Let `K / k` be an extension of finite fields, `ψ` an additive character of `k` and `ρ` a
multiplicative character of `K`. We define

* `LocalConstants.traceLift K ψ = ψ ∘ Tr_{K/k}`, an additive character of `K`;
* `LocalConstants.normLift K η = η ∘ N_{K/k}`, a multiplicative character of `K`, for a
  multiplicative character `η` of `k`;
* `LocalConstants.traceGaussSum ψ ρ = ∑_{x ∈ Kˣ} ρ(x) ψ(Tr_{K/k} x)`, Mathlib's `gaussSum` of `ρ`
  and `ψ ∘ Tr_{K/k}`.

The characters take values in a commutative ring `R`: in the applications, `ℂ` or the ring of
integers of a cyclotomic field. The canonical additive character of `k`, attached to a primitive
`p`-th root of unity `ζ`, is Mathlib's `AddChar.traceChar k hζ`, that is `x ↦ ζ ^ Tr_{k/𝔽_p}(x)`.

## Main statements

* scaling of the additive character, invariance under Frobenius, the action of ring homomorphisms,
  the absolute value;
* pure Gauss sums: the evaluation for characters trivial on a subfield of index two, and
  Stickelberger's evaluation in the semiprimitive case.

## References

* B. C. Berndt, R. J. Evans, K. S. Williams, *Gauss and Jacobi sums*, Chapters 1 and 11.
-/

@[expose] public section

open AddChar

namespace LocalConstants

section Defs

variable {k : Type*} [Field k] (K : Type*) [Field K] [Algebra k K] {R : Type*} [CommRing R]

/-- The additive character `ψ ∘ Tr_{K/k}` of `K`, for an additive character `ψ` of `k`. -/
noncomputable def traceLift (ψ : AddChar k R) : AddChar K R :=
  ψ.compAddMonoidHom (Algebra.trace k K).toAddMonoidHom

/-- The multiplicative character `η ∘ N_{K/k}` of `K`, for a multiplicative character `η` of
`k`. -/
noncomputable def normLift [FiniteDimensional k K] (η : MulChar k R) : MulChar K R where
  toFun x := η (Algebra.norm k x)
  map_one' := by simp
  map_mul' x y := by simp
  map_nonunit' x hx := by
    have hx0 : x = 0 := by simpa using hx
    rw [hx0, Algebra.norm_zero, MulChar.map_zero]

variable {K}

/-- The Gauss sum `G_ψ(ρ) = ∑_{x ∈ Kˣ} ρ(x) ψ(Tr_{K/k} x)` of a multiplicative character `ρ` of `K`
and an additive character `ψ` of the subfield `k`. Since `ρ(0) = 0`, it is Mathlib's `gaussSum` of
`ρ` and `ψ ∘ Tr_{K/k}`; see `traceGaussSum_eq_sum_units`. -/
noncomputable def traceGaussSum [Fintype K] (ψ : AddChar k R) (ρ : MulChar K R) : R :=
  gaussSum ρ (traceLift K ψ)

end Defs

/-- Transitivity of the norm: `(η ∘ N_{F/k}) ∘ N_{K/F} = η ∘ N_{K/k}` for a tower `K / F / k`. -/
theorem normLift_normLift {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F]
    [Algebra F K] [Algebra k K] [IsScalarTower k F K] [FiniteDimensional k F]
    [FiniteDimensional F K] [FiniteDimensional k K] {R : Type*} [CommRing R] (η : MulChar k R) :
    normLift K (normLift F η) = normLift K η := by
  refine MulChar.ext fun x ↦ ?_
  exact congrArg η (Algebra.norm_norm (R := k) (S := F))

/-- A nontrivial additive character stays nontrivial after composition with the trace of an
extension of finite fields. -/
private lemma traceLift_ne_one {k K R : Type*} [Field k] [Field K] [Finite K] [Algebra k K]
    [CommRing R] {ψ : AddChar k R} (hψ : ψ ≠ 1) : traceLift K ψ ≠ 1 := by
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨x, rfl⟩ := Algebra.trace_surjective k K a
  exact AddChar.ne_one_iff.2 ⟨x, ha⟩

section Basic

variable {k : Type*} [Field k] {K : Type*} [Field K] [Fintype K] [Algebra k K]
  {R : Type*} [CommRing R]

/-- The Gauss sum as a sum over `Kˣ`, as it is written in the literature. -/
theorem traceGaussSum_eq_sum_units [DecidableEq K] (ψ : AddChar k R) (ρ : MulChar K R) :
    traceGaussSum ψ ρ = ∑ x : Kˣ, ρ x * ψ (Algebra.trace k K x) := by
  refine (Fintype.sum_of_injective (Units.val : Kˣ → K) Units.val_injective
    (fun x ↦ ρ x * ψ (Algebra.trace k K x)) (fun x ↦ ρ x * ψ (Algebra.trace k K x))
    (fun x hx ↦ ?_) fun _ ↦ rfl).symm
  have : x = 0 := by
    by_contra h
    exact hx ⟨Units.mk0 x h, rfl⟩
  rw [this, MulChar.map_zero, zero_mul]

/-- Transitivity of the trace: for a tower `K / F / k`, the Gauss sum of `ρ` with respect to
`ψ ∘ Tr_{F/k}` is the Gauss sum with respect to `ψ`. -/
theorem traceGaussSum_traceLift (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (ψ : AddChar k R) (ρ : MulChar K R) :
    traceGaussSum (traceLift F ψ) ρ = traceGaussSum ψ ρ := by
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have : Finite F := Finite.of_injective _ (algebraMap F K).injective
  have : Module.Finite k F := Module.Finite.of_finite
  have : Module.Finite F K := Module.Finite.of_finite
  have h : traceLift K (traceLift F ψ) = traceLift K ψ :=
    DFunLike.ext _ _ fun x ↦ congrArg ψ (Algebra.trace_trace (R := k) (S := F) x)
  rw [traceGaussSum, h, traceGaussSum]

/-- **Scaling**: `G_{ψ(c ·)}(ρ) = ρ(c)⁻¹ G_ψ(ρ)` for `c ∈ kˣ`. -/
theorem traceGaussSum_mulShift (ψ : AddChar k R) (ρ : MulChar K R) (c : kˣ) :
    traceGaussSum (ψ.mulShift c) ρ = ρ⁻¹ (algebraMap k K c) * traceGaussSum ψ ρ := by
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, (u : K) = algebraMap k K c :=
    ⟨Units.map (algebraMap k K : k →* K) c, rfl⟩
  have h : traceLift K (ψ.mulShift c) = (traceLift K ψ).mulShift u := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    change ψ (c * Algebra.trace k K x) = ψ (Algebra.trace k K (u * x))
    rw [hu, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hinv : ρ⁻¹ (u : K) * ρ (u : K) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe]
  rw [traceGaussSum, h, traceGaussSum, ← hu,
    ← gaussSum_mulShift ρ (traceLift K ψ) u, ← mul_assoc, hinv, one_mul]

/-- **Relative Frobenius**: `G_ψ(ρ ^ q) = G_ψ(ρ)` with `q = |k|`. -/
theorem traceGaussSum_pow_card (ψ : AddChar k R) (ρ : MulChar K R) :
    traceGaussSum ψ (ρ ^ Nat.card k) = traceGaussSum ψ ρ := by
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have := Fintype.ofFinite k
  have hq : Nat.card k ≠ 0 := Nat.card_pos.ne'
  have happ : ∀ x, (ρ ^ Nat.card k) x = ρ (FiniteField.frobeniusAlgEquivOfAlgebraic k K x) := by
    intro x
    rw [MulChar.pow_apply' _ hq, ← map_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
      Nat.card_eq_fintype_card]
  refine Fintype.sum_equiv (FiniteField.frobeniusAlgEquivOfAlgebraic k K).toEquiv _ _ fun x ↦ ?_
  rw [happ]
  exact congrArg (fun t ↦ ρ (FiniteField.frobeniusAlgEquivOfAlgebraic k K x) * ψ t)
    (Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic k K) x).symm

/-- **Absolute Frobenius**: `G_{ψ₀}(ρ ^ p) = G_{ψ₀}(ρ)` for the canonical additive character
`ψ₀ = ζ ^ Tr_{k/𝔽_p}` of `k`. -/
theorem traceGaussSum_traceChar_pow {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] {ζ : R}
    (hζ : IsPrimitiveRoot ζ p) (ρ : MulChar K R) :
    traceGaussSum (traceChar k hζ) (ρ ^ p) = traceGaussSum (traceChar k hζ) ρ := by
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let : Algebra (ZMod p) K := ((algebraMap k K).comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (ZMod p) k := Module.Finite.of_finite
  have : Module.Finite k K := Module.Finite.of_finite
  have h : traceLift K (traceChar k hζ) = traceChar K hζ := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    change traceChar k hζ (Algebra.trace k K x) = traceChar K hζ x
    rw [traceChar_apply, traceChar_apply, Algebra.trace_trace]
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hσ : ∀ x, FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K x = x ^ p := fun x ↦ by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  rw [traceGaussSum, traceGaussSum, h]
  refine Fintype.sum_equiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K).toEquiv _ _
    fun x ↦ ?_
  change (ρ ^ p) x * traceChar K hζ x =
    ρ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K x) *
      traceChar K hζ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K x)
  rw [hσ, traceChar_apply_pow, MulChar.pow_apply' _ hp, map_pow]

/-- Every nontrivial additive character of a finite field `k` is `ψ₀(c ·)` for a unique `c ∈ kˣ`,
where `ψ₀` is the canonical character. -/
theorem existsUnique_eq_mulShift_traceChar [Finite k] [IsDomain R] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) k] {ζ : R} (hζ : IsPrimitiveRoot ζ p) {ψ : AddChar k R} (hψ : ψ ≠ 1) :
    ∃! c : kˣ, ψ = (traceChar k hζ).mulShift c := by
  have := Fintype.ofFinite k
  have : Module.Finite (ZMod p) k := Module.Finite.of_finite
  have hprim : (traceChar k hζ).IsPrimitive := isPrimitive_traceChar hζ
  have hinj : Function.Injective (traceChar k hζ).mulShift :=
    AddChar.to_mulShift_inj_of_isPrimitive hprim
  -- there are at most `|k|` characters, by linear independence
  let F := FractionRing R
  let ι : AddChar k R → (Multiplicative k →* F) := fun χ ↦
    (algebraMap R F : R →* F).comp χ.toMonoidHom
  have hι : Function.Injective ι := fun χ χ' e ↦ DFunLike.ext _ _ fun x ↦
    IsFractionRing.injective R F (DFunLike.congr_fun e (Multiplicative.ofAdd x))
  have hli : LinearIndependent F fun χ : AddChar k R ↦ (ι χ : Multiplicative k → F) :=
    (linearIndependent_monoidHom (Multiplicative k) F).comp ι hι
  have : Finite (AddChar k R) := hli.finite
  have := Fintype.ofFinite (AddChar k R)
  have hcard : Fintype.card (AddChar k R) ≤ Fintype.card k := by
    refine hli.fintype_card_le_finrank.trans ?_
    rw [Module.finrank_pi]
    exact le_of_eq (Fintype.card_congr Multiplicative.toAdd)
  have hsurj : Function.Surjective (traceChar k hζ).mulShift :=
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) hcard⟩).surjective
  obtain ⟨c, hc⟩ := hsurj ψ
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hψ (by rw [← hc, AddChar.mulShift_zero])
  refine ⟨Units.mk0 c hc0, hc.symm, fun d hd ↦ Units.ext (hinj ?_)⟩
  rw [Units.val_mk0, hc, ← hd]

/-- The Gauss sum of the trivial character is `-1`. -/
theorem traceGaussSum_one [IsDomain R] {ψ : AddChar k R} (hψ : ψ ≠ 1) :
    traceGaussSum ψ (1 : MulChar K R) = -1 := by
  classical
  have h := AddChar.sum_eq_zero_of_ne_one (traceLift_ne_one (K := K) hψ)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K)), AddChar.map_zero_eq_one] at h
  rw [traceGaussSum, gaussSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K)),
    MulChar.map_zero, zero_mul, add_zero, ← eq_neg_of_add_eq_zero_left h]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [MulChar.one_apply (isUnit_iff_ne_zero.2 (Finset.ne_of_mem_erase hx)), one_mul]

/-- A ring homomorphism acts on a Gauss sum through the values of the two characters. -/
theorem map_traceGaussSum {R' : Type*} [CommRing R'] (σ : R →+* R') (ψ : AddChar k R)
    (ρ : MulChar K R) :
    σ (traceGaussSum ψ ρ) = traceGaussSum (σ.toMonoidHom.compAddChar ψ) (ρ.ringHomComp σ) := by
  simp only [traceGaussSum, gaussSum, map_sum, map_mul]
  rfl

/-- **Galois action**: if `σ` fixes the values of `ψ` and raises the values of `ρ` to the power
`u`, then `σ (G_ψ(ρ)) = G_ψ(ρ ^ u)`. -/
theorem map_traceGaussSum_eq_pow (σ : R →+* R) {ψ : AddChar k R} {ρ : MulChar K R} (u : ℕ)
    (hψ : ∀ y, σ (ψ y) = ψ y) (hρ : ∀ x : Kˣ, σ (ρ x) = ρ x ^ u) :
    σ (traceGaussSum ψ ρ) = traceGaussSum ψ (ρ ^ u) := by
  have h1 : σ.toMonoidHom.compAddChar ψ = ψ := DFunLike.ext _ _ hψ
  have h2 : ρ.ringHomComp σ = ρ ^ u := MulChar.ext fun x ↦ by
    rw [MulChar.pow_apply_coe, MulChar.ringHomComp_apply, hρ]
  rw [map_traceGaussSum, h1, h2]

/-- **Absolute value**: `G_ψ(ρ) * conj (G_ψ(ρ)) = q ^ n` with `q = |k|` and `n = [K : k]`, for
nontrivial `ρ` and `ψ`. -/
theorem traceGaussSum_mul_conj {ψ : AddChar k ℂ} {ρ : MulChar K ℂ} (hψ : ψ ≠ 1) (hρ : ρ ≠ 1) :
    traceGaussSum ψ ρ * starRingEnd ℂ (traceGaussSum ψ ρ) =
      (Nat.card k : ℂ) ^ Module.finrank k K := by
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have : Module.Finite k K := Module.Finite.of_finite
  have hprim : (traceLift K ψ).IsPrimitive := AddChar.IsPrimitive.of_ne_one (traceLift_ne_one hψ)
  have hconj : starRingEnd ℂ (gaussSum ρ (traceLift K ψ)) =
      gaussSum ρ⁻¹ (traceLift K ψ)⁻¹ := by
    simp only [gaussSum, map_sum, map_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    · exact MulChar.star_apply' ρ x
    · rw [AddChar.inv_apply, AddChar.map_neg_eq_conj]
  rw [traceGaussSum, hconj, gaussSum_mul_gaussSum_eq_card hρ hprim, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := k), Nat.cast_pow]

end Basic

/-! ### Pure Gauss sums -/

section Pure

variable {k : Type*} [Field k] {K : Type*} [Field K] [Fintype K] [Algebra k K]
  {R : Type*} [CommRing R] [IsDomain R]

/-- **Characters trivial on a subfield of index two.** Let `[K : k] = 2` and `Q = |k|`. If `ρ ≠ 1`
is trivial on `kˣ` and `ψ ≠ 1`, then `G_ψ(ρ) = Q ρ(z)` for every `z ≠ 0` with
`Tr_{K/k}(z) = 0`. -/
theorem traceGaussSum_of_finrank_eq_two (hK : Module.finrank k K = 2) {ψ : AddChar k R}
    (hψ : ψ ≠ 1) {ρ : MulChar K R} (hρ : ρ ≠ 1) (hρk : ∀ c : kˣ, ρ (algebraMap k K c) = 1)
    {z : K} (hz : z ≠ 0) (hz' : Algebra.trace k K z = 0) :
    traceGaussSum ψ ρ = Nat.card k * ρ z := by
  classical
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have := Fintype.ofFinite k
  have : Module.Finite k K := Module.Finite.of_finite
  have htr : ∀ (c : k) (x : K), Algebra.trace k K (algebraMap k K c * x) =
      c * Algebra.trace k K x := fun c x ↦ by rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hρc : ∀ (c : kˣ) (x : K), ρ (algebraMap k K c * x) = ρ x := fun c x ↦ by
    rw [map_mul, hρk, one_mul]
  have hinj := (algebraMap k K).injective
  -- the kernel of the trace is the line through `z`
  have hker : ∀ x : K, Algebra.trace k K x = 0 → ∃ c : k, algebraMap k K c * z = x := by
    intro x hx
    have hsurj : Function.Surjective (Algebra.trace k K) := Algebra.trace_surjective k K
    have hdim : Module.finrank k (LinearMap.ker (Algebra.trace k K)) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (Algebra.trace k K)
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hK] at h
      omega
    have hz0 : (⟨z, hz'⟩ : LinearMap.ker (Algebra.trace k K)) ≠ 0 := fun h ↦
      hz (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hz0).1 hdim ⟨x, hx⟩
    exact ⟨c, by rw [← Algebra.smul_def]; exact congrArg Subtype.val hc⟩
  -- the quotient `Kˣ / kˣ` consists of the class of `z` and the elements of trace one
  set H : Subgroup Kˣ := (Units.map (algebraMap k K : k →* K)).range with hH
  have hρH : H ≤ ρ.toUnitHom.ker := by
    rintro _ ⟨c, rfl⟩
    refine Units.ext ?_
    rw [MulChar.coe_toUnitHom]
    exact hρk c
  let χ : Kˣ ⧸ H →* R := (Units.coeHom R).comp (QuotientGroup.lift H ρ.toUnitHom hρH)
  have hχ : ∀ u : Kˣ, χ u = ρ u := fun u ↦ MulChar.coe_toUnitHom ρ u
  have hχ1 : χ ≠ 1 := by
    intro h
    refine hρ (MulChar.ext fun u ↦ ?_)
    rw [← hχ, h, MulChar.one_apply_coe, MonoidHom.one_apply]
  have hsum0 : ∑ g : Kˣ ⧸ H, χ g = 0 := by
    have h := sum_hom_units_eq_zero χ hχ1
    exact h
  -- the representatives
  have hmk : ∀ u v : Kˣ, (u : Kˣ ⧸ H) = v ↔ ∃ c : kˣ, (v : K) = algebraMap k K c * u := by
    intro u v
    rw [QuotientGroup.eq]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have := congrArg (fun w : Kˣ ↦ ((u * w : Kˣ) : K)) hc
      simpa [mul_comm] using this.symm
    · rintro ⟨c, hc⟩
      refine ⟨c, Units.ext ?_⟩
      change algebraMap k K c = ((u⁻¹ * v : Kˣ) : K)
      rw [Units.val_mul, hc, mul_comm (algebraMap k K c), Units.inv_mul_cancel_left]
  let T := {y : K // Algebra.trace k K y = 1}
  have hT : ∀ y : T, (y : K) ≠ 0 := fun y h ↦ by
    have := y.property
    rw [h, map_zero] at this
    exact zero_ne_one this
  let e : Option T → Kˣ ⧸ H := fun o ↦
    o.elim (Units.mk0 z hz : Kˣ) fun y ↦ (Units.mk0 (y : K) (hT y) : Kˣ)
  have he : Function.Bijective e := by
    constructor
    · rintro (_ | y) (_ | y') h
      · rfl
      · obtain ⟨c, hc⟩ := (hmk _ _).1 h
        have := congrArg (Algebra.trace k K) hc
        rw [Units.val_mk0, Units.val_mk0, htr, hz', mul_zero, y'.property] at this
        exact absurd this one_ne_zero
      · obtain ⟨c, hc⟩ := (hmk _ _).1 h
        have := congrArg (Algebra.trace k K) hc
        rw [Units.val_mk0, Units.val_mk0, htr, hz', y.property, mul_one] at this
        exact absurd this.symm c.ne_zero
      · obtain ⟨c, hc⟩ := (hmk _ _).1 h
        have h1 := congrArg (Algebra.trace k K) hc
        rw [Units.val_mk0, Units.val_mk0, htr, y.property, y'.property, mul_one] at h1
        rw [Units.val_mk0, Units.val_mk0, ← h1, map_one, one_mul] at hc
        exact congrArg some (Subtype.ext hc.symm)
    · intro g
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
      by_cases hu : Algebra.trace k K u = 0
      · obtain ⟨c, hc⟩ := hker u hu
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [map_zero, zero_mul] at hc
          exact u.ne_zero hc.symm
        exact ⟨none, (hmk _ _).2 ⟨Units.mk0 c hc0, hc.symm⟩⟩
      · have hy : Algebra.trace k K (algebraMap k K (Algebra.trace k K u)⁻¹ * u) = 1 := by
          rw [htr, inv_mul_cancel₀ hu]
        refine ⟨some ⟨_, hy⟩, (hmk _ _).2 ⟨Units.mk0 _ hu, ?_⟩⟩
        rw [Units.val_mk0, Units.val_mk0, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one,
          one_mul]
  have hS : ∑ y : T, ρ (y : K) = -ρ z := by
    have h := Fintype.sum_bijective e he (fun o ↦ χ (e o)) χ fun _ ↦ rfl
    rw [hsum0, Fintype.sum_option] at h
    simp only [e, Option.elim_none, Option.elim_some, hχ, Units.val_mk0] at h
    exact eq_neg_of_add_eq_zero_right h
  -- the two parts of the Gauss sum
  have h0 : ∑ x with Algebra.trace k K x = 0, ρ x * ψ (Algebra.trace k K x) =
      ∑ c : kˣ, ρ z := by
    have himg : Finset.univ.image (fun c : kˣ ↦ algebraMap k K c * z) ⊆
        Finset.univ.filter (fun x ↦ Algebra.trace k K x = 0) := by
      refine Finset.image_subset_iff.2 fun c _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [htr, hz', mul_zero]
    rw [← Finset.sum_subset himg, Finset.sum_image]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [htr, hz', mul_zero, AddChar.map_zero_eq_one, mul_one, hρc]
    · exact fun c _ d _ h ↦ Units.ext (hinj (mul_right_cancel₀ hz h))
    · intro x hx hx'
      have : x = 0 := by
        by_contra hx0
        obtain ⟨c, hc⟩ := hker x (Finset.mem_filter.1 hx).2
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [map_zero, zero_mul] at hc
          exact hx0 hc.symm
        exact hx' (Finset.mem_image.2 ⟨Units.mk0 c hc0, Finset.mem_univ _, hc⟩)
      rw [this, MulChar.map_zero, zero_mul]
  have h1 : ∑ x with ¬Algebra.trace k K x = 0, ρ x * ψ (Algebra.trace k K x) =
      (∑ t : kˣ, ψ t) * ∑ y : T, ρ (y : K) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    symm
    refine Finset.sum_bij (fun (a : kˣ × T) _ ↦ algebraMap k K a.1 * (a.2 : K)) (fun a _ ↦ ?_)
      (fun a _ a' _ h ↦ ?_) (fun x hx ↦ ?_) (fun a _ ↦ ?_)
    · rw [Finset.mem_filter, htr, a.2.property, mul_one]
      exact ⟨Finset.mem_univ _, a.1.ne_zero⟩
    · have h1 := congrArg (Algebra.trace k K) h
      rw [htr, htr, a.2.property, a'.2.property, mul_one, mul_one] at h1
      rw [h1] at h
      exact Prod.ext (Units.ext h1) (Subtype.ext (mul_left_cancel₀
        (by simp) h))
    · have hu := (Finset.mem_filter.1 hx).2
      have hy : Algebra.trace k K (algebraMap k K (Algebra.trace k K x)⁻¹ * x) = 1 := by
        rw [htr, inv_mul_cancel₀ hu]
      refine ⟨(Units.mk0 _ hu, ⟨_, hy⟩), Finset.mem_univ _, ?_⟩
      change algebraMap k K (Algebra.trace k K x) * _ = x
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
    · rw [htr, a.2.property, mul_one, hρc, mul_comm]
  have hψsum : ∑ t : kˣ, ψ t = -1 := by
    have h := traceGaussSum_one (k := k) (K := k) hψ
    rw [traceGaussSum_eq_sum_units] at h
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans h
    rw [MulChar.one_apply_coe, one_mul, Algebra.trace_self_apply]
  have hcard : (Fintype.card kˣ : R) = Nat.card k - 1 := by
    rw [Fintype.card_units, Nat.card_eq_fintype_card, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [traceGaussSum, gaussSum]
  change ∑ x, ρ x * ψ (Algebra.trace k K x) = _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ Algebra.trace k K x = 0), h0, h1,
    hψsum, hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  ring

/-- In characteristic two, a nontrivial character trivial on a subfield of index two and of order
`Q` has Gauss sum `Q`. -/
theorem traceGaussSum_of_finrank_eq_two_of_charTwo [CharP k 2] (hK : Module.finrank k K = 2)
    {ψ : AddChar k R} (hψ : ψ ≠ 1) {ρ : MulChar K R} (hρ : ρ ≠ 1)
    (hρk : ∀ c : kˣ, ρ (algebraMap k K c) = 1) :
    traceGaussSum ψ ρ = Nat.card k := by
  have h : Algebra.trace k K 1 = 0 := by
    rw [← map_one (algebraMap k K), Algebra.trace_algebraMap, hK, nsmul_eq_mul, mul_one]
    exact CharTwo.two_eq_zero
  rw [traceGaussSum_of_finrank_eq_two hK hψ hρ hρk one_ne_zero h, map_one, mul_one]

/-- In odd characteristic, a nontrivial character `ρ` trivial on a subfield of index two and of
order `Q` has Gauss sum `-Q` if `(Q + 1) / ord(ρ)` is odd, and `Q` if it is even. -/
theorem traceGaussSum_of_finrank_eq_two_of_odd (hk : ringChar k ≠ 2)
    (hK : Module.finrank k K = 2) {ψ : AddChar k R} (hψ : ψ ≠ 1) {ρ : MulChar K R} (hρ : ρ ≠ 1)
    (hρk : ∀ c : kˣ, ρ (algebraMap k K c) = 1) :
    traceGaussSum ψ ρ =
      if Odd ((Nat.card k + 1) / orderOf ρ) then -(Nat.card k : R) else Nat.card k := by
  classical
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have := Fintype.ofFinite k
  have : Module.Finite k K := Module.Finite.of_finite
  set q := Fintype.card k with hq
  have hqcard : Nat.card k = q := Nat.card_eq_fintype_card
  have hqodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hk
  have hq1 : 1 < q := Fintype.one_lt_card
  have hKcard : Fintype.card K = q ^ 2 := by rw [Module.card_eq_pow_finrank (K := k), hK]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card,
      hKcard]
  obtain ⟨m, hm⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by rw [← Nat.sq_sub_sq, one_pow]
  have hsq : q ^ 2 - 1 = (2 * (m + 1)) * (q - 1) := by
    rw [hfac]
    congr 1
    omega
  -- the element of trace zero
  set z : Kˣ := g ^ (m + 1) with hz
  have hzq : (z : K) ^ (q - 1) = -1 := by
    have h1 : (z ^ (q - 1)) ^ 2 = 1 := by
      rw [hz, ← pow_mul, ← pow_mul, show (m + 1) * ((q - 1) * 2) = q ^ 2 - 1 by rw [hsq]; ring,
        ← hord, pow_orderOf_eq_one]
    have h2 : z ^ (q - 1) ≠ 1 := by
      rw [hz, ← pow_mul]
      intro h
      have h3 := orderOf_dvd_of_pow_eq_one h
      rw [hord, hsq] at h3
      have h4 := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) h3
      have h5 : 0 < (m + 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
      rw [mul_assoc] at h4
      omega
    have h1' : ((z : K) ^ (q - 1)) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
    refine (sq_eq_one_iff.1 h1').resolve_left fun h ↦ h2 (Units.ext ?_)
    rwa [Units.val_pow_eq_pow_val, Units.val_one]
  have htr : Algebra.trace k K z = 0 := by
    refine (algebraMap k K).injective ?_
    have hzq' : (z : K) ^ q = -z := by
      rw [← pow_sub_one_mul (by omega : q ≠ 0), hzq, neg_one_mul]
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hK, map_zero, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, pow_one, Nat.card_eq_fintype_card, ← hq, hzq',
      add_neg_cancel]
  rw [traceGaussSum_of_finrank_eq_two hK hψ hρ hρk z.ne_zero htr, hqcard]
  -- the value of `ρ` at `z`
  have hgk : ρ (g : K) ^ (q + 1) = 1 := by
    obtain ⟨c, hc⟩ : ∃ c : k, algebraMap k K c = (g : K) ^ (q + 1) := by
      refine ⟨Algebra.norm k (g : K), ?_⟩
      rw [FiniteField.algebraMap_norm_eq_pow, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, hKcard, ← hq, hfac, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact pow_ne_zero _ g.ne_zero hc.symm
    rw [← map_pow, ← hc]
    exact hρk (Units.mk0 c hc0)
  have hρg : orderOf (ρ (g : K)) = orderOf ρ := by
    refine orderOf_eq_orderOf_iff.2 fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [MulChar.eq_iff hg, MulChar.pow_apply' _ hn, MulChar.one_apply_coe]
  have hN : orderOf ρ ∣ q + 1 := hρg ▸ orderOf_dvd_of_pow_eq_one hgk
  have hρz : ρ (z : K) = ρ (g : K) ^ (m + 1) := by rw [hz, Units.val_pow_eq_pow_val, map_pow]
  obtain ⟨d, hd⟩ := hN
  have hN0 : 0 < orderOf ρ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul] at hd
    omega
  rw [hρz, show (q + 1) / orderOf ρ = d by rw [hd, Nat.mul_div_cancel_left _ hN0]]
  split_ifs with hodd
  · obtain ⟨e, he⟩ : 2 ∣ orderOf ρ := by
      have h2 : 2 ∣ orderOf ρ * d := ⟨m + 1, by rw [← hd]; omega⟩
      exact (Nat.prime_two.dvd_mul.1 h2).resolve_right hodd.not_two_dvd_nat
    have hζ : ρ (g : K) ^ e = -1 := by
      have h1 : (ρ (g : K) ^ e) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, ← he, ← hρg, pow_orderOf_eq_one]
      refine (sq_eq_one_iff.1 h1).resolve_left fun h ↦ ?_
      have h3 := orderOf_dvd_of_pow_eq_one h
      rw [hρg, he] at h3
      have h4 := Nat.le_of_dvd (by omega) h3
      omega
    have : m + 1 = e * d := by
      have : 2 * (m + 1) = 2 * (e * d) := by rw [← mul_assoc, ← he, ← hd]; omega
      omega
    rw [this, pow_mul, hζ, hodd.neg_one_pow, mul_neg_one]
  · obtain ⟨e, he⟩ := Nat.not_odd_iff_even.1 hodd
    have : m + 1 = orderOf ρ * e := by
      have : 2 * (m + 1) = 2 * (orderOf ρ * e) := by
        rw [show 2 * (orderOf ρ * e) = orderOf ρ * (e + e) by ring, ← he, ← hd]
        omega
      omega
    rw [this, pow_mul, ← hρg, pow_orderOf_eq_one, one_pow, mul_one]

/-- **Stickelberger's evaluation of semiprimitive Gauss sums.** Let `|K| = p ^ (2 t s)` and let
`ρ ≠ 1` be a character of `K` whose order `N` divides `p ^ t + 1`. Then the Gauss sum of `ρ` for any
nontrivial additive character of `𝔽_p` is `(-1) ^ (s - 1) p ^ (t s)` if `p = 2`, and
`(-1) ^ (s - 1 + s (p ^ t + 1) / N) p ^ (t s)` if `p` is odd. -/
theorem traceGaussSum_semiprimitive {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {t s : ℕ}
    (hK : Module.finrank (ZMod p) K = 2 * t * s) {ψ : AddChar (ZMod p) R} (hψ : ψ ≠ 1)
    {ρ : MulChar K R} (hρ : ρ ≠ 1) (hN : orderOf ρ ∣ p ^ t + 1) :
    traceGaussSum ψ ρ =
      (-1) ^ (if p = 2 then s - 1 else s - 1 + s * ((p ^ t + 1) / orderOf ρ)) *
        (p : R) ^ (t * s) := by
  classical
  have hp : p.Prime := Fact.out
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have hpos : 0 < 2 * t * s := hK ▸ Module.finrank_pos
  have ht : t ≠ 0 := by rintro rfl; simp at hpos
  have hs : s ≠ 0 := by rintro rfl; simp at hpos
  have h2t : 2 * t ≠ 0 := by omega
  -- the tower `𝔽_{p^t} ⊆ 𝔽_{p^{2t}} ⊆ K`
  let k₀ := GaloisField p t
  let F := GaloisField p (2 * t)
  have : Fintype k₀ := Fintype.ofFinite _
  have : Fintype F := Fintype.ofFinite _
  have hk₀ : Module.finrank (ZMod p) k₀ = t := GaloisField.finrank p ht
  have hF : Module.finrank (ZMod p) F = 2 * t := GaloisField.finrank p h2t
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := k₀) (L := F)
    (by rw [hk₀, hF]; exact dvd_mul_left _ _)
  obtain ⟨g'⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := K)
    (by rw [hF, hK]; exact dvd_mul_right _ _)
  let : Algebra k₀ F := f.toRingHom.toAlgebra
  let : Algebra F K := g'.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) k₀ F := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : IsScalarTower (ZMod p) F K := IsScalarTower.of_algebraMap_eq fun x ↦ (g'.commutes x).symm
  have : Module.Finite k₀ F := Module.Finite.of_finite
  have : Module.Finite F K := Module.Finite.of_finite
  have hk₀F : Module.finrank k₀ F = 2 := by
    have h := Module.finrank_mul_finrank (ZMod p) k₀ F
    rw [hk₀, hF] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht) (h.trans (mul_comm 2 t))
  have hFK : Module.finrank F K = s := by
    have h := Module.finrank_mul_finrank (ZMod p) F K
    rw [hF, hK] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * t) h
  have hcardk₀ : Nat.card k₀ = p ^ t := GaloisField.card p t ht
  have hcardF : Fintype.card F = p ^ (2 * t) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p _ h2t]
  have hfac : p ^ (2 * t) - 1 = (p ^ t + 1) * (p ^ t - 1) := by
    rw [mul_comm 2, pow_mul, ← Nat.sq_sub_sq, one_pow]
  -- descend `ρ` along the norm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  set h : Fˣ := Units.map (Algebra.norm F : K →* F) g with hh
  have hgen : ∀ x : Fˣ, x ∈ Subgroup.zpowers h := by
    intro x
    obtain ⟨y, rfl⟩ := FiniteField.unitsMap_norm_surjective F K x
    obtain ⟨n, rfl⟩ := hg y
    exact ⟨n, (map_zpow _ g n).symm⟩
  have hcardFu : Fintype.card Fˣ = p ^ (2 * t) - 1 := by rw [Fintype.card_units, hcardF]
  have hρgN : ρ (g : K) ^ orderOf ρ = 1 := by
    rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  have hρg : ρ (g : K) ^ Fintype.card Fˣ = 1 := by
    obtain ⟨d, hd⟩ := hN.trans (Dvd.intro (p ^ t - 1) hfac.symm)
    rw [hcardFu, hd, pow_mul, hρgN, one_pow]
  have hρu : IsUnit (ρ (g : K)) := g.isUnit.map ρ
  have hζ : hρu.unit ∈ rootsOfUnity (Fintype.card Fˣ) R := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hρg, Units.val_one])
  set ρ₀ : MulChar F R := MulChar.ofRootOfUnity hζ hgen with hρ₀
  have hρ₀h : ρ₀ (h : F) = ρ (g : K) := by
    rw [hρ₀, MulChar.ofRootOfUnity_spec, IsUnit.unit_spec]
  have hnorm : ∀ x : K, ρ x = ρ₀ (Algebra.norm F x) := by
    have : normLift K ρ₀ = ρ := (MulChar.eq_iff hg _ _).2 hρ₀h
    exact fun x ↦ (DFunLike.congr_fun this x).symm
  have hord : orderOf ρ₀ = orderOf ρ := by
    refine orderOf_eq_orderOf_iff.2 fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [MulChar.eq_iff hgen, MulChar.eq_iff hg, MulChar.pow_apply' _ hn, MulChar.pow_apply' _ hn,
      hρ₀h, MulChar.one_apply_coe, MulChar.one_apply_coe]
  have hρ₀1 : ρ₀ ≠ 1 := by
    rw [Ne, ← orderOf_eq_one_iff, hord, orderOf_eq_one_iff]
    exact hρ
  have hρ₀k : ∀ c : k₀ˣ, ρ₀ (algebraMap k₀ F c) = 1 := by
    intro c
    obtain ⟨u, hu⟩ : ∃ u : Fˣ, u = Units.map (algebraMap k₀ F : k₀ →* F) c := ⟨_, rfl⟩
    have huc : (u : F) = algebraMap k₀ F c := by rw [hu]; rfl
    have hu1 : u ^ (p ^ t - 1) = 1 := by
      have hc : c ^ (p ^ t - 1) = 1 := by
        rw [← hcardk₀, Nat.card_eq_fintype_card, ← Fintype.card_units, pow_card_eq_one]
      rw [hu, ← map_pow, hc, map_one]
    obtain ⟨n, hn⟩ := (IsOfFinOrder.mem_powers_iff_mem_zpowers (isOfFinOrder_of_finite h)).2
      (hgen u)
    have hdvd : p ^ t + 1 ∣ n := by
      have h1 : orderOf h ∣ n * (p ^ t - 1) := by
        refine orderOf_dvd_of_pow_eq_one ?_
        rw [pow_mul]
        change (h ^ n) = u at hn
        rw [hn, hu1]
      rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, hcardFu,
        hfac] at h1
      exact Nat.dvd_of_mul_dvd_mul_right
        (Nat.sub_pos_of_lt (Nat.one_lt_pow ht hp.one_lt)) h1
    obtain ⟨d, hd⟩ := hN.trans hdvd
    rw [← huc, ← hn, Units.val_pow_eq_pow_val, map_pow, hρ₀h, hd, pow_mul, hρgN, one_pow]
  -- the Gauss sum over `𝔽_{p^{2t}}`
  have hψF : traceLift F ψ ≠ 1 := traceLift_ne_one hψ
  have hψk : traceLift k₀ ψ ≠ 1 := traceLift_ne_one hψ
  have hlift : traceGaussSum ψ ρ = -(-gaussSum ρ₀ (traceLift F ψ)) ^ s := by
    rw [← hFK, ← Lifting.sum_apply_norm_mul_apply_trace ρ₀ _ hψF, traceGaussSum, gaussSum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hnorm x]
    exact congrArg _ (congrArg ψ (Algebra.trace_trace (R := ZMod p) (S := F) x).symm)
  have hdesc : gaussSum ρ₀ (traceLift F ψ) = traceGaussSum (traceLift k₀ ψ) ρ₀ := by
    rw [traceGaussSum_traceLift]
    rfl
  rw [hlift, hdesc]
  have hs1 : s - 1 + 1 = s := by omega
  have hsign : ∀ m : ℕ, -(-((-1 : R) ^ m * (p : R) ^ t)) ^ s =
      (-1) ^ (s - 1 + s * m) * (p : R) ^ (t * s) := by
    intro m
    have h1 : -(-((-1 : R) ^ m * (p : R) ^ t)) = (-1) ^ m * (p : R) ^ t := neg_neg _
    rw [neg_pow, neg_neg] at *
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, mul_comm s m]
    conv_lhs => rw [← hs1]
    rw [pow_succ (-1 : R) (s - 1), hs1]
    ring
  have hchar : ringChar k₀ = p := by
    have : CharP k₀ p := charP_of_injective_algebraMap (algebraMap (ZMod p) k₀).injective p
    exact ringChar.eq k₀ p
  split_ifs with h2
  · subst h2
    have : CharP k₀ 2 := ringChar.of_eq hchar
    rw [traceGaussSum_of_finrank_eq_two_of_charTwo hk₀F hψk hρ₀1 hρ₀k, hcardk₀, Nat.cast_pow]
    simpa using hsign 0
  · rw [traceGaussSum_of_finrank_eq_two_of_odd (by rwa [hchar]) hk₀F hψk hρ₀1 hρ₀k, hcardk₀, hord,
      Nat.cast_pow, ← hsign]
    congr 3
    split_ifs with hodd
    · rw [hodd.neg_one_pow, neg_one_mul]
    · rw [(Nat.not_odd_iff_even.1 hodd).neg_one_pow, one_mul]

end Pure

end LocalConstants
