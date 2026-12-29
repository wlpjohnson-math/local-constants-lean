module

public import LocalConstants.Finite.Digits
public import LocalConstants.Finite.GaussSum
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

/-- `val` is normalized: `v_𝔓(p) = 1`. -/
theorem val_natCast_self [NumberField E] (S : StickelbergerData p K E) :
    S.val (p : 𝓞 E) = 1 := by
  sorry

/-- The Teichmüller character generates the character group: every multiplicative character of `K`
is `ω ^ (-a)` for some integer `a`, which is unique modulo `|K| - 1` by `orderOf_ω`. -/
theorem exists_eq_zpow_neg [Finite K] (S : StickelbergerData p K E) (ρ : MulChar K (𝓞 E)) :
    ∃ a : ℤ, ρ = S.ω ^ (-a) := by
  sorry

variable [Fintype K]

/-- The choices exist for every prime `𝔓` above `p` of the cyclotomic field `ℚ(ζ_{pM})`, where
`M = |K| - 1`. -/
theorem exists_of_isPrime [Algebra (ZMod p) K] [NumberField E]
    [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] {𝔓 : Ideal (𝓞 E)} (h𝔓 : 𝔓.IsPrime)
    (hp : (p : 𝓞 E) ∈ 𝔓) :
    ∃ S : StickelbergerData p K E, S.𝔓 = 𝔓 := by
  sorry

section

variable (S : StickelbergerData p K E)

/-- The Teichmüller character has order `|K| - 1`. -/
theorem orderOf_ω : orderOf S.ω = Fintype.card K - 1 := by
  sorry

variable [Algebra (ZMod p) K] [NumberField E]
  [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E]

/-- For `u` prime to `M = |K| - 1` there is an automorphism `σ_u` of `ℤ[ζ_{pM}]` which fixes `ζ_p`
and raises the values of `ω` to the power `u`. -/
theorem exists_ringEquiv_pow {u : ℕ} (hu : u.Coprime (Fintype.card K - 1)) :
    ∃ σ : 𝓞 E ≃+* 𝓞 E, σ S.ζ = S.ζ ∧ ∀ x : Kˣ, σ (S.ω x) = S.ω x ^ u := by
  sorry

/-- The automorphisms fixing `ζ_p` act transitively on the primes of `ℚ(ζ_{pM})` above `p`: each of
them is `σ⁻¹(𝔓)` for such a `σ`. -/
theorem exists_eq_comap {𝔮 : Ideal (𝓞 E)} (h𝔮 : 𝔮.IsPrime) (hp : (p : 𝓞 E) ∈ 𝔮) :
    ∃ σ : 𝓞 E ≃+* 𝓞 E, σ S.ζ = S.ζ ∧ 𝔮 = S.𝔓.comap σ := by
  sorry

/-- Principal ideals supported above `p` are determined by valuations: if `x` and `y` divide powers
of `p`, then `(x) = (y)` if and only if `v_𝔓(σ x) = v_𝔓(σ y)` for every automorphism `σ` fixing
`ζ_p`. -/
theorem span_singleton_eq_iff_val {x y : 𝓞 E} {m : ℕ} (hx : x ∣ (p : 𝓞 E) ^ m)
    (hy : y ∣ (p : 𝓞 E) ^ m) :
    Ideal.span {x} = Ideal.span {y} ↔
      ∀ σ : 𝓞 E ≃+* 𝓞 E, σ S.ζ = S.ζ → S.val (σ x) = S.val (σ y) := by
  sorry

end

end StickelbergerData

end LocalConstants
