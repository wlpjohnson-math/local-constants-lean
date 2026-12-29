module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.NumberTheory.AddCharacter.Trace
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic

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
  sorry

section Basic

variable {k : Type*} [Field k] {K : Type*} [Field K] [Fintype K] [Algebra k K]
  {R : Type*} [CommRing R]

/-- The Gauss sum as a sum over `Kˣ`, as it is written in the literature. -/
theorem traceGaussSum_eq_sum_units [DecidableEq K] (ψ : AddChar k R) (ρ : MulChar K R) :
    traceGaussSum ψ ρ = ∑ x : Kˣ, ρ x * ψ (Algebra.trace k K x) := by
  sorry

/-- Transitivity of the trace: for a tower `K / F / k`, the Gauss sum of `ρ` with respect to
`ψ ∘ Tr_{F/k}` is the Gauss sum with respect to `ψ`. -/
theorem traceGaussSum_traceLift (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (ψ : AddChar k R) (ρ : MulChar K R) :
    traceGaussSum (traceLift F ψ) ρ = traceGaussSum ψ ρ := by
  sorry

/-- **Scaling**: `G_{ψ(c ·)}(ρ) = ρ(c)⁻¹ G_ψ(ρ)` for `c ∈ kˣ`. -/
theorem traceGaussSum_mulShift (ψ : AddChar k R) (ρ : MulChar K R) (c : kˣ) :
    traceGaussSum (ψ.mulShift c) ρ = ρ⁻¹ (algebraMap k K c) * traceGaussSum ψ ρ := by
  sorry

/-- **Relative Frobenius**: `G_ψ(ρ ^ q) = G_ψ(ρ)` with `q = |k|`. -/
theorem traceGaussSum_pow_card (ψ : AddChar k R) (ρ : MulChar K R) :
    traceGaussSum ψ (ρ ^ Nat.card k) = traceGaussSum ψ ρ := by
  sorry

/-- **Absolute Frobenius**: `G_{ψ₀}(ρ ^ p) = G_{ψ₀}(ρ)` for the canonical additive character
`ψ₀ = ζ ^ Tr_{k/𝔽_p}` of `k`. -/
theorem traceGaussSum_traceChar_pow {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] {ζ : R}
    (hζ : IsPrimitiveRoot ζ p) (ρ : MulChar K R) :
    traceGaussSum (traceChar k hζ) (ρ ^ p) = traceGaussSum (traceChar k hζ) ρ := by
  sorry

/-- Every nontrivial additive character of a finite field `k` is `ψ₀(c ·)` for a unique `c ∈ kˣ`,
where `ψ₀` is the canonical character. -/
theorem existsUnique_eq_mulShift_traceChar [Finite k] [IsDomain R] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) k] {ζ : R} (hζ : IsPrimitiveRoot ζ p) {ψ : AddChar k R} (hψ : ψ ≠ 1) :
    ∃! c : kˣ, ψ = (traceChar k hζ).mulShift c := by
  sorry

/-- The Gauss sum of the trivial character is `-1`. -/
theorem traceGaussSum_one [IsDomain R] {ψ : AddChar k R} (hψ : ψ ≠ 1) :
    traceGaussSum ψ (1 : MulChar K R) = -1 := by
  sorry

/-- A ring homomorphism acts on a Gauss sum through the values of the two characters. -/
theorem map_traceGaussSum {R' : Type*} [CommRing R'] (σ : R →+* R') (ψ : AddChar k R)
    (ρ : MulChar K R) :
    σ (traceGaussSum ψ ρ) = traceGaussSum (σ.toMonoidHom.compAddChar ψ) (ρ.ringHomComp σ) := by
  sorry

/-- **Galois action**: if `σ` fixes the values of `ψ` and raises the values of `ρ` to the power
`u`, then `σ (G_ψ(ρ)) = G_ψ(ρ ^ u)`. -/
theorem map_traceGaussSum_eq_pow (σ : R →+* R) {ψ : AddChar k R} {ρ : MulChar K R} (u : ℕ)
    (hψ : ∀ y, σ (ψ y) = ψ y) (hρ : ∀ x : Kˣ, σ (ρ x) = ρ x ^ u) :
    σ (traceGaussSum ψ ρ) = traceGaussSum ψ (ρ ^ u) := by
  sorry

/-- **Absolute value**: `G_ψ(ρ) * conj (G_ψ(ρ)) = q ^ n` with `q = |k|` and `n = [K : k]`, for
nontrivial `ρ` and `ψ`. -/
theorem traceGaussSum_mul_conj {ψ : AddChar k ℂ} {ρ : MulChar K ℂ} (hψ : ψ ≠ 1) (hρ : ρ ≠ 1) :
    traceGaussSum ψ ρ * starRingEnd ℂ (traceGaussSum ψ ρ) =
      (Nat.card k : ℂ) ^ Module.finrank k K := by
  sorry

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
  sorry

/-- In characteristic two, a nontrivial character trivial on a subfield of index two and of order
`Q` has Gauss sum `Q`. -/
theorem traceGaussSum_of_finrank_eq_two_of_charTwo [CharP k 2] (hK : Module.finrank k K = 2)
    {ψ : AddChar k R} (hψ : ψ ≠ 1) {ρ : MulChar K R} (hρ : ρ ≠ 1)
    (hρk : ∀ c : kˣ, ρ (algebraMap k K c) = 1) :
    traceGaussSum ψ ρ = Nat.card k := by
  sorry

/-- In odd characteristic, a nontrivial character `ρ` trivial on a subfield of index two and of
order `Q` has Gauss sum `-Q` if `(Q + 1) / ord(ρ)` is odd, and `Q` if it is even. -/
theorem traceGaussSum_of_finrank_eq_two_of_odd (hk : ringChar k ≠ 2)
    (hK : Module.finrank k K = 2) {ψ : AddChar k R} (hψ : ψ ≠ 1) {ρ : MulChar K R} (hρ : ρ ≠ 1)
    (hρk : ∀ c : kˣ, ρ (algebraMap k K c) = 1) :
    traceGaussSum ψ ρ =
      if Odd ((Nat.card k + 1) / orderOf ρ) then -(Nat.card k : R) else Nat.card k := by
  sorry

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
  sorry

end Pure

end LocalConstants
