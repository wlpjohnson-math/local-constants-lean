module

public import LocalConstants.Finite.GaussSum
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Assumption package: the Hasse–Davenport product formula

`LocalConstants.HasseDavenportProduct` records the product formula for the canonical additive
character of a finite field, with complex-valued characters. The form for an arbitrary nontrivial
additive character of a subfield is a theorem below.

## References

* H. Davenport, H. Hasse, *Die Nullstellen der Kongruenzzetafunktionen in gewissen zyklischen
  Fällen*, J. reine angew. Math. 172 (1935).
* B. C. Berndt, R. J. Evans, K. S. Williams, *Gauss and Jacobi sums*, Chapter 11.
-/

@[expose] public section

namespace LocalConstants

/-- The **Hasse–Davenport product formula** (assumption package). Source: Berndt–Evans–Williams,
*Gauss and Jacobi sums*, Chapter 11.

Let `K` be a finite field of characteristic `p`, `ζ` a primitive `p`-th root of unity in `ℂ`,
`G(ρ) = ∑_x ρ(x) ζ ^ Tr(x)`, and `ξ` a character of `K` of order `m`. For every character `ρ` of
`K`, `∏_{i < m} G(ρ ξ ^ i) = -ρ(m) ^ (-m) G(ρ ^ m) ∏_{i < m} G(ξ ^ i)`. -/
structure HasseDavenportProduct.{u} : Prop where
  /-- `∏_{i < m} G(ρ ξ ^ i) = -ρ(m) ^ (-m) G(ρ ^ m) ∏_{i < m} G(ξ ^ i)` with `m = ord(ξ)`. -/
  prod_gaussSum : ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Fintype K] [Algebra (ZMod p) K]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (ρ ξ : MulChar K ℂ),
    ∏ i ∈ Finset.range (orderOf ξ), gaussSum (ρ * ξ ^ i) (AddChar.traceChar K hζ) =
      -(ρ (orderOf ξ : K))⁻¹ ^ orderOf ξ * gaussSum (ρ ^ orderOf ξ) (AddChar.traceChar K hζ) *
        ∏ i ∈ Finset.range (orderOf ξ), gaussSum (ξ ^ i) (AddChar.traceChar K hζ)

/-- The product formula for the Gauss sums `G_ψ(ρ) = ∑_x ρ(x) ψ(Tr_{K/k} x)` with any nontrivial
additive character `ψ` of a subfield `k`. -/
theorem HasseDavenportProduct.prod_traceGaussSum.{u} (h : HasseDavenportProduct.{u})
    {k : Type*} [Field k] {K : Type u} [Field K] [Fintype K] [Algebra k K] {ψ : AddChar k ℂ}
    (hψ : ψ ≠ 1) (ρ ξ : MulChar K ℂ) :
    ∏ i ∈ Finset.range (orderOf ξ), traceGaussSum ψ (ρ * ξ ^ i) =
      -(ρ (orderOf ξ : K))⁻¹ ^ orderOf ξ * traceGaussSum ψ (ρ ^ orderOf ξ) *
        ∏ i ∈ Finset.range (orderOf ξ), traceGaussSum ψ (ξ ^ i) := by
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have : Module.Finite k K := Module.Finite.of_finite
  set p := ringChar K with hp
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ p :=
    ⟨_, Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero⟩
  have hφ : traceLift K ψ ≠ 1 := by
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ
    obtain ⟨x, rfl⟩ := Algebra.trace_surjective k K a
    exact AddChar.ne_one_iff.2 ⟨x, ha⟩
  obtain ⟨c, hc, -⟩ := existsUnique_eq_mulShift_traceChar (k := K) hζ hφ
  set ψ₀ := AddChar.traceChar K hζ
  have key : ∀ χ : MulChar K ℂ, traceGaussSum ψ χ = χ⁻¹ (c : K) * gaussSum χ ψ₀ := by
    intro χ
    have h1 := traceGaussSum_mulShift (k := K) (K := K) ψ₀ χ c
    rw [← hc, Algebra.algebraMap_self_apply] at h1
    have h2 : traceLift K (traceLift K ψ) = traceLift K ψ :=
      DFunLike.ext _ _ fun x ↦ congrArg (traceLift K ψ) (Algebra.trace_self_apply x)
    have h3 : traceLift K ψ₀ = ψ₀ :=
      DFunLike.ext _ _ fun x ↦ congrArg ψ₀ (Algebra.trace_self_apply x)
    rwa [traceGaussSum, h2, traceGaussSum, h3] at h1
  have hinv : ∀ χ : MulChar K ℂ, χ⁻¹ (c : K) = (χ c)⁻¹ := fun χ ↦ by
    rw [MulChar.inv_apply, Ring.inverse_unit]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, Units.inv_mul, map_one]
  have hξ : ξ (c : K) ^ orderOf ξ = 1 := by
    rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  have hne : ∀ χ : MulChar K ℂ, χ (c : K) ≠ 0 := fun χ ↦ (c.isUnit.map χ).ne_zero
  simp only [key, hinv, Finset.prod_mul_distrib]
  rw [h.prod_gaussSum hζ ρ ξ]
  have hcoef : ∏ i ∈ Finset.range (orderOf ξ), ((ρ * ξ ^ i) (c : K))⁻¹ =
      ((ρ ^ orderOf ξ) (c : K))⁻¹ *
        ∏ i ∈ Finset.range (orderOf ξ), ((ξ ^ i) (c : K))⁻¹ := by
    simp only [MulChar.mul_apply, mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, MulChar.pow_apply_coe, inv_pow]
  rw [hcoef]
  ring

end LocalConstants
