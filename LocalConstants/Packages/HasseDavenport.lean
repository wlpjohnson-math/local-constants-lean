module

public import LocalConstants.Finite.GaussSum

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
  sorry

end LocalConstants
