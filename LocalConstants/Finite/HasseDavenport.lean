module

public import LocalConstants.Finite.GaussSum

/-!
# The Hasse–Davenport lifting relation

For a tower of finite fields `E / K / k`, a multiplicative character `ρ` of `K` and a nontrivial
additive character `ψ` of `k`, the lifting relation compares the Gauss sums of `ρ` over `K` and of
its norm lift over `E`:
`-G_ψ(ρ ∘ N_{E/K}) = (-G_ψ(ρ)) ^ [E : K]`.

The Hasse–Davenport product formula is an assumption package; see
`LocalConstants.Packages.HasseDavenport`.

## References

* B. C. Berndt, R. J. Evans, K. S. Williams, *Gauss and Jacobi sums*, Chapter 11.
-/

public section

namespace LocalConstants

/-- The **Hasse–Davenport lifting relation**: `-G_ψ(ρ ∘ N_{E/K}) = (-G_ψ(ρ)) ^ [E : K]`, for a
nontrivial additive character `ψ` of a subfield `k` of `K`. The left Gauss sum is over `E` and the
right one over `K`. The case `k = K` is the classical statement. -/
theorem neg_traceGaussSum_normLift {k K E : Type*} [Field k] [Field K] [Field E] [Fintype K]
    [Fintype E] [Algebra k K] [Algebra K E] [Algebra k E] [IsScalarTower k K E]
    {R : Type*} [CommRing R] [IsDomain R] {ψ : AddChar k R} (hψ : ψ ≠ 1) (ρ : MulChar K R) :
    -traceGaussSum ψ (normLift E ρ) = (-traceGaussSum ψ ρ) ^ Module.finrank K E := by
  sorry

end LocalConstants
