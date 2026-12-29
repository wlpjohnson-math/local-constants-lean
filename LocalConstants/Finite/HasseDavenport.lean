module

public import LocalConstants.Finite.GaussSum
import LocalConstants.Finite.Lifting
import Mathlib.FieldTheory.Finite.Trace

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
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have : Module.Finite k K := Module.Finite.of_finite
  have : Module.Finite K E := Module.Finite.of_finite
  have hφ : traceLift K ψ ≠ 1 := by
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ
    obtain ⟨x, rfl⟩ := Algebra.trace_surjective k K a
    exact AddChar.ne_one_iff.2 ⟨x, ha⟩
  have h : traceGaussSum ψ (normLift E ρ) =
      ∑ x : E, ρ (Algebra.norm K x) * traceLift K ψ (Algebra.trace K E x) :=
    Finset.sum_congr rfl fun x _ ↦
      congrArg (ρ (Algebra.norm K x) * ψ ·) (Algebra.trace_trace (R := k) (S := K) x).symm
  rw [h, Lifting.sum_apply_norm_mul_apply_trace ρ _ hφ, neg_neg]
  rfl

end LocalConstants
