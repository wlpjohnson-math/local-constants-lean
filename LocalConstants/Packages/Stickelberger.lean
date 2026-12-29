module

public import LocalConstants.Finite.Stickelberger

/-!
# Assumption packages (temporary): Stickelberger's theorem

* `LocalConstants.StickelbergerFactorization`: the valuation of the Gauss sums `G(ω ^ (-a))` at a
  prime above `p` is a base-`p` digit sum. Together with the Galois action
  (`StickelbergerData.span_singleton_eq_iff_val`) this is the factorization of the Gauss-sum ideal.
* `LocalConstants.StickelbergerCongruence`: the leading coefficient of `G(ω ^ (-a))` at that prime.

Both are structures passed as arguments to the theorems that use them; they are to be replaced by
proofs. The forms used in the papers, for an arbitrary nontrivial additive character of a subfield
and in the normalization `v_𝔓(ζ_p - 1) = 1`, are theorems below.

## References

* L. Stickelberger, *Ueber eine Verallgemeinerung der Kreistheilung*, Math. Ann. 37 (1890).
* L. C. Washington, *Introduction to cyclotomic fields*, Section 6.2.
* S. Lang, *Cyclotomic fields I and II*, Chapter 1.
* B. C. Berndt, R. J. Evans, K. S. Williams, *Gauss and Jacobi sums*, Chapter 11.
-/

@[expose] public section

open NumberField

namespace LocalConstants

/-- **Stickelberger's theorem** (assumption package). Source: Washington, *Introduction to
cyclotomic fields*, Section 6.2; Berndt–Evans–Williams, *Gauss and Jacobi sums*, Chapter 11; Lang,
*Cyclotomic fields*, Chapter 1.

Let `K` be a finite field with `p ^ L` elements, `M = p ^ L - 1`, `𝔓` a prime of `ℚ(ζ_{pM})` above
`p` and `ω` the Teichmüller character of `K` at `𝔓`. With `v_𝔓(p) = 1`, for every integer `a`,
`v_𝔓(∑_x ω ^ (-a)(x) ζ_p ^ Tr(x)) = s_p([a]_M) / (p - 1)`. -/
structure StickelbergerFactorization.{u, v} : Prop where
  /-- `v_𝔓(G(ω ^ (-a))) = s_p([a]_M) / (p - 1)` for the canonical additive character. -/
  val_gaussSum : ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Fintype K] [Algebra (ZMod p) K]
    {E : Type v} [Field E] [NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E]
    (S : StickelbergerData p K E) (a : ℤ),
    S.val (gaussSum (S.ω ^ (-a)) (S.addChar K)) =
      residueDigitSum p (Module.finrank (ZMod p) K) a / ((p : ℚ) - 1)

/-- **Stickelberger's congruence** (assumption package). Source: Lang, *Cyclotomic fields*,
Chapter 1; Berndt–Evans–Williams, *Gauss and Jacobi sums*, Chapter 11.

In the setting of `StickelbergerFactorization`, for `0 ≤ a < M` with base-`p` digits `a_i`,
`G(ω ^ (-a)) ≡ -(ζ_p - 1) ^ {s_p(a)} / ∏ a_i!` modulo `𝔓 ^ (s_p(a) + 1)`. The factorials are prime
to `𝔓`, and the congruence is stated after multiplication by them. -/
structure StickelbergerCongruence.{u, v} : Prop where
  /-- `(∏ a_i!) G(ω ^ (-a)) ≡ -(ζ_p - 1) ^ {s_p(a)}` modulo `𝔓 ^ (s_p(a) + 1)`. -/
  prod_factorial_mul_gaussSum_add_mem : ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]
    [Fintype K] [Algebra (ZMod p) K] {E : Type v} [Field E] [NumberField E]
    [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E] (S : StickelbergerData p K E) (a : ℕ),
    a < Fintype.card K - 1 →
    (((p.digits a).map Nat.factorial).prod : 𝓞 E) *
        gaussSum (S.ω ^ (-(a : ℤ))) (S.addChar K) + (S.ζ - 1) ^ (p.digits a).sum ∈
      S.𝔓 ^ ((p.digits a).sum + 1)

namespace StickelbergerFactorization

universe u v

variable (h : StickelbergerFactorization.{u, v}) {p : ℕ} [Fact p.Prime]
  {k : Type*} [Field k] {K : Type u} [Field K] [Fintype K] [Algebra (ZMod p) K] [Algebra k K]
  {E : Type v} [Field E] [NumberField E] [IsCyclotomicExtension {p * (Fintype.card K - 1)} ℚ E]
  (S : StickelbergerData p K E)

include h

/-- Stickelberger's theorem for the Gauss sums `G_ψ(ω ^ (-a)) = ∑_x ω ^ (-a)(x) ψ(Tr_{K/k} x)` with
any nontrivial additive character `ψ` of a subfield `k`:
`v_𝔓(G_ψ(ω ^ (-a))) = s_p([a]_M) / (p - 1)`. -/
theorem val_traceGaussSum {ψ : AddChar k (𝓞 E)} (hψ : ψ ≠ 1) (a : ℤ) :
    S.val (traceGaussSum ψ (S.ω ^ (-a))) =
      residueDigitSum p (Module.finrank (ZMod p) K) a / ((p : ℚ) - 1) := by
  sorry

/-- The same valuation as a sum of fractional parts:
`v_𝔓(G_ψ(ω ^ (-a))) = ∑_{h < L} {p ^ h a / M}`, where `|K| = p ^ L` and `M = p ^ L - 1`. -/
theorem val_traceGaussSum_eq_sum_fract {ψ : AddChar k (𝓞 E)} (hψ : ψ ≠ 1) (a : ℤ) :
    S.val (traceGaussSum ψ (S.ω ^ (-a))) =
      ∑ i ∈ Finset.range (Module.finrank (ZMod p) K),
        Int.fract ((p : ℚ) ^ i * (a / ((p : ℚ) ^ Module.finrank (ZMod p) K - 1))) := by
  sorry

/-- Stickelberger's theorem in the normalization `v_𝔓(ζ_p - 1) = 1`: the exponent of `𝔓` in the
ideal `(G_ψ(ω ^ (-a)))` is `s_p([a]_M)`. -/
theorem multiplicity_traceGaussSum {ψ : AddChar k (𝓞 E)} (hψ : ψ ≠ 1) (a : ℤ) :
    multiplicity S.𝔓 (Ideal.span {traceGaussSum ψ (S.ω ^ (-a))}) =
      residueDigitSum p (Module.finrank (ZMod p) K) a := by
  sorry

end StickelbergerFactorization

end LocalConstants
