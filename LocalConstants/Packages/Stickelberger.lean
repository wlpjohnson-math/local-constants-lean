module

public import LocalConstants.Finite.Stickelberger
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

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
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  let : Algebra (ZMod p) k := ZMod.algebra k p
  have : IsScalarTower (ZMod p) k K := IsScalarTower.of_algebraMap_eq fun x ↦
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) K)
      ((algebraMap k K).comp (algebraMap (ZMod p) k))) x
  have : Module.Finite (ZMod p) k := Module.Finite.of_finite
  have : Module.Finite k K := Module.Finite.of_finite
  obtain ⟨c, hc, -⟩ := existsUnique_eq_mulShift_traceChar (k := k) S.isPrimitiveRoot_ζ hψ
  have htr : traceLift K (AddChar.traceChar k S.isPrimitiveRoot_ζ) = S.addChar K := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    change AddChar.traceChar k S.isPrimitiveRoot_ζ (Algebra.trace k K x) =
      AddChar.traceChar K S.isPrimitiveRoot_ζ x
    rw [AddChar.traceChar_apply, AddChar.traceChar_apply, Algebra.trace_trace]
  have hunit : IsUnit ((S.ω ^ (-a))⁻¹ (algebraMap k K c)) :=
    (c.isUnit.map (algebraMap k K)).map _
  have hG : traceGaussSum ψ (S.ω ^ (-a)) =
      (S.ω ^ (-a))⁻¹ (algebraMap k K c) * gaussSum (S.ω ^ (-a)) (S.addChar K) := by
    conv_lhs => rw [hc]
    rw [traceGaussSum_mulShift, traceGaussSum, htr]
  rw [hG, ← h.val_gaussSum S a, StickelbergerData.val, StickelbergerData.val,
    Ideal.span_singleton_mul_left_unit hunit]

/-- The same valuation as a sum of fractional parts:
`v_𝔓(G_ψ(ω ^ (-a))) = ∑_{h < L} {p ^ h a / M}`, where `|K| = p ^ L` and `M = p ^ L - 1`. -/
theorem val_traceGaussSum_eq_sum_fract {ψ : AddChar k (𝓞 E)} (hψ : ψ ≠ 1) (a : ℤ) :
    S.val (traceGaussSum ψ (S.ω ^ (-a))) =
      ∑ i ∈ Finset.range (Module.finrank (ZMod p) K),
        Int.fract ((p : ℚ) ^ i * (a / ((p : ℚ) ^ Module.finrank (ZMod p) K - 1))) := by
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  rw [h.val_traceGaussSum S hψ, sum_fract_pow_mul_div (Fact.out : p.Prime).one_lt
    Module.finrank_pos.ne']

/-- Stickelberger's theorem in the normalization `v_𝔓(ζ_p - 1) = 1`: the exponent of `𝔓` in the
ideal `(G_ψ(ω ^ (-a)))` is `s_p([a]_M)`. -/
theorem multiplicity_traceGaussSum {ψ : AddChar k (𝓞 E)} (hψ : ψ ≠ 1) (a : ℤ) :
    multiplicity S.𝔓 (Ideal.span {traceGaussSum ψ (S.ω ^ (-a))}) =
      residueDigitSum p (Module.finrank (ZMod p) K) a := by
  have hpp : p.Prime := Fact.out
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  -- `p` has ramification index `p - 1` in `ℚ(ζ_{pM})`
  have he : multiplicity S.𝔓 (Ideal.span {(p : 𝓞 E)}) = p - 1 := by
    have := S.isPrime
    have hM0 : Fintype.card K - 1 ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
    have : NeZero (p * (Fintype.card K - 1)) := ⟨Nat.mul_ne_zero hpp.ne_zero hM0⟩
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have : S.𝔓.LiesOver (Ideal.span {(p : ℤ)}) := by
      refine ⟨hmax.eq_of_le (Ideal.IsPrime.under ℤ S.𝔓).ne_top ?_⟩
      rw [Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact S.natCast_mem
    have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)) =
        Ideal.span {(p : 𝓞 E)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have hne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)) ≠ ⊥ := by
      rw [hmap, Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
      exact hpp.ne_zero
    have hMp : ¬ p ∣ Fintype.card K - 1 := by
      intro hd
      have h1 : p ∣ Fintype.card K := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
        exact dvd_pow_self p Module.finrank_pos.ne'
      have h2 : p ∣ Fintype.card K - 1 + 1 := by rwa [Nat.sub_add_cancel Fintype.card_pos]
      exact hpp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right hd).1 h2))
    have h1 := IsCyclotomicExtension.Rat.ramificationIdx_eq (p * (Fintype.card K - 1)) E S.𝔓
      (p := p) (k := 0) (m := Fintype.card K - 1) (by rw [zero_add, pow_one]) hMp
    rw [pow_zero, one_mul] at h1
    rw [← hmap, ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hne, h1]
  have hval := h.val_traceGaussSum S hψ a
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hpp.one_lt.ne')
  rw [StickelbergerData.val, he, Nat.cast_sub hpp.one_le, Nat.cast_one, div_left_inj₀ hp1] at hval
  exact_mod_cast hval

end StickelbergerFactorization

end LocalConstants
