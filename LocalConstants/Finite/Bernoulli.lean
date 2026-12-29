module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The first generalized Bernoulli number of a Dirichlet character

For a Dirichlet character `χ` modulo `C` put `B_{1,χ} = C⁻¹ ∑_{v = 1}^C χ(v) v`. The character need
not be primitive: the value depends on the modulus `C`, through the Euler factors of
`bernoulliOne_eq_mul_prod`.

For the trivial character modulo `1` this formula gives `1`, not the value `1/2` of the general
theory of generalized Bernoulli numbers; statements about `bernoulliOne` therefore assume `χ ≠ 1`
where it matters.

The nonvanishing of `B_{1,χ}` for odd primitive `χ` is an assumption package; see
`LocalConstants.Packages.Bernoulli`.

## References

* L. C. Washington, *Introduction to cyclotomic fields*, Chapter 4.
* N. Aoki, *On multi-quadratic Gauss sums*, Comment. Math. Univ. St. Pauli 59 (2010), Lemma 4.3, and
  K. Momihara, *Powers of Gauss sums in quadratic fields*, J. Number Theory 238 (2022), Lemma 3.3,
  for the Euler-factor formula.
-/

@[expose] public section

open Complex Filter
open scoped Topology

namespace LocalConstants

variable {F : Type*} [Field F] {C : ℕ}

/-- The first generalized Bernoulli number `B_{1,χ} = C⁻¹ ∑_{v = 1}^C χ(v) v` of a Dirichlet
character `χ` modulo `C`, primitive or not. -/
def bernoulliOne (χ : DirichletCharacter F C) : F :=
  (C : F)⁻¹ * ∑ v ∈ Finset.Icc 1 C, χ (v : ZMod C) * v

/-- The sum defining `B_{1,χ}`, taken over the least nonnegative residues. -/
private lemma bernoulliOne_eq_sum_val [NeZero C] (hC : C ≠ 1) (χ : DirichletCharacter F C) :
    bernoulliOne χ = (C : F)⁻¹ * ∑ x : ZMod C, χ x * (x.val : F) := by
  have h0 : χ 0 = 0 := DirichletCharacter.map_zero' χ hC
  obtain ⟨n, rfl⟩ : ∃ n, C = n + 1 := ⟨C - 1, by have := NeZero.ne C; omega⟩
  rw [bernoulliOne]
  congr 1
  obtain ⟨f, hf⟩ : ∃ f : ℕ → F, ∀ v, f v = χ (v : ZMod (n + 1)) * v := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∑ x : ZMod (n + 1), χ x * (x.val : F) = ∑ i ∈ Finset.range (n + 1), f i := by
    rw [← Fin.sum_univ_eq_sum_range f]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hf]
    exact congrArg (χ · * _) (ZMod.natCast_zmod_val (n := n + 1) x).symm
  have h2 : ∑ v ∈ Finset.Icc 1 (n + 1), f v = ∑ i ∈ Finset.range (n + 1), f (i + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  have h3 := (Finset.sum_range_succ' f (n + 1)).symm.trans (Finset.sum_range_succ f (n + 1))
  have h4 : f 0 = 0 := by simp [hf]
  have h5 : f (n + 1) = 0 := by rw [hf, ZMod.natCast_self, h0, zero_mul]
  rw [h4, h5, add_zero, add_zero] at h3
  rw [Finset.sum_congr rfl fun v _ ↦ (hf v).symm, h1, h2, h3]

/-- `B_{1,χ}` as a sum over units: `C⁻¹ ∑_{v ∈ (ℤ/C)ˣ} [v]_C χ(v)`, for `C > 1`. -/
theorem bernoulliOne_eq_sum_units [NeZero C] (hC : C ≠ 1) (χ : DirichletCharacter F C) :
    bernoulliOne χ = (C : F)⁻¹ * ∑ v : (ZMod C)ˣ, ((v : ZMod C).val : F) * χ (v : ZMod C) := by
  rw [bernoulliOne_eq_sum_val hC]
  congr 1
  refine (Fintype.sum_of_injective (Units.val : (ZMod C)ˣ → ZMod C) Units.val_injective
    (fun v ↦ ((v : ZMod C).val : F) * χ (v : ZMod C)) (fun x ↦ χ x * (x.val : F))
    (fun x hx ↦ ?_) fun _ ↦ mul_comm _ _).symm
  rw [χ.map_nonunit fun h ↦ hx ⟨h.unit, rfl⟩, zero_mul]

/-- `B_{1,χ} = 0` for even nontrivial `χ`. -/
theorem bernoulliOne_eq_zero_of_even [CharZero F] [NeZero C] {χ : DirichletCharacter F C}
    (hχ : χ ≠ 1) (hχ' : χ.Even) : bernoulliOne χ = 0 := by
  have hC : C ≠ 1 := fun h ↦ hχ (DirichletCharacter.level_one' χ h)
  have h0 : χ 0 = 0 := DirichletCharacter.map_zero' χ hC
  have hsum : ∑ x : ZMod C, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  set S := ∑ x : ZMod C, χ x * (x.val : F) with hS
  have h1 : S = ∑ x : ZMod C, χ x * ((-x).val : F) := by
    rw [hS]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x ↦ ?_
    rw [Equiv.neg_apply, neg_neg, hχ'.eval_neg]
  have h2 : S + S = 0 := by
    conv_lhs => arg 2; rw [h1]
    rw [hS, ← Finset.sum_add_distrib]
    have : ∀ x : ZMod C, χ x * (x.val : F) + χ x * ((-x).val : F) = χ x * C := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [h0]
      have : NeZero x := ⟨hx⟩
      rw [← mul_add, ← Nat.cast_add, ZMod.val_neg_of_ne_zero,
        Nat.add_sub_cancel' x.val_lt.le]
    rw [Finset.sum_congr rfl fun x _ ↦ this x, ← Finset.sum_mul, hsum, zero_mul]
  rw [bernoulliOne_eq_sum_val hC, ← hS, add_self_eq_zero.1 h2, mul_zero]

/-- The normalized sum of `χ₀(v) v` over the `v ≤ N` prime to every element of `P`. -/
private def sieveSum {c : ℕ} (χ₀ : DirichletCharacter F c) (P : Finset ℕ) (N : ℕ) : F :=
  (N : F)⁻¹ * ∑ v ∈ Finset.range (N + 1) with ∀ p ∈ P, ¬ p ∣ v, χ₀ (v : ZMod c) * v

/-- The distribution relation: the sum over `v ≤ c m` does not depend on `m`. -/
private lemma sieveSum_empty [CharZero F] {c : ℕ} [NeZero c] {χ₀ : DirichletCharacter F c}
    (hχ : χ₀ ≠ 1) {N : ℕ} (hN : N ≠ 0) (hc : c ∣ N) : sieveSum χ₀ ∅ N = bernoulliOne χ₀ := by
  obtain ⟨m, rfl⟩ := hc
  have hc1 : c ≠ 1 := fun h ↦ hχ (DirichletCharacter.level_one' χ₀ h)
  have hrange : ∀ M, ∑ v ∈ Finset.range M, χ₀ (v : ZMod c) * v =
      ∑ v ∈ Finset.range (M + 1), χ₀ (v : ZMod c) * v - χ₀ (M : ZMod c) * M := fun M ↦ by
    rw [Finset.sum_range_succ, add_sub_cancel_right]
  have hfin : ∀ g : ZMod c → F, ∑ i ∈ Finset.range c, g (i : ZMod c) = ∑ x, g x := by
    intro g
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g (i : ZMod c))]
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by have := NeZero.ne c; omega⟩
    exact Finset.sum_congr rfl fun x _ ↦ congrArg g (ZMod.natCast_zmod_val (n := d + 1) x)
  have hzero : ∑ i ∈ Finset.range c, χ₀ (i : ZMod c) = 0 := by
    rw [hfin χ₀, MulChar.sum_eq_zero_of_ne_one hχ]
  have hblock : ∀ m, ∑ v ∈ Finset.range (c * m), χ₀ (v : ZMod c) * v =
      m * ∑ x : ZMod c, χ₀ x * (x.val : F) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsum : ∑ i ∈ Finset.range c, χ₀ ((c * m + i : ℕ) : ZMod c) * ((c * m + i : ℕ) : F) =
          ∑ x : ZMod c, χ₀ x * (x.val : F) := by
        have : ∀ i ∈ Finset.range c,
            χ₀ ((c * m + i : ℕ) : ZMod c) * ((c * m + i : ℕ) : F) =
              χ₀ (i : ZMod c) * ((c : F) * m) +
                χ₀ (i : ZMod c) * ((i : ZMod c).val : F) := by
          intro i hi
          rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)]
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
          ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, hzero,
          zero_mul, zero_add, hfin fun x ↦ χ₀ x * (x.val : F)]
      rw [mul_add_one, Finset.sum_range_add, ih, hsum, Nat.cast_add_one, add_one_mul]
  have hm : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hN)
  have hlast : χ₀ ((c * m : ℕ) : ZMod c) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul, DirichletCharacter.map_zero' χ₀ hc1]
  have h := hrange (c * m)
  rw [hlast, zero_mul, sub_zero] at h
  rw [sieveSum, Finset.filter_true_of_mem (by simp), ← h, hblock,
    bernoulliOne_eq_sum_val hc1, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel_left₀ hm]

/-- Removing the multiples of the primes of `P` multiplies by the Euler factors. -/
private lemma sieveSum_eq [CharZero F] {c : ℕ} [NeZero c] {χ₀ : DirichletCharacter F c}
    (hχ : χ₀ ≠ 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ N : ℕ, N ≠ 0 → c ∣ N → (∀ p ∈ P, p ∣ N) →
      sieveSum χ₀ P N = bernoulliOne χ₀ * ∏ p ∈ P, (1 - χ₀ (p : ZMod c)) := by
  induction P using Finset.induction_on with
  | empty =>
    intro N hN hc _
    rw [sieveSum_empty hχ hN hc, Finset.prod_empty, mul_one]
  | insert p P hpP ih =>
    intro N hN hc hdvd
    have hp : p.Prime := hP p (Finset.mem_insert_self _ _)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    have hqp : ∀ q ∈ P, Nat.Coprime q p := fun q hq ↦
      (Nat.coprime_primes (hP' q hq) hp).2 fun h ↦ hpP (h ▸ hq)
    obtain ⟨M, hM⟩ := hdvd p (Finset.mem_insert_self _ _)
    have hM0 : M ≠ 0 := by
      rintro rfl
      exact hN (by rw [hM, mul_zero])
    have hsplit : sieveSum χ₀ (insert p P) N =
        sieveSum χ₀ P N - χ₀ (p : ZMod c) * sieveSum χ₀ P M := by
      have hmult : ∑ v ∈ Finset.range (N + 1) with (∀ q ∈ P, ¬ q ∣ v) ∧ p ∣ v,
          χ₀ (v : ZMod c) * (v : F) =
          (χ₀ (p : ZMod c) * p) *
            ∑ w ∈ Finset.range (M + 1) with ∀ q ∈ P, ¬ q ∣ w, χ₀ (w : ZMod c) * w := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun w _ ↦ p * w) (fun w hw ↦ ?_)
          (fun w _ w' _ e ↦ Nat.eq_of_mul_eq_mul_left hp.pos e) (fun v hv ↦ ?_) (fun w _ ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_range] at hw ⊢
          refine ⟨?_, fun q hq h ↦ hw.2 q hq ((hqp q hq).dvd_of_dvd_mul_left h),
            dvd_mul_right _ _⟩
          exact Nat.lt_succ_of_le (hM ▸ Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hw.1))
        · rw [Finset.mem_filter, Finset.mem_range] at hv
          obtain ⟨hv1, hv2, w, rfl⟩ := hv
          refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, fun q hq h ↦
            hv2 q hq (h.mul_left _)⟩, rfl⟩
          exact Nat.lt_succ_of_le
            (Nat.le_of_mul_le_mul_left (hM ▸ Nat.le_of_lt_succ hv1) hp.pos)
        · rw [Nat.cast_mul, Nat.cast_mul, map_mul]
          ring
      have h := Finset.sum_filter_add_sum_filter_not
        ({v ∈ Finset.range (N + 1) | ∀ q ∈ P, ¬ q ∣ v}) (fun v ↦ p ∣ v)
        (fun v ↦ χ₀ (v : ZMod c) * (v : F))
      rw [Finset.filter_filter, Finset.filter_filter, hmult] at h
      have hins : {v ∈ Finset.range (N + 1) | ∀ q ∈ insert p P, ¬ q ∣ v} =
          {v ∈ Finset.range (N + 1) | (∀ q ∈ P, ¬ q ∣ v) ∧ ¬ p ∣ v} :=
        Finset.filter_congr fun v _ ↦ by rw [Finset.forall_mem_insert, and_comm]
      have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      rw [sieveSum, sieveSum, sieveSum, hins, ← h, hM, Nat.cast_mul, mul_inv]
      field_simp
      ring
    have hih := ih hP' N hN hc fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)
    have hsecond : χ₀ (p : ZMod c) * sieveSum χ₀ P M =
        χ₀ (p : ZMod c) * (bernoulliOne χ₀ * ∏ q ∈ P, (1 - χ₀ (q : ZMod c))) := by
      by_cases hpc : p ∣ c
      · have : χ₀ (p : ZMod c) = 0 :=
          χ₀.map_nonunit fun h ↦ hp.one_lt.ne'
            (Nat.Coprime.eq_one_of_dvd ((ZMod.isUnit_iff_coprime p c).1 h) hpc)
        rw [this, zero_mul, zero_mul]
      have hcp : Nat.Coprime c p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpc)
      rw [ih hP' M hM0 (hcp.dvd_of_dvd_mul_left (hM ▸ hc)) fun q hq ↦
        (hqp q hq).dvd_of_dvd_mul_left (hM ▸ hdvd q (Finset.mem_insert_of_mem hq))]
    rw [hsplit, hih, hsecond, Finset.prod_insert hpP]
    ring

/-- The **imprimitive Bernoulli formula** with Euler factors at the omitted primes: for a nontrivial
Dirichlet character `χ` modulo `C`, with associated primitive character `χ₀` of conductor `c`,
`B_{1,χ} = B_{1,χ₀} ∏_{ℓ ∣ C, ℓ ∤ c} (1 - χ₀(ℓ))`, the product over primes `ℓ`. -/
theorem bernoulliOne_eq_mul_prod [CharZero F] [NeZero C] {χ : DirichletCharacter F C}
    (hχ : χ ≠ 1) :
    bernoulliOne χ = bernoulliOne χ.primitiveCharacter *
      ∏ l ∈ C.primeFactors with ¬ l ∣ χ.conductor,
        (1 - χ.primitiveCharacter (l : ZMod χ.conductor)) := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have hC : C ≠ 1 := fun h ↦ hχ (DirichletCharacter.level_one' χ h)
  have hχ0 : χ.primitiveCharacter ≠ 1 := fun h ↦ hχ <| by
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h,
      DirichletCharacter.changeLevel_one]
  have hmain : bernoulliOne χ = sieveSum χ.primitiveCharacter C.primeFactors C := by
    rw [bernoulliOne, sieveSum, Finset.sum_filter]
    congr 1
    have h0 : ∑ v ∈ Finset.range (C + 1), χ (v : ZMod C) * v =
        ∑ v ∈ Finset.Icc 1 C, χ (v : ZMod C) * v := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos C), Nat.cast_zero,
        Nat.cast_zero, mul_zero, zero_add]
      rfl
    rw [← h0]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hco : (∀ p ∈ C.primeFactors, ¬ p ∣ v) ↔ Nat.Coprime v C := by
      constructor
      · intro h
        refine Nat.coprime_of_dvd fun p hp hv hpC ↦ ?_
        exact h p (Nat.mem_primeFactors.2 ⟨hp, hpC, NeZero.ne C⟩) hv
      · intro h p hp hv
        obtain ⟨hp', hpC, -⟩ := Nat.mem_primeFactors.1 hp
        exact hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hv hpC)
    split_ifs with h
    · have hv : IsCoprime (v : ℤ) (C : ℤ) := (hco.1 h).isCoprime
      have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter
        χ.conductor_dvd_level hv
      rw [DirichletCharacter.changeLevel_primitiveCharacter, Int.cast_natCast,
        Int.cast_natCast] at h1
      rw [h1]
    · rw [χ.map_nonunit fun hu ↦ h (hco.2 ((ZMod.isUnit_iff_coprime v C).1 hu)), zero_mul]
  rw [hmain, sieveSum_eq hχ0 _ (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) C (NeZero.ne C)
    χ.conductor_dvd_level fun p hp ↦ Nat.dvd_of_mem_primeFactors hp]
  congr 1
  refine (Finset.prod_filter_of_ne (p := fun l ↦ ¬ l ∣ χ.conductor) fun l hl hne hd ↦ hne ?_).symm
  have hl' := Nat.prime_of_mem_primeFactors hl
  rw [χ.primitiveCharacter.map_nonunit fun hu ↦ hl'.one_lt.ne'
    (Nat.Coprime.eq_one_of_dvd ((ZMod.isUnit_iff_coprime l _).1 hu) hd), sub_zero]

/-- The `n`-th term of the series for `2 hurwitzZetaOdd x s - s (1 - 2 x) ζ(s + 1)`. -/
private noncomputable def oddTerm (x : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ((n + x : ℝ) : ℂ) ^ (-s) - ((n + 1 - x : ℝ) : ℂ) ^ (-s) -
    s * (1 - 2 * x) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1)

private lemma differentiable_ofReal_cpow {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    Differentiable ℂ fun s ↦ (r : ℂ) ^ f s :=
  hf.const_cpow (Or.inl (ofReal_ne_zero.2 hr.ne'))

private lemma differentiable_oddTerm {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    Differentiable ℂ (oddTerm x n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ((differentiable_ofReal_cpow (by linarith [hx.1]) differentiable_neg).sub
    (differentiable_ofReal_cpow (by linarith [hx.2]) differentiable_neg)).sub
    ((differentiable_id.mul_const _).mul (differentiable_ofReal_cpow (by linarith)
      (differentiable_neg.sub_const 1)))

/-- The terms with `n ≠ 0` are `O(n ^ (-3/2))`, by two applications of the mean value theorem. -/
private lemma norm_oddTerm_le {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hs : -(1 / 2) < s.re) :
    ‖oddTerm x n s‖ ≤ ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : ∀ (w : ℂ) (u : ℝ), 0 < u →
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-w)) (-w * (u : ℂ) ^ (-w - 1)) u := by
    intro w u hu
    have h := (hasStrictDerivAt_cpow_const (c := -w) (x := (u : ℂ))
      (Complex.ofReal_mem_slitPlane.2 hu)).hasDerivAt
    exact h.comp_ofReal
  have hinner : ∀ u ∈ Set.Ici (n : ℝ), ∀ v ∈ Set.Ici (n : ℝ),
      ‖(v : ℂ) ^ (-(s + 1)) - (u : ℂ) ^ (-(s + 1))‖ ≤
        ‖s + 1‖ * (n : ℝ) ^ (-(3 / 2) : ℝ) * ‖v - u‖ := by
    intro u hu v hv
    refine (convex_Ici (n : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1)))
      (f' := fun t : ℝ ↦ -(s + 1) * (t : ℂ) ^ (-(s + 1) - 1))
      (fun t ht ↦ (hpow (s + 1) t (lt_of_lt_of_le (by linarith) ht)).hasDerivWithinAt)
      (fun t ht ↦ ?_) hu hv
    have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht0]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hre : (-(s + 1) - 1).re = -s.re - 2 := by
      simp only [sub_re, neg_re, add_re, one_re]
      ring
    rw [hre]
    calc t ^ (-s.re - 2) ≤ (n : ℝ) ^ (-s.re - 2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) ht (by linarith)
      _ ≤ (n : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  set g : ℝ → ℂ := fun t ↦ ((n + t : ℝ) : ℂ) ^ (-s) + s * ((n + 1 : ℝ) : ℂ) ^ (-s - 1) * t
    with hg
  have hmain : ‖g x - g (1 - x)‖ ≤
      ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-(3 / 2) : ℝ) * ‖x - (1 - x)‖ := by
    refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (f' := fun t : ℝ ↦ -s * ((n + t : ℝ) : ℂ) ^ (-s - 1) + s * ((n + 1 : ℝ) : ℂ) ^ (-s - 1))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨hx.1.le, hx.2.le⟩
    · have h1 := (hpow s (n + t) (by linarith [ht.1])).comp_const_add (n : ℝ) t
      have h2 := (hasDerivAt_id t).ofReal_comp.const_mul (s * ((n + 1 : ℝ) : ℂ) ^ (-s - 1))
      simp only [id_eq, ofReal_one, mul_one] at h2
      exact (h1.add h2).hasDerivWithinAt
    · have h := hinner (n + t) (by simpa using ht.1) (n + 1) (by simp)
      have hle : ‖(n + 1 : ℝ) - (n + t)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have e : -s * ((n + t : ℝ) : ℂ) ^ (-s - 1) + s * ((n + 1 : ℝ) : ℂ) ^ (-s - 1) =
          s * (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) - ((n + t : ℝ) : ℂ) ^ (-(s + 1))) := by
        rw [neg_add']
        ring
      rw [e, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _)
      exact mul_le_of_le_one_right (by positivity) hle
  have e : oddTerm x n s = g x - g (1 - x) := by
    rw [oddTerm, hg]
    simp only [add_sub_assoc, ofReal_sub, ofReal_one]
    ring
  rw [e]
  refine hmain.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- The value at `0` of the odd part of the Hurwitz zeta function. -/
private lemma hurwitzZetaOdd_apply_zero {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZetaOdd (x : UnitAddCircle) 0 = 1 / 2 - x := by
  classical
  set U : Set ℂ := {s | -(1 / 2) < s.re} ∩ Metric.ball 0 3 with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt _).inter (convex_ball _ _)
  -- the series converges uniformly on `U`
  set F : ℂ → ℂ := fun s ↦ ∑' n, oddTerm x n s with hF
  have hFd : DifferentiableOn ℂ F U := by
    set B : ℝ := x⁻¹ ^ 3 + (1 - x)⁻¹ ^ 3 + 3 * 2 with hB
    set u : ℕ → ℝ := fun n ↦ if n = 0 then B else 12 * (n : ℝ) ^ (-(3 / 2) : ℝ) with hu
    have hsum : Summable u := by
      have h : Summable fun n : ℕ ↦ 12 * (n : ℝ) ^ (-(3 / 2) : ℝ) :=
        (Real.summable_nat_rpow.2 (by norm_num)).mul_left _
      refine (summable_nat_add_iff 1).1 ?_
      exact ((summable_nat_add_iff 1).2 h).congr fun n ↦ by simp [hu]
    refine differentiableOn_tsum_of_summable_norm hsum
      (fun n ↦ (differentiable_oddTerm hx n).differentiableOn) hUo fun n s hs ↦ ?_
    have hs1 : -(1 / 2) < s.re := hs.1
    have hs3 : ‖s‖ < 3 := by simpa using hs.2
    have hs4 : ‖s + 1‖ ≤ 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hre : s.re ≤ 3 := (re_le_norm s).trans hs3.le
    rcases eq_or_ne n 0 with rfl | hn
    · have hbound : ∀ r : ℝ, 0 < r → r < 1 → ‖(r : ℂ) ^ (-s)‖ ≤ r⁻¹ ^ 3 := by
        intro r hr hr1
        rw [norm_cpow_eq_rpow_re_of_pos hr, neg_re, Real.rpow_neg hr.le, ← Real.inv_rpow hr.le,
          ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hr).2 hr1.le) (by simpa using hre)
      have h1 := hbound x hx.1 hx.2
      have h2 := hbound (1 - x) (by linarith [hx.2]) (by linarith [hx.1])
      have h3 : ‖s * (1 - 2 * x) * (((0 : ℕ) + 1 : ℝ) : ℂ) ^ (-s - 1)‖ ≤ 3 * 2 := by
        have hx2 : ‖(1 - 2 * x : ℂ)‖ ≤ 2 := by
          rw [show (1 - 2 * x : ℂ) = ((1 - 2 * x : ℝ) : ℂ) by push_cast; ring, norm_real,
            Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hx.1, hx.2]
        rw [Nat.cast_zero, zero_add, ofReal_one, one_cpow, mul_one, norm_mul]
        exact mul_le_mul hs3.le hx2 (norm_nonneg _) (by norm_num)
      simp only [hu, ite_true, hB]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) h3)
      · simpa using h1
      · simpa using h2
    · simp only [hu, hn, ite_false]
      refine (norm_oddTerm_le hx (Nat.one_le_iff_ne_zero.2 hn) hs1).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      calc ‖s‖ * ‖s + 1‖ ≤ 3 * 4 := mul_le_mul hs3.le hs4 (norm_nonneg _) (by norm_num)
        _ = 12 := by norm_num
  -- `s ζ(s + 1)` is entire
  set Z : ℂ → ℂ := Function.update (fun s ↦ s * riemannZeta (s + 1)) 0 1 with hZ
  have hZne : ∀ s ≠ 0, Z s = s * riemannZeta (s + 1) := fun s hs ↦ Function.update_of_ne hs _ _
  have hZd' : ∀ s ≠ 0, DifferentiableAt ℂ Z s := by
    intro s hs
    have h : DifferentiableAt ℂ (fun s ↦ s * riemannZeta (s + 1)) s :=
      differentiableAt_id.mul ((differentiableAt_riemannZeta (by simpa using hs)).comp s
        (differentiableAt_id.add_const 1))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using hZne t ht
  have hZd : Differentiable ℂ Z := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    swap
    · exact hZd' s hs
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
      ).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht using hZd' t ht
    rw [hZ, continuousAt_update_same]
    have hmap : Tendsto (fun s : ℂ ↦ s + 1) (𝓝[≠] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_add_const (1 : ℂ)).tendsto' 0 1 (zero_add 1)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine (riemannZeta_residue_one.comp hmap).congr fun t ↦ ?_
    simp
  set G : ℂ → ℂ := fun s ↦ 2 * HurwitzZeta.hurwitzZetaOdd (x : UnitAddCircle) s -
    (1 - 2 * x) * Z s with hG
  have hGd : Differentiable ℂ G :=
    ((HurwitzZeta.differentiable_hurwitzZetaOdd _).const_mul 2).sub (hZd.const_mul _)
  have hagree : ∀ s : ℂ, 1 < s.re → F s = G s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    have h1 := (HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc (a := x)
      ⟨hx.1.le, hx.2.le⟩ hs).mul_left 2
    have h2 : HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) ^ (-s - 1)) (riemannZeta (s + 1)) := by
      have hs' : 1 < (s + 1).re := by
        rw [add_re, one_re]
        linarith
      have hsum : Summable fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ (s + 1) := by
        have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs')
        exact this.congr fun n ↦ by rw [Nat.cast_add_one]
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs']
      refine hsum.hasSum.congr_fun fun n ↦ ?_
      rw [one_div, ← cpow_neg, neg_add', ofReal_add, ofReal_natCast, ofReal_one]
    have h3 := h1.sub (h2.mul_left (s * (1 - 2 * x)))
    have e : G s = 2 * HurwitzZeta.hurwitzZetaOdd (x : UnitAddCircle) s -
        s * (1 - 2 * x) * riemannZeta (s + 1) := by
      simp only [hG, hZne s hs0]
      ring
    rw [e]
    refine (h3.congr_fun fun n ↦ ?_).tsum_eq
    simp only [oddTerm, cpow_neg, one_div, ofReal_add, ofReal_sub, ofReal_natCast, ofReal_one]
    ring
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have h0U : (0 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have heq : F =ᶠ[𝓝 2] G := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with s hs using hagree s hs
  have hFa : AnalyticOnNhd ℂ F U := hFd.analyticOnNhd hUo
  have hGa : AnalyticOnNhd ℂ G U := hGd.differentiableOn.analyticOnNhd hUo
  have h : F 0 = G 0 :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hFa hGa hUc.isPreconnected h2U heq h0U
  have hF0 : F 0 = 0 := by
    have : ∀ n, oddTerm x n 0 = 0 := fun n ↦ by simp [oddTerm]
    simp only [hF, this, tsum_zero]
  have hZ0 : Z 0 = 1 := Function.update_self _ _ _
  rw [hF0] at h
  simp only [hG, hZ0, mul_one] at h
  linear_combination -h / 2

/-- `L(0, χ) = -B_{1,χ}` for a nontrivial Dirichlet character `χ`. -/
theorem LFunction_zero_eq_neg_bernoulliOne [NeZero C] {χ : DirichletCharacter ℂ C}
    (hχ : χ ≠ 1) : DirichletCharacter.LFunction χ 0 = -bernoulliOne χ := by
  have hC : C ≠ 1 := fun h ↦ hχ (DirichletCharacter.level_one' χ h)
  have h0 : χ 0 = 0 := DirichletCharacter.map_zero' χ hC
  have hsum : ∑ j : ZMod C, χ j = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have hterm : ∀ j : ZMod C, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0 =
      χ j * (1 / 2) - (C : ℂ)⁻¹ * (χ j * j.val) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · simp [h0]
    have hCpos : (0 : ℝ) < C := Nat.cast_pos.2 (NeZero.pos C)
    have hx : (j.val : ℝ) / C ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)) hCpos,
        (div_lt_one hCpos).2 (Nat.cast_lt.2 (ZMod.val_lt j))⟩
      rwa [Ne, ZMod.val_eq_zero]
    have hne : ZMod.toAddCircle j ≠ 0 := by rwa [Ne, ZMod.toAddCircle_eq_zero]
    have heven : HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) 0 = 0 := by
      rw [HurwitzZeta.hurwitzZetaEven_apply_zero, ite_eq_right hne]
    rw [HurwitzZeta.hurwitzZeta, heven, zero_add, ZMod.toAddCircle_apply,
      hurwitzZetaOdd_apply_zero hx]
    push_cast
    ring
  change ZMod.LFunction χ 0 = -bernoulliOne χ
  rw [ZMod.LFunction, neg_zero, cpow_zero, one_mul, Finset.sum_congr rfl fun j _ ↦ hterm j,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, zero_sub, ← Finset.mul_sum,
    bernoulliOne_eq_sum_val hC]

end LocalConstants
