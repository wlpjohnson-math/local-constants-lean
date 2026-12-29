module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LocalConstants.Local.Character

import Mathlib.Analysis.Complex.Norm
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.GroupTheory.Coset.Card
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Tate's local constant of a character, and stationary phase

Let `K` be a non-archimedean local field, `ψ` an additive character of `K` of level `ℓ`, and `θ` a
character of `K^×` with conductor exponent `a = a(θ)`. The local constant `ε(θ, 1/2, ψ)` is
*defined* here by Tate's Gauss-sum formula
`ε(θ, 1/2, ψ) = q_K^{-a/2} ∑_{u ∈ U_K/U_K^a} θ⁻¹(c u) ψ(c u)`, with `v_K(c) = ℓ - a`.
For `a = 0` the sum has one term, and the formula gives the usual value `θ(c)⁻¹`, `v_K(c) = ℓ`, for
unramified `θ` (`tateEpsilon_of_conductorExponent_eq_zero`). No comparison with Tate's local
functional equation is made.

## Main definitions

* `LocalConstants.unitQuotientSum K m n f`: the sum `∑_{u ∈ U_K^m/U_K^n} f(u)`.
* `LocalConstants.tateGaussSum θ ψ c`: the right-hand side of Tate's formula, for a given `c`.
* `LocalConstants.tateEpsilon θ ψ`: the local constant `ε(θ, 1/2, ψ)`.

## References

* J. Tate, *Number theoretic background*, §3.
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions `L`*, §§3–5.
* P. Deligne, G. Henniart, *Sur la variation, par torsion, des constantes locales d'équations
  fonctionnelles de fonctions `L`*, Théorème 4.6.
* The depth-bounded local converse paper, §2.3 and Proposition 2.5.
-/

@[expose] public section

open ValuativeRel

namespace LocalConstants

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ### Sums over quotients of the unit filtration -/

variable (K) in
/-- The sum `∑_{u ∈ U_K^m/U_K^n} f(u)`, for `m ≤ n` and a function `f` that is constant on the
cosets of `U_K^n` in `U_K^m`. Each coset is represented by an arbitrary element (`Quotient.out`);
the choice does not matter (`unitQuotientSum_eq_sum`). The quotient is finite
(`relIndex_unitFiltration`, `relIndex_unitFiltration_zero`), so the `finsum` is a genuine sum. -/
noncomputable def unitQuotientSum (m n : ℕ) (f : Kˣ → ℂ) : ℂ :=
  ∑ᶠ x : 𝒰[K] m ⧸ (𝒰[K] n).subgroupOf (𝒰[K] m), f (x.out : 𝒰[K] m)

private theorem finite_unitQuotient {m n : ℕ} (hmn : m ≤ n) :
    Finite (𝒰[K] m ⧸ (𝒰[K] n).subgroupOf (𝒰[K] m)) := by
  refine Nat.finite_of_card_ne_zero ?_
  change (𝒰[K] n).relIndex (𝒰[K] m) ≠ 0
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  rcases hmn.eq_or_lt with rfl | hlt
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [relIndex_unitFiltration_zero (by omega)]
    exact mul_ne_zero (by omega) (pow_ne_zero _ (by omega))
  · rw [relIndex_unitFiltration hm hmn]
    exact pow_ne_zero _ (by omega)

/-- The value of an invariant function at the representative of a coset. -/
private theorem apply_out_mk {m n : ℕ} {f : Kˣ → ℂ}
    (hf : ∀ u ∈ 𝒰[K] m, ∀ v ∈ 𝒰[K] n, f (u * v) = f u) (u : 𝒰[K] m) :
    f ((QuotientGroup.mk u : 𝒰[K] m ⧸ (𝒰[K] n).subgroupOf (𝒰[K] m)).out : 𝒰[K] m) = f u := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul ((𝒰[K] n).subgroupOf (𝒰[K] m)) u
  rw [hv]
  exact hf u u.property _ v.property

/-- `∑_{u ∈ U_K^m/U_K^n} f(u)` is the sum of `f` over any system `s` of representatives. -/
theorem unitQuotientSum_eq_sum {m n : ℕ} (hmn : m ≤ n) {f : Kˣ → ℂ}
    (hf : ∀ u ∈ 𝒰[K] m, ∀ v ∈ 𝒰[K] n, f (u * v) = f u) {s : Finset Kˣ}
    (hs : Set.BijOn (QuotientGroup.mk : Kˣ → Kˣ ⧸ 𝒰[K] n) s
      (QuotientGroup.mk '' (𝒰[K] m : Set Kˣ))) :
    unitQuotientSum K m n f = ∑ u ∈ s, f u := by
  have := finite_unitQuotient (K := K) hmn
  have : Fintype (𝒰[K] m ⧸ (𝒰[K] n).subgroupOf (𝒰[K] m)) := Fintype.ofFinite _
  have hmem (u : Kˣ) (hu : u ∈ s) : u ∈ 𝒰[K] m := by
    obtain ⟨v, hv, h⟩ := hs.mapsTo hu
    have := mul_mem hv (unitFiltration_antitone _ hmn (QuotientGroup.eq.1 h))
    rwa [mul_inv_cancel_left] at this
  rw [unitQuotientSum, finsum_eq_sum_of_fintype]
  symm
  refine Finset.sum_bij (fun u hu ↦ QuotientGroup.mk ⟨u, hmem u hu⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun u hu v hv h ↦ ?_) (fun x _ ↦ ?_) fun u hu ↦ ?_
  · have h' := QuotientGroup.eq.1 h
    exact hs.injOn hu hv (QuotientGroup.eq.2 h')
  · induction x using QuotientGroup.induction_on with
    | H w =>
      obtain ⟨u, hu, h⟩ := hs.surjOn ⟨w, w.property, rfl⟩
      have h' := QuotientGroup.eq.1 h
      exact ⟨u, hu, QuotientGroup.eq.2 h'⟩
  · exact (apply_out_mk hf ⟨u, hmem u hu⟩).symm

/-- Translating the summand does not change the sum. -/
private theorem unitQuotientSum_mul_right {m n : ℕ} (hmn : m ≤ n) {f : Kˣ → ℂ}
    (hf : ∀ u ∈ 𝒰[K] m, ∀ v ∈ 𝒰[K] n, f (u * v) = f u) {w : Kˣ} (hw : w ∈ 𝒰[K] m) :
    unitQuotientSum K m n (fun u ↦ f (u * w)) = unitQuotientSum K m n f := by
  have := finite_unitQuotient (K := K) hmn
  have hf' : ∀ u ∈ 𝒰[K] m, ∀ v ∈ 𝒰[K] n, f (u * v * w) = f (u * w) := fun u hu v hv ↦ by
    rw [mul_right_comm]
    exact hf _ (mul_mem hu hw) v hv
  refine finsum_eq_of_bijective (fun x ↦ x * QuotientGroup.mk ⟨w, hw⟩)
    (Equiv.mulRight _).bijective fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul]
    exact (apply_out_mk (f := fun u ↦ f (u * w)) hf' u).trans
      (apply_out_mk hf (u * ⟨w, hw⟩)).symm

/-- A function invariant under `U^k` is summed over `U^m/U^k`. -/
private theorem unitQuotientSum_eq_relIndex_mul {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    {f : Kˣ → ℂ} (hf : ∀ u ∈ 𝒰[K] m, ∀ v ∈ 𝒰[K] k, f (u * v) = f u) :
    unitQuotientSum K m n f = (𝒰[K] n).relIndex (𝒰[K] k) * unitQuotientSum K m k f := by
  have := finite_unitQuotient (K := K) (hmk.trans hkn)
  have := finite_unitQuotient (K := K) hmk
  have hle : (𝒰[K] n).subgroupOf (𝒰[K] m) ≤ (𝒰[K] k).subgroupOf (𝒰[K] m) :=
    fun _ hx ↦ unitFiltration_antitone _ hkn hx
  set E := Subgroup.quotientEquivProdOfLE hle with hE
  have : Finite ((𝒰[K] k).subgroupOf (𝒰[K] m) ⧸
      ((𝒰[K] n).subgroupOf (𝒰[K] m)).subgroupOf ((𝒰[K] k).subgroupOf (𝒰[K] m))) :=
    Finite.of_injective (β := 𝒰[K] m ⧸ (𝒰[K] n).subgroupOf (𝒰[K] m))
      (fun z ↦ E.symm (1, z)) fun a b h ↦ (Prod.ext_iff.1 (E.symm.injective h)).2
  have := Fintype.ofFinite (𝒰[K] m ⧸ (𝒰[K] n).subgroupOf (𝒰[K] m))
  have := Fintype.ofFinite (𝒰[K] m ⧸ (𝒰[K] k).subgroupOf (𝒰[K] m))
  have := Fintype.ofFinite ((𝒰[K] k).subgroupOf (𝒰[K] m) ⧸
    ((𝒰[K] n).subgroupOf (𝒰[K] m)).subgroupOf ((𝒰[K] k).subgroupOf (𝒰[K] m)))
  have hcard : Fintype.card ((𝒰[K] k).subgroupOf (𝒰[K] m) ⧸
      ((𝒰[K] n).subgroupOf (𝒰[K] m)).subgroupOf ((𝒰[K] k).subgroupOf (𝒰[K] m))) =
      (𝒰[K] n).relIndex (𝒰[K] k) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.relIndex_subgroupOf
      (unitFiltration_antitone _ hmk)]
    rfl
  have hterm (x : 𝒰[K] m ⧸ (𝒰[K] n).subgroupOf (𝒰[K] m)) :
      f (x.out : 𝒰[K] m) = f ((E x).1.out : 𝒰[K] m) := by
    induction x using QuotientGroup.induction_on with
    | H u =>
      have h1 : (E (QuotientGroup.mk u)).1 = QuotientGroup.mk u := rfl
      have hfn : ∀ u ∈ 𝒰[K] m, ∀ v ∈ 𝒰[K] n, f (u * v) = f u :=
        fun u hu v hv ↦ hf u hu v (unitFiltration_antitone _ hkn hv)
      rw [h1, apply_out_mk hfn, apply_out_mk hf]
  simp only [unitQuotientSum, finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x,
    Equiv.sum_comp E (fun p ↦ f (p.1.out : 𝒰[K] m)), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

/-! ### The local constant -/

/-- The right-hand side of Tate's formula for a given `c`:
`q_K^{-a/2} ∑_{u ∈ U_K/U_K^a} θ⁻¹(c u) ψ(c u)`, where `a = a(θ)`. -/
noncomputable def tateGaussSum (θ : Kˣ →* ℂˣ) (ψ : AddChar K ℂ) (c : Kˣ) : ℂ :=
  (((Nat.card 𝓀[K] : ℝ) ^ (-(conductorExponent θ : ℝ) / 2) : ℝ) : ℂ) *
    unitQuotientSum K 0 (conductorExponent θ)
      (fun u ↦ ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ψ ((c * u : Kˣ) : K))

/-- **Tate's local constant** `ε(θ, 1/2, ψ)` of a character `θ` of `K^×`, defined by Tate's formula
`q_K^{-a/2} ∑_{u ∈ U_K/U_K^a} θ⁻¹(c u) ψ(c u)`, where `a = a(θ)` and `c` is a chosen element with
`v_K(c) = ℓ - a`, `ℓ` the level of `ψ`. It does not depend on `c`
(`tateEpsilon_eq_tateGaussSum`). -/
noncomputable def tateEpsilon (θ : Kˣ →* ℂˣ) (ψ : AddChar K ℂ) : ℂ :=
  tateGaussSum θ ψ
    (Classical.epsilon fun c : Kˣ ↦ 𝓋[K] (c : K) = (level ψ - conductorExponent θ : ℤ))

variable {θ : Kˣ →* ℂˣ} {ψ : AddChar K ℂ} {l : ℤ}

private theorem apply_eq_one_of_conductorExponent_le (hθ : IsSmooth θ) {m : ℕ}
    (hm : conductorExponent θ ≤ m) {u : Kˣ} (hu : u ∈ 𝒰[K] m) : θ u = 1 :=
  (conductorExponent_le_iff hθ).1 hm u hu

/-- The summand of Tate's formula is invariant under `U^a`. -/
private theorem summand_invariant (hθ : IsSmooth θ) (hψ : HasLevel ψ l) {c : Kˣ}
    (hc : 𝓋[K] (c : K) = (l - conductorExponent θ : ℤ)) :
    ∀ u ∈ 𝒰[K] 0, ∀ v ∈ 𝒰[K] (conductorExponent θ),
      ((θ⁻¹ (c * (u * v)) : ℂˣ) : ℂ) * ψ ((c * (u * v) : Kˣ) : K) =
        ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ψ ((c * u : Kˣ) : K) := by
  intro u hu v hv
  have h1 : θ⁻¹ (c * (u * v)) = θ⁻¹ (c * u) := by
    rw [← mul_assoc, map_mul _ (c * u), MonoidHom.inv_apply θ v,
      apply_eq_one_of_conductorExponent_le hθ le_rfl hv, inv_one, mul_one]
  have h2 : ψ ((c * (u * v) : Kˣ) : K) = ψ ((c * u : Kˣ) : K) := by
    have e : ((c * (u * v) : Kˣ) : K) = (c * u : Kˣ) + (c * u : K) * ((v : K) - 1) := by
      push_cast
      ring
    have h : ψ ((c * u : K) * ((v : K) - 1)) = 1 := by
      refine hψ.1 _ ?_
      rw [mem_primeZPow, AddValuation.map_mul, AddValuation.map_mul, hc,
        mem_unitFiltration_zero.1 hu, add_zero]
      refine le_trans ?_ (add_le_add le_rfl hv.2)
      rw [← WithTop.coe_add, sub_add_cancel]
    rw [e, AddChar.map_add_eq_mul, h, mul_one]
  rw [h1, h2]

private theorem tateGaussSum_eq_of_valuation_eq (hθ : IsSmooth θ) (hψ : HasLevel ψ l) {c c' : Kˣ}
    (hc : 𝓋[K] (c : K) = (l - conductorExponent θ : ℤ))
    (hc' : 𝓋[K] (c' : K) = (l - conductorExponent θ : ℤ)) :
    tateGaussSum θ ψ c' = tateGaussSum θ ψ c := by
  have hw : c⁻¹ * c' ∈ 𝒰[K] 0 := by
    rw [mem_unitFiltration_zero]
    have h : (c : K) * ((c⁻¹ * c' : Kˣ) : K) = c' := by
      rw [← Units.val_mul, mul_inv_cancel_left]
    rw [← h, AddValuation.map_mul, hc] at hc'
    exact WithTop.add_left_cancel WithTop.coe_ne_top (hc'.trans (add_zero _).symm)
  unfold tateGaussSum
  congr 1
  have key := unitQuotientSum_mul_right (K := K) (Nat.zero_le (conductorExponent θ))
    (f := fun u : Kˣ ↦ ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ψ ((c * u : Kˣ) : K))
    (summand_invariant hθ hψ hc) hw
  refine Eq.trans ?_ key
  congr 1
  funext u
  simp only [show c * (u * (c⁻¹ * c')) = c' * u by
    rw [mul_left_comm, mul_inv_cancel_left, mul_comm]]

private theorem exists_valuation_eq (m : ℤ) : ∃ c : Kˣ, 𝓋[K] (c : K) = m :=
  exists_normalizedValuation_eq K m

/-- **Tate's formula**, for every `c` with `v_K(c) = ℓ - a(θ)`. -/
theorem tateEpsilon_eq_tateGaussSum (hθ : IsSmooth θ) (hψ : HasLevel ψ l) {c : Kˣ}
    (hc : 𝓋[K] (c : K) = (l - conductorExponent θ : ℤ)) :
    tateEpsilon θ ψ = tateGaussSum θ ψ c := by
  have h := Classical.epsilon_spec (exists_valuation_eq (K := K) (level ψ - conductorExponent θ))
  rw [hψ.level_eq] at h
  refine tateGaussSum_eq_of_valuation_eq hθ hψ hc ?_
  rwa [hψ.level_eq]

/-- The local constant of an unramified character: `ε(θ, 1/2, ψ) = θ(c)⁻¹` with `v_K(c) = ℓ`. -/
theorem tateEpsilon_of_conductorExponent_eq_zero (hθ : IsSmooth θ) (ha : conductorExponent θ = 0)
    (hψ : HasLevel ψ l) {c : Kˣ} (hc : 𝓋[K] (c : K) = l) :
    tateEpsilon θ ψ = ((θ c)⁻¹ : ℂˣ) := by
  have hc' : 𝓋[K] (c : K) = (l - conductorExponent θ : ℤ) := by rwa [ha, Nat.cast_zero, sub_zero]
  have hinv := summand_invariant hθ hψ hc'
  rw [ha] at hinv
  have hbij : Set.BijOn (QuotientGroup.mk : Kˣ → Kˣ ⧸ 𝒰[K] 0) ({1} : Finset Kˣ)
      (QuotientGroup.mk '' (𝒰[K] 0 : Set Kˣ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu
      exact ⟨1, one_mem _, by rw [hu]⟩
    · rw [Finset.coe_singleton]
      exact Set.injOn_singleton _ _
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨1, by simp, QuotientGroup.eq.2 ?_⟩
      rwa [inv_one, one_mul]
  have hψc : ψ (c : K) = 1 := hψ.1 _ (mem_primeZPow.2 hc.ge)
  rw [tateEpsilon_eq_tateGaussSum hθ hψ hc', tateGaussSum, ha,
    unitQuotientSum_eq_sum le_rfl hinv hbij, Finset.sum_singleton, mul_one, hψc, mul_one,
    MonoidHom.inv_apply, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, Complex.ofReal_one,
    one_mul]

/-- **Change of additive character**: `ε(θ, 1/2, ψ(β ·)) = θ(β) ε(θ, 1/2, ψ)`. -/
theorem tateEpsilon_mulShift (hθ : IsSmooth θ) (hψ : HasLevel ψ l) (β : Kˣ) :
    tateEpsilon θ (ψ.mulShift β) = θ β * tateEpsilon θ ψ := by
  obtain ⟨k, hk⟩ := exists_normalizedValuation_coe β.ne_zero
  obtain ⟨c, hc⟩ := exists_valuation_eq (K := K) (l - conductorExponent θ)
  have hc' : 𝓋[K] ((β⁻¹ * c : Kˣ) : K) = (l - k - conductorExponent θ : ℤ) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, AddValuation.map_mul, AddValuation.map_inv, hk,
      hc, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, WithTop.coe_inj]
    ring
  rw [tateEpsilon_eq_tateGaussSum hθ (hψ.mulShift hk) hc', tateEpsilon_eq_tateGaussSum hθ hψ hc,
    tateGaussSum, tateGaussSum, mul_left_comm (θ β : ℂ)]
  congr 1
  unfold unitQuotientSum
  rw [mul_finsum']
  · refine finsum_congr fun x ↦ ?_
    have h1 : (β : K) * ((β⁻¹ * c * (x.out : 𝒰[K] 0) : Kˣ) : K) =
        ((c * (x.out : 𝒰[K] 0) : Kˣ) : K) := by
      rw [← Units.val_mul, mul_assoc, mul_inv_cancel_left]
    have h2 : θ⁻¹ (β⁻¹ * c * (x.out : 𝒰[K] 0)) = θ β * θ⁻¹ (c * (x.out : 𝒰[K] 0)) := by
      rw [mul_assoc, map_mul, MonoidHom.inv_apply θ β⁻¹, map_inv, inv_inv]
    simp only [AddChar.mulShift_apply]
    rw [h1, h2, Units.val_mul, mul_assoc]
  · have := finite_unitQuotient (K := K) (Nat.zero_le (conductorExponent θ))
    exact Set.toFinite _

/-! ### The absolute value of the Gauss sum -/

/-- The absolute value of a Gauss sum over a finite ring: if the additive character `ψ` is primitive
and the multiplicative character `χ` satisfies `∑ χ(x) ψ(t x) = 0` for non-units `t`, then
`G \bar G = |R|`. -/
private theorem gaussSum_mul_conj {R : Type*} [CommRing R] [Fintype R]
    [Nontrivial R] (χ : MulChar R ℂ) (ψ : AddChar R ℂ)
    (hχ : ∀ x : Rˣ, ‖χ x‖ = 1) (hψ : ψ.IsPrimitive)
    (hnonunit : ∀ t : R, ¬ IsUnit t → ∑ x, χ x * ψ (t * x) = 0) :
    (∑ x, χ x * ψ x) * starRingEnd ℂ (∑ x, χ x * ψ x) = Fintype.card R := by
  classical
  set G := ∑ x, χ x * ψ x with hG
  set S : R → ℂ := fun t ↦ ∑ x, χ x * ψ (t * x) with hS
  have hunit (t : Rˣ) : S t * starRingEnd ℂ (S t) = G * starRingEnd ℂ G := by
    have h : χ t * S t = G := by
      rw [hS, hG, Finset.mul_sum]
      refine Fintype.sum_equiv t.mulLeft _ _ fun x ↦ ?_
      change (χ t : ℂ) * (χ x * ψ (t * x)) = χ (t * x) * ψ (t * x)
      rw [map_mul χ, mul_assoc]
    have h1 : χ t * starRingEnd ℂ (χ t) = 1 := by
      rw [Complex.mul_conj', hχ, Complex.ofReal_one, one_pow]
    rw [← h, map_mul, mul_mul_mul_comm, h1, one_mul]
  have hsum : ∑ t, S t * starRingEnd ℂ (S t) =
      (Fintype.card Rˣ : ℂ) * (G * starRingEnd ℂ G) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Units.val : Rˣ → R))),
      Finset.sum_image Units.val_injective.injOn, Finset.sum_congr rfl fun t _ ↦ hunit t,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    intro t _ ht
    have : ¬ IsUnit t := fun h ↦ ht (Finset.mem_image.2 ⟨h.unit, Finset.mem_univ _, rfl⟩)
    have h0 : S t = 0 := hnonunit t this
    rw [h0, zero_mul]
  have hpars : ∑ t, S t * starRingEnd ℂ (S t) =
      (Fintype.card R : ℂ) * ∑ x : R, χ x * starRingEnd ℂ (χ x) := by
    have hconj (z : R) : starRingEnd ℂ (ψ z) = ψ (-z) := by
      rw [AddChar.map_neg_eq_conj]
    have horth (x y : R) : ∑ t, ψ (t * x) * starRingEnd ℂ (ψ (t * y)) =
        if x = y then (Fintype.card R : ℂ) else 0 := by
      have (t : R) : ψ (t * x) * starRingEnd ℂ (ψ (t * y)) = ψ (t * (x - y)) := by
        rw [hconj, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
      simp only [this]
      rw [AddChar.sum_mulShift (x - y) hψ]
      simp [sub_eq_zero]
    calc ∑ t, S t * starRingEnd ℂ (S t)
        = ∑ x, ∑ y, χ x * starRingEnd ℂ (χ y) *
            ∑ t, ψ (t * x) * starRingEnd ℂ (ψ (t * y)) := by
          simp only [hS, map_sum, map_mul]
          simp only [Finset.sum_mul_sum]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      _ = _ := by
          simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hnorm : ∑ x : R, χ x * starRingEnd ℂ (χ x) = Fintype.card Rˣ := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Units.val : Rˣ → R))),
      Finset.sum_image Units.val_injective.injOn, Finset.sum_congr rfl fun (t : Rˣ) _ ↦ show
        χ (t : R) * starRingEnd ℂ (χ t) = 1 by
          rw [Complex.mul_conj', hχ, Complex.ofReal_one, one_pow],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    intro t _ ht
    have : ¬ IsUnit t := fun h ↦ ht (Finset.mem_image.2 ⟨h.unit, Finset.mem_univ _, rfl⟩)
    rw [χ.map_nonunit this, zero_mul]
  have h0 : (Fintype.card Rˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine mul_left_cancel₀ h0 ?_
  rw [← hsum, hpars, hnorm, mul_comm]

/-- `|∑_{u ∈ U/U^a} θ⁻¹(u) ψ(c u)|² = q^a` for `a = a(θ) ≥ 1`. -/
private theorem unitQuotientSum_mul_conj (hθ : IsSmooth θ) (hψ : HasLevel ψ l)
    (ha : 1 ≤ conductorExponent θ) {c : K}
    (hc : 𝓋[K] c = (l - conductorExponent θ : ℤ)) :
    let S := unitQuotientSum K 0 (conductorExponent θ)
      (fun u ↦ ((θ⁻¹ u : ℂˣ) : ℂ) * ψ (c * u))
    S * starRingEnd ℂ S = (Nat.card 𝓀[K] : ℂ) ^ conductorExponent θ := by
  classical
  intro S
  set a := conductorExponent θ with haa
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  set I : Ideal 𝒪[K] := 𝓂[K] ^ a with hI
  set R := 𝒪[K] ⧸ I with hR
  have hmk (x y : 𝒪[K]) : (Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) ↔
      ((a : ℤ) : WithTop ℤ) ≤ 𝓋[K] ((x : K) - y) := by
    rw [Ideal.Quotient.eq, hI, mem_maximalIdeal_pow_iff, AddSubgroupClass.coe_sub]
  have hcardR : Nat.card R = Nat.card 𝓀[K] ^ a := by
    have h := cardQuot_pow_of_prime (P := 𝓂[K]) (i := a)
      (IsDiscreteValuationRing.not_a_field _)
    rwa [Submodule.cardQuot_apply, Submodule.cardQuot_apply] at h
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact pow_ne_zero _ (by omega))
  have : Fintype R := Fintype.ofFinite _
  have hItop : I ≠ ⊤ := by
    rw [hI, Ne, Ideal.pow_eq_top_iff]
    push Not
    exact ⟨(IsLocalRing.maximalIdeal.isMaximal _).ne_top, by omega⟩
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.2 hItop
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  -- `U^0 / U^a ≃ Rˣ`
  have hint (u : 𝒰[K] 0) : ((u : Kˣ) : K) ∈ 𝒪[K] :=
    zero_le_normalizedValuation_iff.1 (mem_unitFiltration_zero.1 u.property).ge
  let g : 𝒰[K] 0 →* R :=
    { toFun := fun u ↦ Ideal.Quotient.mk I ⟨_, hint u⟩
      map_one' := map_one (Ideal.Quotient.mk I)
      map_mul' := fun x y ↦ by
        rw [← map_mul]
        rfl }
  let π : 𝒰[K] 0 →* Rˣ := g.toHomUnits
  have hπ (u : 𝒰[K] 0) : (π u : R) = Ideal.Quotient.mk I ⟨_, hint u⟩ := rfl
  have hker : π.ker = (𝒰[K] a).subgroupOf (𝒰[K] 0) := by
    ext u
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_unitFiltration_of_pos (by omega),
      Units.ext_iff, hπ, Units.val_one, ← map_one (Ideal.Quotient.mk I), hmk]
    rfl
  have hsurj : Function.Surjective π := by
    intro y
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := I) (y : R)
    have hzu : IsUnit z := isUnit_of_map_unit (Ideal.Quotient.mk I) z (hz ▸ y.isUnit)
    have hzv := integer_isUnit_iff.1 hzu
    have hz0 : (z : K) ≠ 0 := by
      intro h0
      simp [h0] at hzv
    refine ⟨⟨Units.mk0 _ hz0, mem_unitFiltration_zero.2 hzv⟩, Units.ext ?_⟩
    rw [hπ, ← hz]
    rfl
  let E : 𝒰[K] 0 ⧸ (𝒰[K] a).subgroupOf (𝒰[K] 0) ≃* Rˣ :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hsurj)
  have hE (u : 𝒰[K] 0) : E (QuotientGroup.mk u) = π u := rfl
  -- the multiplicative character of `R` given by `θ⁻¹`
  have htriv (u : 𝒰[K] 0) (hu : π u = 1) : θ u = 1 := by
    have : u ∈ π.ker := hu
    rw [hker] at this
    exact apply_eq_one_of_conductorExponent_le hθ haa.ge this
  let θ0 : Rˣ →* ℂˣ :=
    (QuotientGroup.lift ((𝒰[K] a).subgroupOf (𝒰[K] 0)) (θ⁻¹.comp (𝒰[K] 0).subtype)
      fun u hu ↦ inv_eq_one.2 (apply_eq_one_of_conductorExponent_le hθ haa.ge hu)).comp
      E.symm.toMonoidHom
  have hθ0 (u : 𝒰[K] 0) : θ0 (π u) = (θ u)⁻¹ := by
    have h : E.symm (π u) = QuotientGroup.mk u := by rw [← hE, E.symm_apply_apply]
    simp only [θ0, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, h]
    rfl
  set χ : MulChar R ℂ := MulChar.ofUnitHom θ0 with hχdef
  have hχ (u : 𝒰[K] 0) : χ (π u) = (((θ u)⁻¹ : ℂˣ) : ℂ) := by
    rw [hχdef, MulChar.ofUnitHom_coe, hθ0]
  have hχnorm (x : Rˣ) : ‖χ x‖ = 1 := by
    have h : χ x ^ Fintype.card Rˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one h Fintype.card_ne_zero
  -- the additive character of `R` given by `x ↦ ψ (c x)`
  have hψ0 (x : 𝒪[K]) (hx : x ∈ I) : ψ (c * x) = 1 := by
    rw [hI, mem_maximalIdeal_pow_iff] at hx
    exact (hψ.forall_apply_mul_eq_one_iff c a).2 (mem_primeZPow.2 hc.ge) _ hx
  let ψR : AddChar R ℂ := AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift I.toAddSubgroup
      (AddChar.toAddMonoidHomEquiv ((ψ.mulShift c).compAddMonoidHom 𝒪[K].subtype.toAddMonoidHom))
      fun x hx ↦ by
        change Additive.ofMul (ψ (c * x)) = 0
        rw [hψ0 x hx, ofMul_one])
  have hψR (x : 𝒪[K]) : ψR (Ideal.Quotient.mk I x) = ψ (c * x) := rfl
  have hprim : ψR.IsPrimitive := by
    intro z hz h
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine hz (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    have h1 : c * z ∈ 𝔭[K] (l - 0) := by
      refine (hψ.forall_apply_mul_eq_one_iff (c * z) 0).1 fun x hx ↦ ?_
      have hx' : x ∈ 𝒪[K] := zero_le_normalizedValuation_iff.1 hx
      have := DFunLike.congr_fun h (Ideal.Quotient.mk I ⟨x, hx'⟩)
      rw [AddChar.mulShift_apply, ← map_mul, hψR, one_apply] at this
      rwa [mul_assoc]
    rw [hI, mem_maximalIdeal_pow_iff]
    rw [mem_primeZPow, sub_zero, AddValuation.map_mul, hc] at h1
    refine (WithTop.add_le_add_iff_left (x := ((l - a : ℤ) : WithTop ℤ)) WithTop.coe_ne_top).1 ?_
    rwa [← WithTop.coe_add, sub_add_cancel]
  -- the character is primitive: the twisted sums vanish at non-units
  have hnonunit (t : R) (ht : ¬ IsUnit t) : ∑ x, χ x * ψR (t * x) = 0 := by
    have : ¬ a ≤ a - 1 := by omega
    rw [haa, conductorExponent_le_iff hθ, ← haa] at this
    push Not at this
    obtain ⟨s, hs, hs1⟩ := this
    set s0 : 𝒰[K] 0 := ⟨s, unitFiltration_antitone _ (Nat.zero_le _) hs⟩ with hs0
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    have htm : (1 : WithTop ℤ) ≤ 𝓋[K] (t : K) := by
      rw [← mem_maximalIdeal_iff_normalizedValuation, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff]
      exact fun h ↦ ht (h.map _)
    have hts : Ideal.Quotient.mk I t * (π s0 : R) = Ideal.Quotient.mk I t := by
      rw [hπ, ← map_mul, hmk]
      have e : (((t * ⟨_, hint s0⟩ : 𝒪[K]) : K) - t) = (t : K) * ((s : K) - 1) := by
        rw [mul_sub, mul_one]
        rfl
      rw [e, AddValuation.map_mul]
      refine le_trans ?_ (add_le_add htm hs.2)
      rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
      omega
    have h : χ (π s0) * ∑ x, χ x * ψR (Ideal.Quotient.mk I t * x) =
        ∑ x, χ x * ψR (Ideal.Quotient.mk I t * x) := by
      conv_rhs => rw [← Equiv.sum_comp (π s0).mulLeft]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Units.mulLeft_apply, map_mul χ, ← mul_assoc (Ideal.Quotient.mk I t), hts, mul_assoc]
    have hne : χ (π s0) ≠ 1 := by
      rw [hχ, Ne, Units.val_eq_one, inv_eq_one]
      exact hs1
    by_contra h0
    exact hne ((mul_eq_right₀ h0).1 h)
  -- compare the two sums
  have hSG : S = ∑ x, χ x * ψR x := by
    have := finite_unitQuotient (K := K) (Nat.zero_le a)
    have := Fintype.ofFinite (𝒰[K] 0 ⧸ (𝒰[K] a).subgroupOf (𝒰[K] 0))
    have hsupp : ∑ x, χ x * ψR x = ∑ x : Rˣ, χ x * ψR x := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Units.val : Rˣ → R))),
        Finset.sum_image Units.val_injective.injOn]
      intro t _ ht
      have : ¬ IsUnit t := fun h ↦ ht (Finset.mem_image.2 ⟨h.unit, Finset.mem_univ _, rfl⟩)
      rw [χ.map_nonunit this, zero_mul]
    rw [hsupp, ← Equiv.sum_comp E.toEquiv]
    change unitQuotientSum K 0 a _ = _
    rw [unitQuotientSum, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : E x = π x.out := by rw [← hE, QuotientGroup.out_eq']
    change _ = χ (E x) * ψR (E x)
    rw [hx, hχ, hπ, hψR, MonoidHom.inv_apply]
  rw [hSG, gaussSum_mul_conj χ ψR hχnorm hprim hnonunit, ← Nat.card_eq_fintype_card, hcardR,
    Nat.cast_pow]

/-- Tate's Gauss sum is `q^{-a/2} θ(c)⁻¹` times a sum of absolute value `q^{a/2}`. -/
private theorem exists_tateEpsilon_eq (hθ : IsSmooth θ) (hψ : HasLevel ψ l) :
    ∃ (c : Kˣ) (S : ℂ), tateEpsilon θ ψ =
        (((Nat.card 𝓀[K] : ℝ) ^ (-(conductorExponent θ : ℝ) / 2) : ℝ) : ℂ) *
          (((θ c)⁻¹ : ℂˣ) * S) ∧
      ‖S‖ = (Nat.card 𝓀[K] : ℝ) ^ ((conductorExponent θ : ℝ) / 2) := by
  obtain ⟨c, hc⟩ := exists_valuation_eq (K := K) (l - conductorExponent θ)
  rcases Nat.eq_zero_or_pos (conductorExponent θ) with ha | ha
  · refine ⟨c, 1, ?_, by simp [ha]⟩
    rw [tateEpsilon_of_conductorExponent_eq_zero hθ ha hψ (c := c)
      (by rw [hc, ha, Nat.cast_zero, sub_zero]), ha]
    simp
  set S := unitQuotientSum K 0 (conductorExponent θ)
    (fun u ↦ ((θ⁻¹ u : ℂˣ) : ℂ) * ψ (c * u)) with hS
  refine ⟨c, S, ?_, ?_⟩
  · rw [tateEpsilon_eq_tateGaussSum hθ hψ hc, tateGaussSum, hS]
    congr 1
    unfold unitQuotientSum
    rw [mul_finsum']
    · refine finsum_congr fun x ↦ ?_
      simp only [MonoidHom.inv_apply, map_mul, Units.val_mul, mul_assoc]
    · have := finite_unitQuotient (K := K) (Nat.zero_le (conductorExponent θ))
      exact Set.toFinite _
  · have h : S * starRingEnd ℂ S = (Nat.card 𝓀[K] : ℂ) ^ conductorExponent θ :=
      unitQuotientSum_mul_conj hθ hψ ha hc
    rw [Complex.mul_conj'] at h
    have h' : ‖S‖ ^ 2 = (Nat.card 𝓀[K] : ℝ) ^ conductorExponent θ := by exact_mod_cast h
    have hq : (0 : ℝ) ≤ Nat.card 𝓀[K] := Nat.cast_nonneg _
    refine (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hq _) two_ne_zero).1 ?_
    rw [h', ← Real.rpow_natCast ((Nat.card 𝓀[K] : ℝ) ^ _) 2, ← Real.rpow_mul hq,
      Nat.cast_two, div_mul_cancel₀ _ (two_ne_zero' ℝ), Real.rpow_natCast]

theorem tateEpsilon_ne_zero (hθ : IsSmooth θ) (hψ : HasLevel ψ l) : tateEpsilon θ ψ ≠ 0 := by
  obtain ⟨c, S, h, hS⟩ := exists_tateEpsilon_eq hθ hψ
  have hq : (0 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast Nat.card_pos (α := 𝓀[K])
  rw [h]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hq _).ne')
    (mul_ne_zero (Units.ne_zero _) (norm_pos_iff.1 ?_))
  rw [hS]
  exact Real.rpow_pos_of_pos hq _

/-- The local constant at `s = 1/2` of a unitary character has absolute value one. -/
theorem norm_tateEpsilon (hθ : IsSmooth θ) (hψ : HasLevel ψ l) (h : ∀ x, ‖(θ x : ℂ)‖ = 1) :
    ‖tateEpsilon θ ψ‖ = 1 := by
  obtain ⟨c, S, he, hS⟩ := exists_tateEpsilon_eq hθ hψ
  have hq : (0 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast Nat.card_pos (α := 𝓀[K])
  rw [he, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hq.le _), hS,
    Units.val_inv_eq_inv_val, norm_inv, h, inv_one, one_mul, ← Real.rpow_add hq,
    neg_div, neg_add_cancel, Real.rpow_zero]

/-! ### Stationary phase and Deligne's twisting formula -/

/-- **Stationary phase.** If `a = a(θ) ≥ 2` and `c` is a leading element of `θ`, then
`ε(θ, 1/2, ψ) = q_K^{a/2 - ⌈a/2⌉} ∑_{u ∈ U_K^⌊a/2⌋/U_K^⌈a/2⌉} θ⁻¹(c u) ψ(c u)`. -/
theorem tateEpsilon_eq_unitQuotientSum (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) {c : Kˣ}
    (hc : IsLeadingElement ψ θ c) :
    tateEpsilon θ ψ =
      (((Nat.card 𝓀[K] : ℝ) ^
        ((conductorExponent θ : ℝ) / 2 - ((conductorExponent θ + 1) / 2 : ℕ)) : ℝ) : ℂ) *
        unitQuotientSum K (conductorExponent θ / 2) ((conductorExponent θ + 1) / 2)
          (fun u ↦ ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ψ ((c * u : Kˣ) : K)) := by
  classical
  have hθ : IsSmooth θ := isSmooth_of_conductorExponent_pos (by omega)
  have hcv := hc.normalizedValuation_eq hψ ha
  rw [tateEpsilon_eq_tateGaussSum hθ hψ hcv, tateGaussSum]
  have hinv := summand_invariant hθ hψ hcv
  set f : Kˣ → ℂ := fun u ↦ ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ψ ((c * u : Kˣ) : K) with hf
  set a := conductorExponent θ with haa
  set h := (a + 1) / 2 with hh
  set j := a / 2 with hj
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hja : j ≤ h := by omega
  have hha : h ≤ a := by omega
  -- translation by `U^h` multiplies the summand by an additive character
  have htwist (u : Kˣ) (hu : u ∈ 𝒰[K] 0) (t : Kˣ) (ht : t ∈ 𝒰[K] h) :
      f (u * t) = f u * ψ (c * (((u : K) - 1) * ((t : K) - 1))) := by
    have h1 : (θ t : ℂ) = ψ (c * ((t : K) - 1)) := hc t (by rwa [← haa, ← hh])
    have h2 : ψ ((c * (u * t) : Kˣ) : K) = ψ ((c * u : Kˣ) : K) *
        (ψ (c * ((t : K) - 1)) * ψ (c * (((u : K) - 1) * ((t : K) - 1)))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    have h3 : ((θ⁻¹ (c * (u * t)) : ℂˣ) : ℂ) =
        ((θ⁻¹ (c * u) : ℂˣ) : ℂ) * ((θ t : ℂ))⁻¹ := by
      rw [← mul_assoc, map_mul, Units.val_mul, MonoidHom.inv_apply θ t,
        Units.val_inv_eq_inv_val]
    have h4 : ψ (c * ((t : K) - 1)) ≠ 0 := (ψ.val_isUnit _).ne_zero
    simp only [hf]
    rw [h2, h3, h1]
    field_simp
  -- averaging over `U^h / U^a`
  have := finite_unitQuotient (K := K) hha
  have := finite_unitQuotient (K := K) (Nat.zero_le a)
  have := Fintype.ofFinite (𝒰[K] h ⧸ (𝒰[K] a).subgroupOf (𝒰[K] h))
  have := Fintype.ofFinite (𝒰[K] 0 ⧸ (𝒰[K] a).subgroupOf (𝒰[K] 0))
  have hsum : unitQuotientSum K 0 a f = ∑ x : 𝒰[K] 0 ⧸ (𝒰[K] a).subgroupOf (𝒰[K] 0),
      if ((x.out : 𝒰[K] 0) : Kˣ) ∈ 𝒰[K] j then f (x.out : 𝒰[K] 0) else 0 := by
    set T := 𝒰[K] h ⧸ (𝒰[K] a).subgroupOf (𝒰[K] h) with hT
    have hT0 : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    -- the character `t ↦ ψ (c (u - 1) (t - 1))` of `U^h / U^a`
    have hchar (u : Kˣ) (hu : u ∈ 𝒰[K] 0) :
        ∑ t : T, ψ (c * (((u : K) - 1) * (((t.out : 𝒰[K] h) : Kˣ) - 1 : K))) =
          if u ∈ 𝒰[K] j then (Fintype.card T : ℂ) else 0 := by
      have hu1 : 0 ≤ 𝓋[K] ((u : K) - 1) :=
        (𝓋[K]).map_le_sub (mem_unitFiltration_zero.1 hu).ge (by simp)
      have hmem : u ∈ 𝒰[K] j ↔ (c : K) * ((u : K) - 1) ∈ 𝔭[K] (l - h) := by
        rw [mem_unitFiltration_of_pos (by omega), mem_primeZPow, AddValuation.map_mul, hcv,
          show l - (h : ℤ) = (l - a) + j by omega, WithTop.coe_add]
        exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).symm
      set g : Kˣ → ℂ := fun t ↦ ψ (c * (((u : K) - 1) * ((t : K) - 1))) with hg
      have hzero (x y : K) (hx : ((h : ℤ) : WithTop ℤ) ≤ 𝓋[K] x)
          (hy : ((h : ℤ) : WithTop ℤ) ≤ 𝓋[K] y) : ψ (c * (((u : K) - 1) * (x * y))) = 1 := by
        refine hψ.1 _ ?_
        rw [mem_primeZPow, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hcv]
        refine le_trans ?_ (add_le_add le_rfl (add_le_add hu1 (add_le_add hx hy)))
        rw [zero_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
        omega
      have hgmul (s t : Kˣ) (hs : s ∈ 𝒰[K] h) (ht : t ∈ 𝒰[K] h) : g (s * t) = g s * g t := by
        have e : (c : K) * (((u : K) - 1) * (((s * t : Kˣ) : K) - 1)) =
            c * (((u : K) - 1) * ((s : K) - 1)) + c * (((u : K) - 1) * ((t : K) - 1)) +
              c * (((u : K) - 1) * (((s : K) - 1) * ((t : K) - 1))) := by
          push_cast
          ring
        simp only [hg]
        rw [e, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hzero _ _ hs.2 ht.2, mul_one]
      have hginv : ∀ s ∈ 𝒰[K] h, ∀ t ∈ 𝒰[K] a, g (s * t) = g s := by
        intro s hs t ht
        rw [hgmul s t hs (unitFiltration_antitone _ hha ht)]
        have : g t = 1 := by
          refine hψ.1 _ ?_
          rw [mem_primeZPow, AddValuation.map_mul, AddValuation.map_mul, hcv]
          refine le_trans ?_ (add_le_add le_rfl (add_le_add hu1 ht.2))
          rw [zero_add, ← WithTop.coe_add, sub_add_cancel]
        rw [this, mul_one]
      let G : AddChar (Additive T) ℂ :=
        { toFun := fun t ↦ g ((t.toMul.out : 𝒰[K] h) : Kˣ)
          map_zero_eq_one' := by
            change g (((QuotientGroup.mk 1 : T).out : 𝒰[K] h) : Kˣ) = 1
            rw [apply_out_mk hginv]
            simp [hg]
          map_add_eq_mul' := fun x y ↦ by
            obtain ⟨x, rfl⟩ : ∃ x' : 𝒰[K] h, x = .ofMul (QuotientGroup.mk x') := by
              obtain ⟨x', hx'⟩ := QuotientGroup.mk_surjective x.toMul
              exact ⟨x', by rw [hx', ofMul_toMul]⟩
            obtain ⟨y, rfl⟩ : ∃ y' : 𝒰[K] h, y = .ofMul (QuotientGroup.mk y') := by
              obtain ⟨y', hy'⟩ := QuotientGroup.mk_surjective y.toMul
              exact ⟨y', by rw [hy', ofMul_toMul]⟩
            change g (((QuotientGroup.mk (x * y) : T).out : 𝒰[K] h) : Kˣ) =
              g (((QuotientGroup.mk x : T).out : 𝒰[K] h) : Kˣ) *
                g (((QuotientGroup.mk y : T).out : 𝒰[K] h) : Kˣ)
            rw [apply_out_mk hginv, apply_out_mk hginv, apply_out_mk hginv]
            exact hgmul _ _ x.property y.property }
      have hG : G = 0 ↔ u ∈ 𝒰[K] j := by
        rw [hmem, ← hψ.forall_apply_mul_eq_one_iff]
        constructor
        · intro H x hx
          obtain ⟨t, ht, htx⟩ : ∃ t ∈ 𝒰[K] h, (t : K) = 1 + x := by
            have h0 : 1 + x ≠ 0 := by
              intro h0
              rw [mem_primeZPow, show x = -1 by linear_combination h0, AddValuation.map_neg,
                AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe] at hx
              omega
            refine ⟨Units.mk0 _ h0, ?_, rfl⟩
            rw [mem_unitFiltration_of_pos (by omega), Units.val_mk0, add_sub_cancel_left]
            exact hx
          have := DFunLike.congr_fun H (Additive.ofMul (QuotientGroup.mk ⟨t, ht⟩ : T))
          change g (((QuotientGroup.mk ⟨t, ht⟩ : T).out : 𝒰[K] h) : Kˣ) = 1 at this
          rw [apply_out_mk hginv] at this
          simp only [hg] at this
          rwa [htx, add_sub_cancel_left, ← mul_assoc] at this
        · intro H
          refine DFunLike.ext _ _ fun t ↦ ?_
          change g ((t.toMul.out : 𝒰[K] h) : Kˣ) = 1
          simp only [hg]
          rw [← mul_assoc]
          exact H _ (t.toMul.out : 𝒰[K] h).property.2
      have := AddChar.sum_eq_ite G
      rw [← Equiv.sum_comp Additive.ofMul] at this
      change (∑ t : T, g ((t.out : 𝒰[K] h) : Kˣ)) = _ at this
      rw [this]
      simp only [hG, Fintype.card_additive]
    have hshift (t : T) : unitQuotientSum K 0 a f = ∑ x : 𝒰[K] 0 ⧸ (𝒰[K] a).subgroupOf (𝒰[K] 0),
        f (x.out : 𝒰[K] 0) * ψ (c * ((((x.out : 𝒰[K] 0) : Kˣ) - 1 : K) *
          (((t.out : 𝒰[K] h) : Kˣ) - 1 : K))) := by
      rw [← unitQuotientSum_mul_right (Nat.zero_le a) hinv
        (unitFiltration_antitone _ (Nat.zero_le h) (t.out : 𝒰[K] h).property), unitQuotientSum,
        finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun x _ ↦
        htwist _ (x.out : 𝒰[K] 0).property _ (t.out : 𝒰[K] h).property
    refine mul_left_cancel₀ hT0 ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      Finset.sum_congr rfl fun t _ ↦ hshift t, Finset.sum_comm, Finset.card_univ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, hchar _ (x.out : 𝒰[K] 0).property]
    split_ifs
    · rw [mul_comm]
    · rw [mul_zero, mul_zero]
  -- the surviving terms are the sum over `U^j / U^a`
  set s : Finset Kˣ := (Finset.univ.filter fun x : 𝒰[K] 0 ⧸ (𝒰[K] a).subgroupOf (𝒰[K] 0) ↦
    ((x.out : 𝒰[K] 0) : Kˣ) ∈ 𝒰[K] j).image fun x ↦ ((x.out : 𝒰[K] 0) : Kˣ) with hs
  have hout : Function.Injective
      fun x : 𝒰[K] 0 ⧸ (𝒰[K] a).subgroupOf (𝒰[K] 0) ↦ ((x.out : 𝒰[K] 0) : Kˣ) :=
    fun x y hxy ↦ Quotient.out_injective (Subtype.ext hxy)
  have hmk (u v : 𝒰[K] 0) :
      (QuotientGroup.mk u : 𝒰[K] 0 ⧸ (𝒰[K] a).subgroupOf (𝒰[K] 0)) = QuotientGroup.mk v ↔
        (QuotientGroup.mk (u : Kˣ) : Kˣ ⧸ 𝒰[K] a) = QuotientGroup.mk (v : Kˣ) := by
    rw [QuotientGroup.eq, QuotientGroup.eq]
    rfl
  have hbij : Set.BijOn (QuotientGroup.mk : Kˣ → Kˣ ⧸ 𝒰[K] a) s
      (QuotientGroup.mk '' (𝒰[K] j : Set Kˣ)) := by
    refine ⟨fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨_, (Finset.mem_filter.1 hx).2, rfl⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hv
      have := (hmk _ _).2 huv
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
      rw [this]
    · rintro _ ⟨w, hw, rfl⟩
      set w0 : 𝒰[K] 0 := ⟨w, unitFiltration_antitone _ (Nat.zero_le _) hw⟩ with hw0
      set x : 𝒰[K] 0 ⧸ (𝒰[K] a).subgroupOf (𝒰[K] 0) := QuotientGroup.mk w0 with hx
      have h1 : (QuotientGroup.mk ((x.out : 𝒰[K] 0) : Kˣ) : Kˣ ⧸ 𝒰[K] a) =
          QuotientGroup.mk w :=
        (hmk x.out w0).1 (by rw [QuotientGroup.out_eq'])
      refine ⟨_, Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩, h1⟩
      have h2 := unitFiltration_antitone _ (show j ≤ a by omega) (QuotientGroup.eq.1 h1.symm)
      have := mul_mem hw h2
      rwa [mul_inv_cancel_left] at this
  have hfj : ∀ u ∈ 𝒰[K] j, ∀ v ∈ 𝒰[K] h, f (u * v) = f u := by
    intro u hu v hv
    rw [htwist u (unitFiltration_antitone _ (Nat.zero_le _) hu) v hv]
    have : ψ (c * (((u : K) - 1) * ((v : K) - 1))) = 1 := by
      refine hψ.1 _ ?_
      rw [mem_primeZPow, AddValuation.map_mul, AddValuation.map_mul, hcv]
      refine le_trans ?_ (add_le_add le_rfl (add_le_add hu.2 hv.2))
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      omega
    rw [this, mul_one]
  have hfa : ∀ u ∈ 𝒰[K] j, ∀ v ∈ 𝒰[K] a, f (u * v) = f u := fun u hu v hv ↦
    hfj u hu v (unitFiltration_antitone _ hha hv)
  have hJ : unitQuotientSum K 0 a f = unitQuotientSum K j a f := by
    rw [hsum, unitQuotientSum_eq_sum (show j ≤ a by omega) hfa hbij, hs,
      Finset.sum_image hout.injOn, Finset.sum_filter]
  rw [hJ, unitQuotientSum_eq_relIndex_mul hja hha hfj,
    relIndex_unitFiltration (by omega) hha, ← mul_assoc]
  congr 1
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast Nat.card_pos (α := 𝓀[K])
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Nat.cast_pow,
    ← Real.rpow_natCast _ (a - h), ← Real.rpow_add hq0, Nat.cast_sub hha]
  congr 2
  ring

section Twist

variable {β : Kˣ →* ℂˣ}

/-- Twisting by `β` with `a(β) ≤ ⌊a(θ)/2⌋` does not change the conductor exponent. -/
theorem conductorExponent_mul_of_le_half (ha : 2 ≤ conductorExponent θ) (hβ : IsSmooth β)
    (hβ' : conductorExponent β ≤ conductorExponent θ / 2) :
    conductorExponent (θ * β) = conductorExponent θ := by
  have hθ : IsSmooth θ := isSmooth_of_conductorExponent_pos (by omega)
  rw [conductorExponent_mul_of_ne hθ hβ (by omega)]
  omega

/-- Twisting by `β` with `a(β) ≤ ⌊a(θ)/2⌋` does not change the leading elements. -/
theorem IsLeadingElement.mul_of_le_half (ha : 2 ≤ conductorExponent θ) {c : K}
    (hc : IsLeadingElement ψ θ c) (hβ : IsSmooth β)
    (hβ' : conductorExponent β ≤ conductorExponent θ / 2) : IsLeadingElement ψ (θ * β) c := by
  intro u hu
  rw [conductorExponent_mul_of_le_half ha hβ hβ'] at hu
  rw [MonoidHom.mul_apply, apply_eq_one_of_conductorExponent_le hβ (by omega) hu, mul_one]
  exact hc u hu

/-- **Deligne's twisting formula** for characters (Deligne–Henniart, Théorème 4.6, in dimension
one): if `a(θ) ≥ 2`, `c` is a leading element of `θ` and `a(β) ≤ ⌊a(θ)/2⌋`, then
`ε(θβ, 1/2, ψ) = β(c)⁻¹ ε(θ, 1/2, ψ)`. -/
theorem tateEpsilon_mul_of_le_half (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) {c : Kˣ}
    (hc : IsLeadingElement ψ θ c) (hβ : IsSmooth β)
    (hβ' : conductorExponent β ≤ conductorExponent θ / 2) :
    tateEpsilon (θ * β) ψ = ((β c)⁻¹ : ℂˣ) * tateEpsilon θ ψ := by
  have hcond := conductorExponent_mul_of_le_half ha hβ hβ'
  rw [tateEpsilon_eq_unitQuotientSum hψ (hcond.symm ▸ ha) (hc.mul_of_le_half ha hβ hβ'),
    tateEpsilon_eq_unitQuotientSum hψ ha hc, hcond, mul_left_comm (((β c)⁻¹ : ℂˣ) : ℂ)]
  congr 1
  unfold unitQuotientSum
  have := finite_unitQuotient (K := K)
    (show conductorExponent θ / 2 ≤ (conductorExponent θ + 1) / 2 by omega)
  rw [mul_finsum' _ _ (Set.toFinite _)]
  refine finsum_congr fun x ↦ ?_
  have hu : β ((x.out : 𝒰[K] (conductorExponent θ / 2)) : Kˣ) = 1 :=
    apply_eq_one_of_conductorExponent_le hβ hβ' x.out.property
  have h : (θ * β)⁻¹ (c * (x.out : 𝒰[K] (conductorExponent θ / 2))) =
      (β c)⁻¹ * θ⁻¹ (c * (x.out : 𝒰[K] (conductorExponent θ / 2))) := by
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, map_mul β, hu, mul_one,
      mul_inv, mul_comm]
  dsimp only
  rw [h, Units.val_mul, mul_assoc]

end Twist

end LocalConstants
