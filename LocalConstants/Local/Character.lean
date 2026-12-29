module

public import LocalConstants.Finite.GaussSum
public import LocalConstants.Local.LocalField

import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Characters of local fields: conductor, level, leading elements

Let `K` be a non-archimedean local field. A character of `K^×` is a homomorphism `θ : Kˣ →* ℂˣ`
satisfying `IsSmooth θ`, that is, trivial on some `U_K^m`; this is the same as being continuous
(`isSmooth_iff_continuous`). An additive character is Mathlib's `ψ : AddChar K ℂ`; the hypothesis
that `ψ` is continuous and nontrivial is expressed by `HasLevel ψ ℓ` (`exists_hasLevel_iff`).

## Main definitions

* `LocalConstants.conductorExponent θ`: the conductor exponent `a(θ)`; `LocalConstants.depth θ`:
  the depth `d(θ) = max(a(θ) - 1, 0)`.
* `LocalConstants.HasLevel ψ ℓ`, `LocalConstants.level ψ`: the level of an additive character.
* `LocalConstants.IsLeadingElement ψ θ c`: `θ(1 + x) = ψ(c x)` for `x ∈ 𝔭_K^⌈a(θ)/2⌉`.
* `LocalConstants.normPullback L θ`: the character `θ_L = θ ∘ Nm_{L/K}` of `L^×`.

The additive character `ψ_L = ψ ∘ Tr_{L/K}` is `LocalConstants.traceLift L ψ`.

## References

* C. J. Bushnell, G. Henniart, *The local Langlands conjecture for `GL(2)`*, §§1, 18, 23.
* The depth-bounded local converse paper, §2.2, §2.3 and Lemma 2.6.
-/

@[expose] public section

open ValuativeRel

namespace LocalConstants

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ### Multiplicative characters -/

/-- A character `θ` of `K^×` is smooth if it is trivial on `U_K^m` for some `m`. -/
def IsSmooth (θ : Kˣ →* ℂˣ) : Prop :=
  ∃ m : ℕ, ∀ u ∈ 𝒰[K] m, θ u = 1

/-- The conductor exponent `a(θ)`: the least `a ≥ 0` such that `θ` is trivial on `U_K^a`. It is `0`
if `θ` is unramified. (Junk value: `0` if `θ` is not smooth.) -/
noncomputable def conductorExponent (θ : Kˣ →* ℂˣ) : ℕ :=
  sInf {a | ∀ u ∈ 𝒰[K] a, θ u = 1}

/-- The depth `d(θ) = max(a(θ) - 1, 0)` of a character of `K^×`; the subtraction is that of `ℕ`. -/
noncomputable def depth (θ : Kˣ →* ℂˣ) : ℕ :=
  conductorExponent θ - 1

/-- `ℂ` has no small subgroups: if all powers of `z` are within distance `1` of `1`, and so are
those of `z⁻¹`, then `z = 1`. -/
private theorem eq_one_of_forall_norm_pow_sub_one_lt {z : ℂ} (hz : z ≠ 0)
    (h : ∀ n : ℕ, ‖z ^ n - 1‖ < 1) (h' : ∀ n : ℕ, ‖z⁻¹ ^ n - 1‖ < 1) : z = 1 := by
  have hle (w : ℂ) (hw : ∀ n : ℕ, ‖w ^ n - 1‖ < 1) : ‖w‖ ≤ 1 := by
    by_contra hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt 2 (not_le.1 hlt)
    have := norm_sub_norm_le (w ^ n) 1
    rw [norm_pow, norm_one] at this
    linarith [hw n]
  have hnorm : ‖z‖ = 1 := by
    refine le_antisymm (hle z h) ?_
    have := hle z⁻¹ h'
    rwa [norm_inv, inv_le_one₀ (norm_pos_iff.2 hz)] at this
  set t := z.arg with ht
  have hzt : z = Complex.exp (t * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hcos (n : ℕ) : 0 < Real.cos (n * |t|) := by
    have hre : 0 < (z ^ n).re := by
      have h1 := (Complex.abs_re_le_norm (z ^ n - 1)).trans_lt (h n)
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h1
      linarith [h1.1]
    have : (z ^ n).re = Real.cos (n * t) := by
      rw [hzt, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
    rwa [this, ← Real.cos_abs, abs_mul, Nat.abs_cast] at hre
  have ht0 : t = 0 := by
    by_contra h0
    have hpos : 0 < |t| := abs_pos.2 h0
    have hpi := Real.pi_pos
    have htlt : |t| < Real.pi / 2 := by
      by_contra hge
      have := hcos 1
      rw [Nat.cast_one, one_mul] at this
      exact absurd this (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hge)
        (by have := Complex.abs_arg_le_pi z; rw [← ht] at this; linarith)))
    set n := ⌈(Real.pi / 2) / |t|⌉₊ with hn
    have h1 : Real.pi / 2 ≤ n * |t| := (div_le_iff₀ hpos).1 (Nat.le_ceil _)
    have h2 : (n : ℝ) * |t| < Real.pi / 2 + |t| := by
      have := Nat.ceil_lt_add_one (show 0 ≤ (Real.pi / 2) / |t| by positivity)
      rw [← hn] at this
      have := mul_lt_mul_of_pos_right this hpos
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne'] at this
    exact absurd (hcos n) (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)))
  rw [hzt, ht0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- The fractional ideals `𝔭_K^m` form a basis of neighbourhoods of `0`: they are small. -/
private theorem exists_forall_mem_of_mem_nhds_zero {s : Set K} (hs : s ∈ nhds (0 : K)) :
    ∃ m : ℕ, ∀ x, ((m : ℤ) : WithTop ℤ) ≤ 𝓋[K] x → x ∈ s := by
  obtain ⟨γ, hγ0, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.1 hs
  obtain ⟨z, hz⟩ := ValuativeRel.valuation_surjective γ
  by_cases hz0 : z = 0
  · rw [hz0, map_zero] at hz
    exact absurd hz.symm hγ0
  obtain ⟨k, hk⟩ := exists_normalizedValuation_coe hz0
  refine ⟨k.toNat + 1, fun x hx ↦ hγ ?_⟩
  change valuation K x < γ
  rw [← hz]
  refine lt_of_not_ge fun hle ↦ ?_
  rw [← normalizedValuation_le_iff, hk] at hle
  have := hx.trans hle
  rw [WithTop.coe_le_coe] at this
  omega

/-- The fractional ideals `𝔭_K^m` are neighbourhoods of `0`. -/
private theorem primeZPow_mem_nhds_zero (m : ℤ) : (𝔭[K] m : Set K) ∈ nhds (0 : K) := by
  obtain ⟨z, hz⟩ := exists_normalizedValuation_eq K m
  have hz0 : valuation K (z : K) ≠ 0 := by simp
  refine (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.2 ⟨_, hz0, fun x hx ↦ ?_⟩
  change (m : WithTop ℤ) ≤ 𝓋[K] x
  rw [← hz, normalizedValuation_le_iff]
  exact le_of_lt hx

private theorem unitFiltration_mem_nhds_one {m : ℕ} (hm : 0 < m) :
    (𝒰[K] m : Set Kˣ) ∈ nhds (1 : Kˣ) := by
  have h : Filter.Tendsto (fun u : Kˣ ↦ (u : K) - 1) (nhds 1) (nhds 0) := by
    have h := ((Units.continuous_val (M := K)).tendsto 1).sub_const (1 : K)
    rwa [Units.val_one, sub_self] at h
  refine Filter.mem_of_superset (h (primeZPow_mem_nhds_zero (m : ℤ))) fun u hu ↦ ?_
  exact (mem_unitFiltration_of_pos hm).2 hu

private theorem exists_unitFiltration_subset {s : Set Kˣ} (hs : s ∈ nhds (1 : Kˣ)) :
    ∃ m : ℕ, ∀ u ∈ 𝒰[K] m, u ∈ s := by
  rw [(Units.isEmbedding_val₀ (G₀ := K)).nhds_eq_comap, Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  have h : Filter.Tendsto (fun x : K ↦ 1 + x) (nhds 0) (nhds ((1 : Kˣ) : K)) := by
    have h := (continuous_const_add (1 : K)).tendsto 0
    rwa [add_zero] at h
  obtain ⟨m, hm⟩ := exists_forall_mem_of_mem_nhds_zero (h ht)
  refine ⟨m, fun u hu ↦ hts ?_⟩
  have := hm _ hu.2
  rwa [Set.mem_preimage, add_sub_cancel] at this

/-- Smooth characters are the continuous ones. -/
theorem isSmooth_iff_continuous {θ : Kˣ →* ℂˣ} : IsSmooth θ ↔ Continuous θ := by
  constructor
  · rintro ⟨m, hm⟩
    refine continuous_iff_continuousAt.2 fun y ↦ tendsto_nhds_of_eventually_eq ?_
    have h : Filter.Tendsto (fun u ↦ y⁻¹ * u) (nhds y) (nhds 1) := by
      have := (continuous_const_mul y⁻¹).tendsto y
      rwa [inv_mul_cancel] at this
    filter_upwards [h (unitFiltration_mem_nhds_one (K := K) (Nat.succ_pos m))] with u hu
    conv_lhs => rw [← mul_inv_cancel_left y u, map_mul,
      hm _ (unitFiltration_antitone _ m.le_succ hu), mul_one]
  · intro hθ
    have h : Continuous fun u : Kˣ ↦ ‖(θ u : ℂ) - 1‖ :=
      ((Units.continuous_val.comp hθ).sub continuous_const).norm
    have hS : {u : Kˣ | ‖(θ u : ℂ) - 1‖ < 1} ∈ nhds (1 : Kˣ) :=
      (isOpen_lt h continuous_const).mem_nhds (by simp)
    obtain ⟨m, hm⟩ := exists_unitFiltration_subset hS
    refine ⟨m, fun u hu ↦ Units.ext ?_⟩
    refine eq_one_of_forall_norm_pow_sub_one_lt (θ u).ne_zero (fun n ↦ ?_) (fun n ↦ ?_)
    · have : ‖(θ (u ^ n) : ℂ) - 1‖ < 1 := hm _ (pow_mem hu n)
      rwa [map_pow, Units.val_pow_eq_pow_val] at this
    · have : ‖(θ (u⁻¹ ^ n) : ℂ) - 1‖ < 1 := hm _ (pow_mem (inv_mem hu) n)
      rwa [map_pow, map_inv, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at this

theorem IsSmooth.mul {θ η : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (hη : IsSmooth η) : IsSmooth (θ * η) := by
  obtain ⟨m, hm⟩ := hθ
  obtain ⟨n, hn⟩ := hη
  refine ⟨max m n, fun u hu ↦ ?_⟩
  rw [MonoidHom.mul_apply, hm u (unitFiltration_antitone _ (le_max_left m n) hu),
    hn u (unitFiltration_antitone _ (le_max_right m n) hu), one_mul]

theorem IsSmooth.inv {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) : IsSmooth θ⁻¹ := by
  obtain ⟨m, hm⟩ := hθ
  exact ⟨m, fun u hu ↦ by rw [MonoidHom.inv_apply, hm u hu, inv_one]⟩

/-- `a(θ) ≤ m` if and only if `θ` is trivial on `U_K^m`. -/
theorem conductorExponent_le_iff {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) {m : ℕ} :
    conductorExponent θ ≤ m ↔ ∀ u ∈ 𝒰[K] m, θ u = 1 := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  have h' : ∀ u ∈ 𝒰[K] (conductorExponent θ), θ u = 1 :=
    Nat.sInf_mem (s := {a | ∀ u ∈ 𝒰[K] a, θ u = 1}) hθ
  exact h' u (unitFiltration_antitone _ h hu)

theorem conductorExponent_inv (θ : Kˣ →* ℂˣ) : conductorExponent θ⁻¹ = conductorExponent θ := by
  unfold conductorExponent
  congr 1
  ext a
  exact forall₂_congr fun u _ ↦ inv_eq_one

theorem conductorExponent_mul_le {θ η : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (hη : IsSmooth η) :
    conductorExponent (θ * η) ≤ max (conductorExponent θ) (conductorExponent η) := by
  rw [conductorExponent_le_iff (hθ.mul hη)]
  intro u hu
  rw [MonoidHom.mul_apply, (conductorExponent_le_iff hθ).1 (le_max_left _ _) u hu,
    (conductorExponent_le_iff hη).1 (le_max_right _ _) u hu, one_mul]

/-- `a(θη) = max(a(θ), a(η))` if `a(θ) ≠ a(η)`. -/
theorem conductorExponent_mul_of_ne {θ η : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (hη : IsSmooth η)
    (h : conductorExponent θ ≠ conductorExponent η) :
    conductorExponent (θ * η) = max (conductorExponent θ) (conductorExponent η) := by
  have h1 := conductorExponent_mul_le (hθ.mul hη) hθ.inv
  have h2 := conductorExponent_mul_le (hθ.mul hη) hη.inv
  rw [mul_right_comm, mul_inv_cancel, one_mul, conductorExponent_inv] at h1
  rw [mul_inv_cancel_right, conductorExponent_inv] at h2
  have h3 := conductorExponent_mul_le hθ hη
  omega

/-- A character of `K^×` is determined by its value on a uniformizer and its restrictions to
`μ_{q-1}(K)` and `U_K^1`, and these can be prescribed. -/
theorem existsUnique_character_extension {ϖ : Kˣ} (hϖ : 𝓋[K] (ϖ : K) = 1) (z : ℂˣ)
    (η : rootsOfUnity (Nat.card 𝓀[K] - 1) K →* ℂˣ) (χ : 𝒰[K] 1 →* ℂˣ) :
    ∃! θ : Kˣ →* ℂˣ, θ ϖ = z ∧ (∀ ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K, θ (ζ : Kˣ) = η ζ) ∧
      ∀ u : 𝒰[K] 1, θ (u : Kˣ) = χ u := by
  let f : Multiplicative ℤ × rootsOfUnity (Nat.card 𝓀[K] - 1) K × 𝒰[K] 1 →* Kˣ :=
    (zpowersHom Kˣ ϖ).coprod
      ((rootsOfUnity (Nat.card 𝓀[K] - 1) K).subtype.coprod (𝒰[K] 1).subtype)
  have hf (y : Multiplicative ℤ × rootsOfUnity (Nat.card 𝓀[K] - 1) K × 𝒰[K] 1) :
      f y = ϖ ^ y.1.toAdd * (y.2.1 : Kˣ) * (y.2.2 : Kˣ) := by
    rw [mul_assoc]
    rfl
  have hbij : Function.Bijective f := by
    refine Function.bijective_iff_existsUnique f |>.2 fun x ↦ ?_
    obtain ⟨y, hy, huniq⟩ := existsUnique_eq_zpow_mul_rootsOfUnity_mul hϖ x
    refine ⟨(.ofAdd y.1, y.2), ((hf _).trans hy.symm), fun w hw ↦ ?_⟩
    have := huniq (w.1.toAdd, w.2) (hw.symm.trans (hf w))
    rw [← this]
    rfl
  let E := MulEquiv.ofBijective f hbij
  let g : Multiplicative ℤ × rootsOfUnity (Nat.card 𝓀[K] - 1) K × 𝒰[K] 1 →* ℂˣ :=
    (zpowersHom ℂˣ z).coprod (η.coprod χ)
  have hE (y) : E.symm (f y) = y := E.symm_apply_apply y
  have h1 : f (.ofAdd 1, 1, 1) = ϖ := by simp [hf]
  have h2 (ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K) : f (1, ζ, 1) = (ζ : Kˣ) := by simp [hf]
  have h3 (u : 𝒰[K] 1) : f (1, 1, u) = (u : Kˣ) := by simp [hf]
  refine ⟨g.comp E.symm.toMonoidHom, ⟨?_, fun ζ ↦ ?_, fun u ↦ ?_⟩, fun θ ⟨hθ1, hθ2, hθ3⟩ ↦ ?_⟩
  · change g (E.symm ϖ) = z
    conv_lhs => rw [← h1, hE]
    simp [g]
  · change g (E.symm ζ) = η ζ
    rw [← h2, hE]
    simp [g]
  · change g (E.symm u) = χ u
    rw [← h3, hE]
    simp [g]
  · refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := hbij.2 x
    change θ (f y) = g (E.symm (f y))
    rw [hE, hf, map_mul, map_mul, map_zpow, hθ1, hθ2, hθ3, mul_assoc]
    rfl

/-! ### Additive characters -/

/-- The additive character `ψ` of `K` has level `ℓ`: it is trivial on `𝔭_K^ℓ` and not on
`𝔭_K^(ℓ-1)`. -/
def HasLevel (ψ : AddChar K ℂ) (l : ℤ) : Prop :=
  (∀ x ∈ 𝔭[K] l, ψ x = 1) ∧ ∃ x ∈ 𝔭[K] (l - 1), ψ x ≠ 1

/-- The level of an additive character `ψ`: the least `ℓ ∈ ℤ` such that `ψ` is trivial on `𝔭_K^ℓ`.
It is the `ℓ` with `HasLevel ψ ℓ` (`HasLevel.level_eq`). (Junk value: `0` if there is none, that is,
if `ψ` is trivial or not continuous.) -/
noncomputable def level (ψ : AddChar K ℂ) : ℤ :=
  sInf {l | ∀ x ∈ 𝔭[K] l, ψ x = 1}

theorem primeZPow_antitone {m n : ℤ} (h : m ≤ n) : 𝔭[K] n ≤ 𝔭[K] m :=
  fun _ hx ↦ le_trans (WithTop.coe_le_coe.2 h) hx

theorem HasLevel.level_eq {ψ : AddChar K ℂ} {l : ℤ} (h : HasLevel ψ l) : level ψ = l := by
  refine IsLeast.csInf_eq ⟨h.1, fun l' hl' ↦ ?_⟩
  by_contra hlt
  obtain ⟨x, hx, hx1⟩ := h.2
  exact hx1 (hl' x (primeZPow_antitone (by omega) hx))

/-- The additive characters that have a level are the continuous nontrivial ones. -/
theorem exists_hasLevel_iff {ψ : AddChar K ℂ} : (∃ l, HasLevel ψ l) ↔ Continuous ψ ∧ ψ ≠ 1 := by
  constructor
  · rintro ⟨l, h, x, -, hx⟩
    refine ⟨?_, fun h1 ↦ hx (by rw [h1, AddChar.one_apply])⟩
    refine continuous_iff_continuousAt.2 fun y ↦ tendsto_nhds_of_eventually_eq ?_
    have h0 : Filter.Tendsto (fun z : K ↦ z - y) (nhds y) (nhds 0) := by
      have := (Filter.tendsto_id (x := nhds y)).sub_const y
      rwa [sub_self] at this
    filter_upwards [h0 (primeZPow_mem_nhds_zero l)] with z hz
    conv_lhs => rw [← add_sub_cancel y z, AddChar.map_add_eq_mul, h _ hz, mul_one]
  · rintro ⟨hc, h1⟩
    have hS : {x : K | ‖ψ x - 1‖ < 1} ∈ nhds (0 : K) :=
      (isOpen_lt (hc.sub continuous_const).norm continuous_const).mem_nhds (by simp)
    obtain ⟨m, hm⟩ := exists_forall_mem_of_mem_nhds_zero hS
    have hm' : ∀ x ∈ 𝔭[K] m, ψ x = 1 := by
      intro x hx
      have h0 : ψ x ≠ 0 := by
        intro h0
        have : ψ x * ψ (-x) = 1 := by
          rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
        rw [h0, zero_mul] at this
        exact zero_ne_one this
      have hinv : (ψ x)⁻¹ = ψ (-x) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      refine eq_one_of_forall_norm_pow_sub_one_lt h0 (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [← AddChar.map_nsmul_eq_pow]
        exact hm _ (nsmul_mem hx n)
      · rw [hinv, ← AddChar.map_nsmul_eq_pow]
        exact hm _ (nsmul_mem (neg_mem hx) n)
    obtain ⟨x0, hx0⟩ := AddChar.ne_one_iff.1 h1
    have hx00 : x0 ≠ 0 := by
      rintro rfl
      exact hx0 (AddChar.map_zero_eq_one ψ)
    obtain ⟨k, hk⟩ := exists_normalizedValuation_coe hx00
    obtain ⟨l, hl, hmin⟩ := Int.exists_least_of_bdd (P := fun l ↦ ∀ x ∈ 𝔭[K] l, ψ x = 1)
      ⟨k + 1, fun l hl ↦ by
        by_contra hlt
        refine hx0 (hl x0 ?_)
        rw [mem_primeZPow, hk, WithTop.coe_le_coe]
        omega⟩ ⟨m, hm'⟩
    refine ⟨l, hl, ?_⟩
    by_contra! h
    have := hmin (l - 1) h
    omega

variable (K) in
/-- Every local field has an additive character of level one. -/
theorem exists_hasLevel_one : ∃ ψ : AddChar K ℂ, HasLevel ψ 1 := by
  have h1 : (QuotientAddGroup.mk (1 : K) : K ⧸ 𝔭[K] 1) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff, mem_primeZPow, AddValuation.map_one]
    decide
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h1
  -- `ℚ/ℤ` embeds into the circle
  let f : ℚ →+ Additive Circle :=
    { toFun := fun r ↦ .ofMul (Circle.exp (2 * Real.pi * r))
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [← ofMul_mul, ← Circle.exp_add, Rat.cast_add, mul_add] }
  have hf (r : ℚ) : f r = 0 ↔ r ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    change Circle.exp (2 * Real.pi * r) = 1 ↔ _
    rw [Circle.exp_eq_one, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun n ↦ ?_
    rw [zsmul_one, mul_comm (n : ℝ), mul_right_inj' Real.two_pi_pos.ne']
    exact ⟨fun h ↦ by exact_mod_cast h.symm, fun h ↦ by exact_mod_cast h.symm⟩
  let g : AddCircle (1 : ℚ) →+ Additive Circle :=
    QuotientAddGroup.lift _ f fun r hr ↦ (hf r).2 hr
  have hg (y : AddCircle (1 : ℚ)) (hy : g y = 0) : y = 0 := by
    induction y using QuotientAddGroup.induction_on with
    | H r => exact (QuotientAddGroup.eq_zero_iff r).2 ((hf r).1 hy)
  let φ : K →+ Additive Circle := g.comp (c.comp (QuotientAddGroup.mk' (𝔭[K] 1)))
  let ψ : AddChar K ℂ := Circle.coeHom.compAddChar (AddChar.toMonoidHomEquiv.symm
    (AddMonoidHom.toMultiplicativeLeft φ))
  have hψ (x : K) : ψ x = ((φ x).toMul : ℂ) := rfl
  refine ⟨ψ, fun x hx ↦ ?_, 1, ?_, fun h ↦ ?_⟩
  · have : φ x = 0 := by
      change g (c (QuotientAddGroup.mk x)) = 0
      rw [(QuotientAddGroup.eq_zero_iff x).2 hx, map_zero, map_zero]
    rw [hψ, this]
    rfl
  · rw [mem_primeZPow, AddValuation.map_one]
    decide
  · rw [hψ, Circle.coe_eq_one] at h
    exact hc (hg _ h)

/-- If `ψ` has level `ℓ`, then `ψ(β ·)` has level `ℓ - v_K(β)`. -/
theorem HasLevel.mulShift {ψ : AddChar K ℂ} {l : ℤ} (h : HasLevel ψ l) {β : K} {m : ℤ}
    (hβ : 𝓋[K] β = m) : HasLevel (ψ.mulShift β) (l - m) := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hβ
    exact WithTop.top_ne_coe hβ
  refine ⟨fun x hx ↦ h.1 _ ?_, ?_⟩
  · change (l : WithTop ℤ) ≤ 𝓋[K] (β * x)
    rw [AddValuation.map_mul, hβ]
    refine le_trans ?_ (add_le_add le_rfl hx)
    rw [← WithTop.coe_add, add_sub_cancel]
  · obtain ⟨y, hy, hy1⟩ := h.2
    refine ⟨y / β, ?_, by rwa [AddChar.mulShift_apply, mul_div_cancel₀ _ hβ0]⟩
    rw [mem_primeZPow] at hy ⊢
    have : y = β * (y / β) := by field_simp
    rw [this, AddValuation.map_mul, hβ] at hy
    refine (WithTop.add_le_add_iff_left (x := (m : WithTop ℤ)) WithTop.coe_ne_top).1 ?_
    rw [← WithTop.coe_add]
    refine le_trans (le_of_eq ?_) hy
    congr 1
    ring

/-- `ψ(c ·)` is trivial on `𝔭_K^n` if and only if `c ∈ 𝔭_K^(ℓ - n)`. -/
theorem HasLevel.forall_apply_mul_eq_one_iff {ψ : AddChar K ℂ} {l : ℤ} (h : HasLevel ψ l)
    (c : K) (n : ℤ) : (∀ x ∈ 𝔭[K] n, ψ (c * x) = 1) ↔ c ∈ 𝔭[K] (l - n) := by
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨k, hk⟩ := exists_normalizedValuation_coe hc
  have h' := h.mulShift hk
  rw [mem_primeZPow, hk, WithTop.coe_le_coe]
  constructor
  · intro H
    by_contra hlt
    obtain ⟨x, hx, hx1⟩ := h'.2
    exact hx1 (H x (primeZPow_antitone (by omega) hx))
  · intro hle x hx
    exact h'.1 x (primeZPow_antitone (by omega) hx)

/-- `[𝔭_K^m : 𝔭_K^n] = q_K^(n - m)` for `m ≤ n`. -/
private theorem relIndex_primeZPow {m n : ℤ} (hmn : m ≤ n) :
    (𝔭[K] n).relIndex (𝔭[K] m) = Nat.card 𝓀[K] ^ (n - m).toNat := by
  have hstep (m : ℤ) : (𝔭[K] (m + 1)).relIndex (𝔭[K] m) = Nat.card 𝓀[K] := by
    obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq K m
    have hdiv (x : K) (k : ℤ) : (k : WithTop ℤ) ≤ 𝓋[K] (x / ϖ) ↔
        ((m + k : ℤ) : WithTop ℤ) ≤ 𝓋[K] x := by
      conv_rhs => rw [← div_mul_cancel₀ x ϖ.ne_zero, AddValuation.map_mul, hϖ, add_comm m,
        WithTop.coe_add]
      rw [WithTop.add_le_add_iff_right WithTop.coe_ne_top]
    have hint (x : 𝔭[K] m) : (x : K) / ϖ ∈ 𝒪[K] := by
      rw [← zero_le_normalizedValuation_iff, ← WithTop.coe_zero, hdiv, add_zero]
      exact x.2
    let f : 𝔭[K] m →+ 𝓀[K] := AddMonoidHom.mk' (fun x ↦ IsLocalRing.residue 𝒪[K] ⟨_, hint x⟩)
      fun a b ↦ by
        rw [← map_add]
        congr 1
        exact Subtype.ext (add_div _ _ _)
    have hker : f.ker = (𝔭[K] (m + 1)).addSubgroupOf (𝔭[K] m) := by
      ext x
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
      change IsLocalRing.residue 𝒪[K] ⟨_, hint x⟩ = 0 ↔ _
      rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation,
        ← WithTop.coe_one]
      exact hdiv _ 1
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
      have hmem : (ϖ : K) * z ∈ 𝔭[K] m := by
        rw [mem_primeZPow, AddValuation.map_mul, hϖ]
        exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe z)
      refine ⟨⟨_, hmem⟩, ?_⟩
      change IsLocalRing.residue 𝒪[K] ⟨_, hint _⟩ = _
      congr 1
      exact Subtype.ext (mul_div_cancel_left₀ _ ϖ.ne_zero)
    rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
  rw [show (m + k - m).toNat = k by omega]
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      ← AddSubgroup.relIndex_mul_relIndex _ _ _
        (primeZPow_antitone (by omega : m + (k : ℤ) ≤ m + k + 1))
        (primeZPow_antitone (by omega : m ≤ m + (k : ℤ))), ih, hstep, pow_succ']

/-! ### Leading elements -/

/-- `c` is a leading element of the character `θ` of `K^×` with respect to `ψ`:
`θ(1 + x) = ψ(c x)` for all `x ∈ 𝔭_K^⌈a/2⌉`, where `a = a(θ)`. The variable `u` is `1 + x`, and
`⌈a/2⌉` is `(a + 1) / 2` in `ℕ`. The notion is used for `a(θ) ≥ 2`, which the theorems assume. -/
def IsLeadingElement (ψ : AddChar K ℂ) (θ : Kˣ →* ℂˣ) (c : K) : Prop :=
  ∀ u ∈ 𝒰[K] ((conductorExponent θ + 1) / 2), (θ u : ℂ) = ψ (c * ((u : K) - 1))

section LeadingElement

variable {ψ : AddChar K ℂ} {l : ℤ} {θ : Kˣ →* ℂˣ}

/-- `1 + x` as an element of `U_K^h`, for `x ∈ 𝔭_K^h`, `h ≥ 1`. -/
private theorem exists_unit_eq_one_add {h : ℕ} (hh : 0 < h) {x : K} (hx : x ∈ 𝔭[K] h) :
    ∃ u ∈ 𝒰[K] h, (u : K) = 1 + x := by
  have h0 : 1 + x ≠ 0 := by
    intro h0
    rw [mem_primeZPow, show x = -1 by linear_combination h0, AddValuation.map_neg,
      AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe] at hx
    omega
  refine ⟨Units.mk0 _ h0, ?_, rfl⟩
  rw [mem_unitFiltration_of_pos hh, Units.val_mk0, add_sub_cancel_left]
  exact hx

/-- Leading elements exist if `a(θ) ≥ 2`. -/
theorem exists_isLeadingElement (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) :
    ∃ c : Kˣ, IsLeadingElement ψ θ c := by
  set a := conductorExponent θ with haa
  set h := (a + 1) / 2 with hh
  have hh0 : 0 < h := by omega
  have hha : h < a := by omega
  have hsm : IsSmooth θ := by
    by_contra hns
    have : {m | ∀ u ∈ 𝒰[K] m, θ u = 1} = ∅ := Set.eq_empty_of_forall_notMem fun m hm ↦ hns ⟨m, hm⟩
    have h0 : a = 0 := by rw [haa, conductorExponent, this, Nat.sInf_empty]
    omega
  have htriv := (conductorExponent_le_iff hsm (m := a)).1 haa.ge
  have hle : 𝔭[K] (a : ℤ) ≤ 𝔭[K] (h : ℤ) := primeZPow_antitone (by omega)
  have hrel : (𝔭[K] (a : ℤ)).relIndex (𝔭[K] h) = Nat.card 𝓀[K] ^ (a - h) := by
    rw [relIndex_primeZPow (by omega)]
    congr 1
    omega
  set N := (𝔭[K] (a : ℤ)).addSubgroupOf (𝔭[K] h) with hN
  have hcardG : Nat.card (𝔭[K] (h : ℤ) ⧸ N) = Nat.card 𝓀[K] ^ (a - h) := hrel
  have : Finite (𝔭[K] (h : ℤ) ⧸ N) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcardG]
    exact pow_ne_zero _ (Nat.card_pos (α := 𝓀[K])).ne'
  -- the character `x ↦ θ (1 + x)` of `𝔭^h / 𝔭^a`
  choose u hu hux using fun x : 𝔭[K] (h : ℤ) ↦ exists_unit_eq_one_add hh0 x.2
  have hθadd (x y : 𝔭[K] (h : ℤ)) : θ (u (x + y)) = θ (u x) * θ (u y) := by
    set w : Kˣ := u x * u y * (u (x + y))⁻¹ with hw
    have hwa : w ∈ 𝒰[K] a := by
      rw [mem_unitFiltration_of_pos (by omega)]
      have h1 : (w : K) - 1 = x * y * ((u (x + y))⁻¹ : Kˣ) := by
        have e : (u x : K) * u y = u (x + y) + x * y := by
          rw [hux, hux, hux, AddSubgroup.coe_add]
          ring
        rw [hw, Units.val_mul, Units.val_mul, e, add_mul, Units.mul_inv, add_sub_cancel_left]
      have h2 : 𝓋[K] (((u (x + y))⁻¹ : Kˣ) : K) = 0 := (inv_mem (hu (x + y))).1
      rw [h1, AddValuation.map_mul, AddValuation.map_mul, h2, add_zero]
      refine le_trans ?_ (add_le_add x.2 y.2)
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      omega
    have := htriv w hwa
    rw [hw, map_mul, map_mul, map_inv, mul_inv_eq_one] at this
    exact this.symm
  let χ0 : AddChar (𝔭[K] (h : ℤ)) ℂ :=
    { toFun := fun x ↦ (θ (u x) : ℂ)
      map_zero_eq_one' := by
        have : u 0 = 1 := Units.ext (by simp [hux])
        rw [this, map_one, Units.val_one]
      map_add_eq_mul' := fun x y ↦ by rw [hθadd, Units.val_mul] }
  -- the characters `x ↦ ψ (c x)`
  set C := (𝔭[K] (l - h)).addSubgroupOf (𝔭[K] (l - a)) with hC
  have hcardC : Nat.card (𝔭[K] (l - a) ⧸ C) = Nat.card 𝓀[K] ^ (a - h) := by
    change (𝔭[K] (l - h)).relIndex (𝔭[K] (l - a)) = _
    rw [relIndex_primeZPow (by omega)]
    congr 1
    omega
  have htrivc (c : 𝔭[K] (l - a)) (x : K) (hx : x ∈ 𝔭[K] (a : ℤ)) : ψ (c * x) = 1 :=
    (hψ.forall_apply_mul_eq_one_iff (c : K) a).2 c.2 x hx
  let ψc (c : 𝔭[K] (l - a)) : AddChar (𝔭[K] (h : ℤ) ⧸ N) ℂ :=
    AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift N
      (AddChar.toAddMonoidHomEquiv
        ((ψ.mulShift c).compAddMonoidHom (𝔭[K] (h : ℤ)).subtype))
      fun x hx ↦ by
        change Additive.ofMul (ψ (c * x)) = 0
        rw [htrivc c x hx, ofMul_one])
  have hψc (c : 𝔭[K] (l - a)) (x : 𝔭[K] (h : ℤ)) : ψc c x = ψ (c * x) := rfl
  have hker (c c' : 𝔭[K] (l - a)) : ψc c = ψc c' ↔ -c + c' ∈ C := by
    rw [hC, AddSubgroup.mem_addSubgroupOf, ← hψ.forall_apply_mul_eq_one_iff]
    have key (x : K) : ψ (c' * x) = ψ (c * x) * ψ (((-c + c' : 𝔭[K] (l - a)) : K) * x) := by
      rw [← AddChar.map_add_eq_mul, AddSubgroup.coe_add, AddSubgroup.coe_neg]
      congr 1
      ring
    have hne (x : K) : ψ (c * x) ≠ 0 := (ψ.val_isUnit _).ne_zero
    constructor
    · intro H x hx
      have := DFunLike.congr_fun H (QuotientAddGroup.mk ⟨x, hx⟩)
      change ψ (c * x) = ψ (c' * x) at this
      rw [key] at this
      exact (mul_eq_left₀ (hne x)).1 this.symm
    · intro H
      refine DFunLike.ext _ _ fun y ↦ ?_
      induction y using QuotientAddGroup.induction_on with
      | H x =>
        change ψ (c * x) = ψ (c' * x)
        rw [key, H x x.2, mul_one]
  let Φ : 𝔭[K] (l - a) ⧸ C → AddChar (𝔭[K] (h : ℤ) ⧸ N) ℂ :=
    Quotient.lift ψc fun c c' hcc ↦ (hker c c').2 (QuotientAddGroup.leftRel_apply.1 hcc)
  have hΦ : Function.Injective Φ := by
    rintro ⟨c⟩ ⟨c'⟩ H
    exact QuotientAddGroup.eq.2 ((hker c c').1 H)
  have : Finite (𝔭[K] (l - a) ⧸ C) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcardC]
    exact pow_ne_zero _ (Nat.card_pos (α := 𝓀[K])).ne'
  have : Fintype (𝔭[K] (h : ℤ) ⧸ N) := Fintype.ofFinite _
  have : Fintype (𝔭[K] (l - a) ⧸ C) := Fintype.ofFinite _
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hΦ, ?_⟩
    rw [AddChar.card_eq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardC, hcardG]
  have hχ0 : ∀ x ∈ N, AddChar.toAddMonoidHomEquiv χ0 x = 0 := fun x hx ↦ by
    have : u x ∈ 𝒰[K] a := by
      rw [mem_unitFiltration_of_pos (by omega), hux, add_sub_cancel_left]
      exact hx
    change Additive.ofMul (θ (u x) : ℂ) = 0
    rw [htriv _ this, Units.val_one, ofMul_one]
  obtain ⟨y, hy⟩ := hbij.2 (AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift N _ hχ0))
  obtain ⟨c, rfl⟩ := Quotient.exists_rep y
  have hlead : IsLeadingElement ψ θ (c : K) := by
    intro v hv
    rw [← haa, ← hh] at hv
    have hx : (v : K) - 1 ∈ 𝔭[K] (h : ℤ) := hv.2
    have huv : u ⟨_, hx⟩ = v := Units.ext (by rw [hux]; exact add_sub_cancel _ _)
    have := DFunLike.congr_fun hy (QuotientAddGroup.mk ⟨_, hx⟩)
    change ψ (c * ((v : K) - 1)) = (θ (u ⟨_, hx⟩) : ℂ) at this
    rw [this, huv]
  have hc0 : (c : K) ≠ 0 := by
    intro h0
    have h1 : a ≤ h := by
      refine (conductorExponent_le_iff hsm).2 fun v hv ↦ Units.ext ?_
      rw [hlead v hv, h0, zero_mul, AddChar.map_zero_eq_one, Units.val_one]
    omega
  exact ⟨Units.mk0 _ hc0, hlead⟩

theorem isSmooth_of_conductorExponent_pos (h : 0 < conductorExponent θ) : IsSmooth θ := by
  by_contra hns
  have : {m | ∀ u ∈ 𝒰[K] m, θ u = 1} = ∅ := Set.eq_empty_of_forall_notMem fun m hm ↦ hns ⟨m, hm⟩
  rw [conductorExponent, this, Nat.sInf_empty] at h
  exact lt_irrefl _ h

/-- A leading element has valuation `ℓ - a(θ)`. -/
theorem IsLeadingElement.normalizedValuation_eq (hψ : HasLevel ψ l)
    (ha : 2 ≤ conductorExponent θ) {c : K} (hc : IsLeadingElement ψ θ c) :
    𝓋[K] c = (l - conductorExponent θ : ℤ) := by
  have hsm : IsSmooth θ := isSmooth_of_conductorExponent_pos (by omega)
  set a := conductorExponent θ with haa
  have h1 : c ∈ 𝔭[K] (l - a) := by
    refine (hψ.forall_apply_mul_eq_one_iff c a).1 fun x hx ↦ ?_
    obtain ⟨u, hu, hux⟩ := exists_unit_eq_one_add (h := a) (by omega) hx
    have := hc u (unitFiltration_antitone _ (by omega) hu)
    rw [(conductorExponent_le_iff hsm).1 haa.ge u hu, Units.val_one, hux,
      add_sub_cancel_left] at this
    exact this.symm
  have h2 : c ∉ 𝔭[K] (l - a + 1) := by
    intro h2
    have : a ≤ a - 1 := by
      refine (conductorExponent_le_iff hsm).2 fun u hu ↦ Units.ext ?_
      rw [hc u (unitFiltration_antitone _ (by omega) hu), Units.val_one]
      refine (hψ.forall_apply_mul_eq_one_iff c (a - 1 : ℕ)).2 ?_ _ hu.2
      rwa [show l - ((a - 1 : ℕ) : ℤ) = l - a + 1 by omega]
    omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h2 (zero_mem _)
  obtain ⟨k, hk⟩ := exists_normalizedValuation_coe hc0
  rw [mem_primeZPow, hk, WithTop.coe_le_coe] at h1 h2
  rw [hk, WithTop.coe_inj]
  omega

/-- The leading elements of `θ` form one coset `c U_K^⌊a/2⌋`. -/
theorem IsLeadingElement.isLeadingElement_iff (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ)
    {c : Kˣ} (hc : IsLeadingElement ψ θ c) (c' : Kˣ) :
    IsLeadingElement ψ θ c' ↔ c⁻¹ * c' ∈ 𝒰[K] (conductorExponent θ / 2) := by
  have hv := hc.normalizedValuation_eq hψ ha
  set a := conductorExponent θ with haa
  set h := (a + 1) / 2 with hh
  have h1 : IsLeadingElement ψ θ c' ↔ (c' : K) - c ∈ 𝔭[K] (l - h) := by
    have key (x : K) : ψ (c' * x) = ψ (c * x) * ψ (((c' : K) - c) * x) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [← hψ.forall_apply_mul_eq_one_iff]
    constructor
    · intro H x hx
      obtain ⟨u, hu, hux⟩ := exists_unit_eq_one_add (h := h) (by omega) hx
      have e1 := hc u hu
      have e2 := H u hu
      rw [hux, add_sub_cancel_left] at e1 e2
      rw [e1, key] at e2
      exact (mul_eq_left₀ (ψ.val_isUnit _).ne_zero).1 e2.symm
    · intro H u hu
      rw [← haa, ← hh] at hu
      rw [hc u (by rwa [← haa, ← hh]), key, H _ hu.2, mul_one]
  have h2 : (((c⁻¹ * c' : Kˣ)) : K) - 1 = ((c' : K) - c) / c := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  rw [h1, mem_unitFiltration_of_pos (by omega), h2, mem_primeZPow]
  have h3 : (c' : K) - c = ((c' : K) - c) / c * c := by field_simp
  conv_lhs => rw [h3, AddValuation.map_mul, hv,
    show (l - (h : ℤ)) = ((a / 2 : ℕ) : ℤ) + (l - a) by omega, WithTop.coe_add]
  exact WithTop.add_le_add_iff_right WithTop.coe_ne_top

/-- For `a ≥ 2`, every `c` with `v_K(c) = ℓ - a` is a leading element of a character `θ` of
conductor exponent `a`, whose value at a uniformizer and restriction to `μ_{q-1}(K)` can be
prescribed. -/
theorem exists_character_of_isLeadingElement (hψ : HasLevel ψ l) {a : ℕ} (ha : 2 ≤ a) {c : K}
    (hc : 𝓋[K] c = (l - a : ℤ)) {ϖ : Kˣ} (hϖ : 𝓋[K] (ϖ : K) = 1) (z : ℂˣ)
    (η : rootsOfUnity (Nat.card 𝓀[K] - 1) K →* ℂˣ) :
    ∃ θ : Kˣ →* ℂˣ, conductorExponent θ = a ∧ IsLeadingElement ψ θ c ∧ θ ϖ = z ∧
      ∀ ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K, θ (ζ : Kˣ) = η ζ := by
  set h := (a + 1) / 2 with hh
  have hh0 : 0 < h := by omega
  have hle : 𝒰[K] h ≤ 𝒰[K] 1 := unitFiltration_antitone _ hh0
  have hψc (x : K) (hx : x ∈ 𝔭[K] (a : ℤ)) : ψ (c * x) = 1 :=
    (hψ.forall_apply_mul_eq_one_iff c a).2 (mem_primeZPow.2 hc.ge) x hx
  -- the character `u ↦ ψ (c (u - 1))` of `U^h`
  let χ0 : 𝒰[K] h →* ℂˣ := MonoidHom.mk'
    (fun u ↦ ((ψ.val_isUnit (c * (((u : Kˣ) : K) - 1))).unit : ℂˣ)) fun u v ↦ by
      refine Units.ext ?_
      simp only [IsUnit.unit_spec, Units.val_mul, Subgroup.coe_mul]
      have e : c * (((u : Kˣ) : K) * ((v : Kˣ) : K) - 1) =
          c * (((u : Kˣ) : K) - 1) + c * (((v : Kˣ) : K) - 1) +
            c * ((((u : Kˣ) : K) - 1) * (((v : Kˣ) : K) - 1)) := by ring
      have h1 : ψ (c * ((((u : Kˣ) : K) - 1) * (((v : Kˣ) : K) - 1))) = 1 := by
        refine hψc _ ?_
        rw [mem_primeZPow, AddValuation.map_mul]
        refine le_trans ?_ (add_le_add u.2.2 v.2.2)
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        omega
      rw [e, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h1, mul_one]
  have hχ0 (u : 𝒰[K] h) : (χ0 u : ℂ) = ψ (c * (((u : Kˣ) : K) - 1)) := IsUnit.unit_spec _
  -- extend it to `U^1 / U^a`
  set N := (𝒰[K] a).subgroupOf (𝒰[K] 1) with hN
  have : Finite (𝒰[K] 1 ⧸ N) := by
    refine Nat.finite_of_card_ne_zero ?_
    change (𝒰[K] a).relIndex (𝒰[K] 1) ≠ 0
    rw [relIndex_unitFiltration le_rfl (by omega)]
    exact pow_ne_zero _ (Nat.card_pos (α := 𝓀[K])).ne'
  let ι : 𝒰[K] h →* 𝒰[K] 1 ⧸ N := (QuotientGroup.mk' N).comp (Subgroup.inclusion hle)
  have hker : ι.ker ≤ χ0.ker := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have hu' : (u : Kˣ) ∈ 𝒰[K] a :=
      (QuotientGroup.eq_one_iff (N := N) (Subgroup.inclusion hle u)).1 hu
    refine Units.ext ?_
    rw [hχ0, Units.val_one]
    exact hψc _ (((mem_unitFiltration_of_pos (by omega)).1 hu'))
  let χ1 : ι.range →* ℂˣ :=
    (QuotientGroup.lift ι.ker χ0 hker).comp
      (QuotientGroup.quotientKerEquivRange ι).symm.toMonoidHom
  have hχ1 (u : 𝒰[K] h) : χ1 ⟨ι u, u, rfl⟩ = χ0 u := by
    have : (QuotientGroup.quotientKerEquivRange ι).symm ⟨ι u, u, rfl⟩ = QuotientGroup.mk u := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    change QuotientGroup.lift ι.ker χ0 hker
      ((QuotientGroup.quotientKerEquivRange ι).symm ⟨ι u, u, rfl⟩) = _
    rw [this]
    rfl
  have : NeZero (Monoid.exponent (𝒰[K] 1 ⧸ N)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ2, hχ2⟩ := MonoidHom.restrict_surjective ℂ ι.range χ1
  obtain ⟨θ, ⟨hθ1, hθ2, hθ3⟩, -⟩ :=
    existsUnique_character_extension hϖ z η (χ2.comp (QuotientGroup.mk' N))
  have hlead (u : Kˣ) (hu : u ∈ 𝒰[K] h) : (θ u : ℂ) = ψ (c * ((u : K) - 1)) := by
    have e := hθ3 ⟨u, hle hu⟩
    have e2 := DFunLike.congr_fun hχ2 ⟨ι ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩
    rw [hχ1] at e2
    change χ2 (ι ⟨u, hu⟩) = χ0 ⟨u, hu⟩ at e2
    change θ u = χ2 (ι ⟨u, hu⟩) at e
    rw [e, e2, hχ0]
  have htriv : ∀ u ∈ 𝒰[K] a, θ u = 1 := by
    intro u hu
    refine Units.ext ?_
    rw [hlead u (unitFiltration_antitone _ (by omega) hu), Units.val_one]
    exact hψc _ hu.2
  have hsm : IsSmooth θ := ⟨a, htriv⟩
  have hcond : conductorExponent θ = a := by
    refine le_antisymm ((conductorExponent_le_iff hsm).2 htriv) ?_
    by_contra hlt
    have h1 := (conductorExponent_le_iff hsm (m := a - 1)).1 (by omega)
    have h2 : c ∈ 𝔭[K] (l - (a - 1 : ℕ)) := by
      refine (hψ.forall_apply_mul_eq_one_iff c _).1 fun x hx ↦ ?_
      obtain ⟨u, hu, hux⟩ := exists_unit_eq_one_add (h := a - 1) (by omega) hx
      have := hlead u (unitFiltration_antitone _ (by omega) hu)
      rw [h1 u hu, Units.val_one, hux, add_sub_cancel_left] at this
      exact this.symm
    rw [mem_primeZPow, hc, WithTop.coe_le_coe] at h2
    omega
  refine ⟨θ, hcond, ?_, hθ1, hθ2⟩
  intro u hu
  rw [hcond, ← hh] at hu
  exact hlead u hu

end LeadingElement

/-! ### Pullback along the norm -/

section Pullback

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L]

/-- The character `θ_L = θ ∘ Nm_{L/K}` of `L^×`. -/
noncomputable def normPullback (θ : Kˣ →* ℂˣ) : Lˣ →* ℂˣ :=
  θ.comp (Units.map (Algebra.norm K))

variable [ValuativeExtension K L] [FiniteDimensional K L]

variable {L} in
/-- If `L/K` is tame and `ψ` has level `ℓ`, then `ψ_L = ψ ∘ Tr_{L/K}` has level `e (ℓ - 1) + 1`. In
particular, `ψ_L` has level one if `ψ` has level one. -/
theorem IsTame.hasLevel_traceLift (h : IsTame K L) {ψ : AddChar K ℂ} {l : ℤ} (hψ : HasLevel ψ l) :
    HasLevel (traceLift L ψ) (ramificationIdx K L * (l - 1) + 1) := by
  have he : (0 : ℚ) < ramificationIdx K L := by exact_mod_cast ramificationIdx_pos K L
  have he1 : (1 : ℚ) ≤ ramificationIdx K L := by exact_mod_cast ramificationIdx_pos K L
  have h1 : ⌈((ramificationIdx K L * (l - 1) + 1 : ℤ) : ℚ) / ramificationIdx K L⌉ = l := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ he, div_le_iff₀ he]
    push_cast
    constructor <;> nlinarith
  have h2 : ⌈((ramificationIdx K L * (l - 1) : ℤ) : ℚ) / ramificationIdx K L⌉ = l - 1 := by
    rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ he.ne', Int.ceil_intCast]
  refine ⟨fun x hx ↦ hψ.1 _ ?_, ?_⟩
  · have := AddSubgroup.mem_map_of_mem (Algebra.trace K L).toAddMonoidHom hx
    rwa [h.map_trace_primeZPow, h1] at this
  · obtain ⟨y, hy, hy1⟩ := hψ.2
    rw [← h2, ← h.map_trace_primeZPow] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, by rwa [add_sub_cancel_right], hy1⟩

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L] in
private theorem normPullback_apply (θ : Kˣ →* ℂˣ) (u : Lˣ) :
    normPullback L θ u = θ (Units.map (Algebra.norm K) u) :=
  rfl

/-- `θ_L` is trivial on `U_L^n` if `θ` is trivial on `U_K^m` and `m ≤ ⌈n / e⌉`. -/
private theorem normPullback_eq_one_of_le {θ : Kˣ →* ℂˣ} {m n : ℕ} (hθ : ∀ u ∈ 𝒰[K] m, θ u = 1)
    (hmn : m ≤ ⌈(n : ℚ) / ramificationIdx K L⌉₊) {u : Lˣ} (hu : u ∈ 𝒰[L] n) :
    normPullback L θ u = 1 :=
  hθ _ (unitFiltration_antitone _ hmn (map_norm_unitFiltration_le K L n ⟨u, hu, rfl⟩))

theorem IsSmooth.normPullback {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) :
    IsSmooth (LocalConstants.normPullback L θ) := by
  obtain ⟨m, hm⟩ := hθ
  refine ⟨ramificationIdx K L * m, fun u hu ↦ normPullback_eq_one_of_le L hm (le_of_eq ?_) hu⟩
  have he : (ramificationIdx K L : ℚ) ≠ 0 := by exact_mod_cast (ramificationIdx_pos K L).ne'
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ he, Nat.ceil_natCast]

private theorem lt_natCeil_div {k n : ℕ} (h : k * ramificationIdx K L < n) :
    k < ⌈(n : ℚ) / ramificationIdx K L⌉₊ := by
  have he : (0 : ℚ) < ramificationIdx K L := by exact_mod_cast ramificationIdx_pos K L
  rw [Nat.lt_ceil, lt_div_iff₀ he]
  exact_mod_cast h

/-- `θ(Nm(1 + x)) = θ(1 + Tr x)` if `θ` is trivial on `U_K^a` and `2 v_L(x)` is large. -/
private theorem exists_normPullback_apply_eq {θ : Kˣ →* ℂˣ} {a m : ℕ}
    (hθ : ∀ u ∈ 𝒰[K] a, θ u = 1) (hm : 1 ≤ m) (ham : (a - 1) * ramificationIdx K L < 2 * m)
    {u : Lˣ} (hu : (u : L) - 1 ∈ 𝔭[L] m) :
    ∃ v : Kˣ, (v : K) = 1 + Algebra.trace K L ((u : L) - 1) ∧ normPullback L θ u = θ v := by
  obtain ⟨w, hw, hN⟩ := exists_norm_one_add_eq (K := K) hm hu
  rw [add_sub_cancel] at hN
  have h0 : 1 + Algebra.trace K L ((u : L) - 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hN
    exact (u.isUnit.map (Algebra.norm K)).ne_zero hN
  have hwa : w ∈ 𝒰[K] a := by
    refine unitFiltration_antitone _ ?_ hw
    have := lt_natCeil_div (K := K) L ham
    push_cast at this
    omega
  refine ⟨Units.mk0 _ h0, rfl, ?_⟩
  have : Units.map (Algebra.norm K) u = Units.mk0 _ h0 * w := Units.ext hN
  rw [normPullback_apply, this, map_mul, hθ w hwa, mul_one]

variable {L} in
/-- If `L/K` is tame, then `d(θ_L) = e(L/K) d(θ)`. -/
theorem IsTame.depth_normPullback (h : IsTame K L) {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) :
    depth (normPullback L θ) = ramificationIdx K L * depth θ := by
  have he := ramificationIdx_pos K L
  have heq : (0 : ℚ) < ramificationIdx K L := by exact_mod_cast he
  have hsm := hθ.normPullback L
  set a := conductorExponent θ with haa
  have htriv := (conductorExponent_le_iff hθ (m := a)).1 haa.ge
  unfold depth
  rw [← haa]
  rcases le_or_gt a 1 with ha | ha
  · have : conductorExponent (normPullback L θ) ≤ 1 := by
      refine (conductorExponent_le_iff hsm).2 fun u hu ↦ normPullback_eq_one_of_le L htriv ?_ hu
      refine ha.trans (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos ?_ heq)).ne')
      norm_num
    rw [show a - 1 = 0 by omega, mul_zero]
    omega
  · set d := a - 1 with hd
    set e := ramificationIdx K L with he_def
    have hed : 1 ≤ e * d := Nat.mul_pos he (by omega)
    have hup : conductorExponent (normPullback L θ) ≤ e * d + 1 := by
      refine (conductorExponent_le_iff hsm).2 fun u hu ↦ normPullback_eq_one_of_le L htriv ?_ hu
      have := lt_natCeil_div (K := K) L (k := d) (n := e * d + 1) (by
        rw [← he_def, mul_comm]
        omega)
      omega
    have hlow : ¬ conductorExponent (normPullback L θ) ≤ e * d := by
      intro hle
      have htrivL := (conductorExponent_le_iff hsm).1 hle
      have : a ≤ d := by
        refine (conductorExponent_le_iff hθ).2 fun v hv ↦ ?_
        have hv' : (v : K) - 1 ∈ 𝔭[K] ⌈((e * d : ℕ) : ℚ) / e⌉ := by
          have : ⌈((e * d : ℕ) : ℚ) / e⌉ = d := by
            rw [Nat.cast_mul, mul_div_cancel_left₀ _ (by rw [he_def]; exact heq.ne'),
              Int.ceil_natCast]
          rw [this]
          exact hv.2
        have hmap := h.map_trace_primeZPow ((e * d : ℕ) : ℤ)
        rw [Int.cast_natCast, ← he_def] at hmap
        rw [← hmap] at hv'
        obtain ⟨x, hx, hxv⟩ := hv'
        change Algebra.trace K L x = (v : K) - 1 at hxv
        obtain ⟨u, hu, hux⟩ := exists_unit_eq_one_add (K := L) (h := e * d) (by omega) hx
        have hx' : (u : L) - 1 = x := by rw [hux, add_sub_cancel_left]
        obtain ⟨v', hv'1, hv'2⟩ := exists_normPullback_apply_eq (K := K) L htriv hed (by
          rw [← hd, ← he_def, mul_comm d]
          omega) (u := u) (by rw [hx']; exact hx)
        have : v' = v := Units.ext (by rw [hv'1, hx', hxv, add_sub_cancel])
        rw [← this, ← hv'2]
        exact htrivL u hu
      omega
    omega

variable {L} in
/-- If `h = d(θ) ≥ 1` and `b` is a leading element of `θ`, then `θ_L(1 + x) = ψ_L(b x)` for every
`x ∈ L` with `v_L(x) > e h / 2`. The variable `u` is `1 + x`. Tameness is not needed here. -/
theorem normPullback_apply_eq {ψ : AddChar K ℂ} {θ : Kˣ →* ℂˣ} (hθ : 1 ≤ depth θ) {b : K}
    (hb : IsLeadingElement ψ θ b) {u : Lˣ}
    (hu : ((ramificationIdx K L * depth θ : ℕ) : WithTop ℤ) < 2 • 𝓋[L] ((u : L) - 1)) :
    (normPullback L θ u : ℂ) = traceLift L ψ (algebraMap K L b * ((u : L) - 1)) := by
  have he := ramificationIdx_pos K L
  have heq : (0 : ℚ) < ramificationIdx K L := by exact_mod_cast he
  unfold depth at hθ hu
  set a := conductorExponent θ with haa
  have hsm : IsSmooth θ := isSmooth_of_conductorExponent_pos (by omega)
  have htriv := (conductorExponent_le_iff hsm (m := a)).1 haa.ge
  set e := ramificationIdx K L with he_def
  set m := e * (a - 1) / 2 + 1 with hm
  have hx : (u : L) - 1 ∈ 𝔭[L] m := by
    rw [mem_primeZPow]
    by_cases h0 : (u : L) - 1 = 0
    · rw [h0, AddValuation.map_zero]
      exact le_top
    obtain ⟨k, hk⟩ := exists_normalizedValuation_coe h0
    rw [hk] at hu ⊢
    rw [← WithTop.coe_nsmul, ← WithTop.coe_natCast, WithTop.coe_lt_coe, nsmul_eq_mul] at hu
    rw [WithTop.coe_le_coe]
    omega
  obtain ⟨v, hv, hNv⟩ := exists_normPullback_apply_eq (K := K) L htriv (m := m) (by omega) (by
    rw [← he_def, mul_comm]
    omega) hx
  have hvmem : v ∈ 𝒰[K] ((a + 1) / 2) := by
    rw [mem_unitFiltration_of_pos (by omega), hv, add_sub_cancel_left]
    have h1 := trace_mem_primeZPow (K := K) hx
    refine primeZPow_antitone ?_ h1
    have h2 : (((a + 1) / 2 : ℕ) : ℤ) - 1 < ⌈(m : ℚ) / e⌉ := by
      rw [Int.lt_ceil, lt_div_iff₀ (by rw [he_def]; exact heq)]
      have h3 : (((a + 1) / 2 - 1 : ℕ)) * e < m := by
        have h4 : ((a + 1) / 2 - 1) * 2 ≤ a - 1 := by omega
        have h5 := Nat.mul_le_mul_left e h4
        rw [← mul_assoc, mul_comm e] at h5
        omega
      have h6 : (((((a + 1) / 2 : ℕ) : ℤ) - 1 : ℤ) : ℚ) = (((a + 1) / 2 - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ (a + 1) / 2), Nat.cast_one, Int.cast_sub,
          Int.cast_natCast, Int.cast_one]
      rw [h6]
      exact_mod_cast h3
    rw [← he_def]
    omega
  rw [hNv, hb v (by rwa [← haa]), hv, add_sub_cancel_left]
  change ψ (b * Algebra.trace K L ((u : L) - 1)) =
    ψ (Algebra.trace K L (algebraMap K L b * ((u : L) - 1)))
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

variable {L} in
/-- If `L/K` is tame and `d(θ) ≥ 1`, a leading element of `θ` is a leading element of `θ_L`. -/
theorem IsTame.isLeadingElement_normPullback (h : IsTame K L) {ψ : AddChar K ℂ}
    {θ : Kˣ →* ℂˣ} (hθ : 1 ≤ depth θ) {b : K} (hb : IsLeadingElement ψ θ b) :
    IsLeadingElement (traceLift L ψ) (normPullback L θ) (algebraMap K L b) := by
  intro u hu
  have hsm : IsSmooth θ := by
    refine isSmooth_of_conductorExponent_pos ?_
    unfold depth at hθ
    omega
  have hd := h.depth_normPullback hsm
  have hed : 1 ≤ ramificationIdx K L * depth θ := Nat.mul_pos (ramificationIdx_pos K L) hθ
  have ha : conductorExponent (normPullback L θ) = ramificationIdx K L * depth θ + 1 := by
    rw [← hd]
    rw [← hd] at hed
    unfold depth at hed ⊢
    omega
  rw [ha] at hu
  refine normPullback_apply_eq hθ hb ?_
  set n := ramificationIdx K L * depth θ with hn
  have h2 := hu.2
  by_cases h0 : (u : L) - 1 = 0
  · rw [h0, AddValuation.map_zero, two_nsmul, top_add]
    exact WithTop.coe_lt_top _
  obtain ⟨k, hk⟩ := exists_normalizedValuation_coe h0
  rw [hk, WithTop.coe_le_coe] at h2
  rw [hk, ← WithTop.coe_nsmul, ← WithTop.coe_natCast, WithTop.coe_lt_coe, nsmul_eq_mul]
  omega

/-- If `a(θ) ≤ 1`, then `θ_L` is trivial on `U_L^1`. -/
theorem normPullback_apply_eq_one {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (ha : conductorExponent θ ≤ 1)
    {u : Lˣ} (hu : u ∈ 𝒰[L] 1) : normPullback L θ u = 1 := by
  refine normPullback_eq_one_of_le L ((conductorExponent_le_iff hθ).1 ha) ?_ hu
  have heq : (0 : ℚ) < ramificationIdx K L := by exact_mod_cast ramificationIdx_pos K L
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos (by norm_num) heq)).ne'

end Pullback

end LocalConstants
