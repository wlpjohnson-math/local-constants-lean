module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Valuation.Extension

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Henselian
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Non-archimedean local fields: normalized valuation, unit filtration, tame extensions

A non-archimedean local field is Mathlib's `IsNonarchimedeanLocalField K`, of any characteristic;
`ℚ_[p]` is an instance (`Mathlib.NumberTheory.Padics.LocalField`).
Its ring of integers, maximal ideal and residue field are Mathlib's `𝒪[K]`, `𝓂[K]` and `𝓀[K]`, and
`q_K` is `Nat.card 𝓀[K]`. A finite extension `L/K` of local fields is given by
`[Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]`; the last class says that the
valuation of `L` extends that of `K`.

## Main definitions

* `LocalConstants.normalizedValuation K`, notation `𝓋[K]`: the normalized valuation `v_K`, with
  values in `ℤ ∪ {∞}`.
* `LocalConstants.unitFiltration v m`, and `𝒰[K] m` for `v = v_K`: the unit filtration `U_K^m`.
* `LocalConstants.primeZPow v m`, and `𝔭[K] m` for `v = v_K`: the fractional ideal `𝔭_K^m`, `m ∈ ℤ`.
* `LocalConstants.ramificationIdx K L`: the ramification index `e(L/K)`.
* `LocalConstants.IsTame K L`: the extension `L/K` is tame.

## References

* J.-P. Serre, *Local fields*, Chapters II, III and V.
* The depth-bounded local converse paper, §2.1 and Lemma 2.1.
-/

@[expose] public section

open ValuativeRel

namespace LocalConstants

/-! ### Filtrations attached to an additive valuation -/

section AddValuation

variable {K : Type*} [Field K]

/-- The unit filtration `U_K^m` of a field `K` with additive valuation `v`: the units `u` with
`v u = 0` and `v (u - 1) ≥ m`. This is `𝒪_K^×` for `m = 0` (`mem_unitFiltration_zero`) and
`1 + 𝔭_K^m` for `m ≥ 1` (`mem_unitFiltration_of_pos`). -/
def unitFiltration (v : AddValuation K (WithTop ℤ)) (m : ℕ) : Subgroup Kˣ where
  carrier := {u | v (u : K) = 0 ∧ ((m : ℤ) : WithTop ℤ) ≤ v ((u : K) - 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simp [ha, hb], ?_⟩
    have h : ((a * b : Kˣ) : K) - 1 = a * (b - 1) + (a - 1) := by push_cast; ring
    rw [h]
    exact v.map_le_add (by rwa [v.map_mul, ha, zero_add]) ha'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have hinv : v ((a⁻¹ : Kˣ) : K) = 0 := by
      have h : v ((a : K) * ((a⁻¹ : Kˣ) : K)) = 0 := by simp
      rwa [v.map_mul, ha, zero_add] at h
    refine ⟨hinv, ?_⟩
    have h : ((a⁻¹ : Kˣ) : K) - 1 = ((a⁻¹ : Kˣ) : K) * (1 - a) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    rwa [h, v.map_mul, hinv, zero_add, v.map_sub_swap]

theorem mem_unitFiltration {v : AddValuation K (WithTop ℤ)} {m : ℕ} {u : Kˣ} :
    u ∈ unitFiltration v m ↔ v (u : K) = 0 ∧ ((m : ℤ) : WithTop ℤ) ≤ v ((u : K) - 1) :=
  Iff.rfl

/-- `U_K^0 = 𝒪_K^×`. -/
theorem mem_unitFiltration_zero {v : AddValuation K (WithTop ℤ)} {u : Kˣ} :
    u ∈ unitFiltration v 0 ↔ v (u : K) = 0 := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  exact v.map_le_sub (by simp [h]) (by simp)

/-- `U_K^m = 1 + 𝔭_K^m` for `m ≥ 1`. -/
theorem mem_unitFiltration_of_pos {v : AddValuation K (WithTop ℤ)} {m : ℕ} (hm : 0 < m)
    {u : Kˣ} : u ∈ unitFiltration v m ↔ ((m : ℤ) : WithTop ℤ) ≤ v ((u : K) - 1) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have h1 : v (1 : K) < v ((u : K) - 1) := by
    rw [v.map_one]
    exact lt_of_lt_of_le (by exact_mod_cast hm) h
  rw [v.map_eq_of_lt_sub h1, v.map_one]

/-- The unit filtration is decreasing. -/
theorem unitFiltration_antitone (v : AddValuation K (WithTop ℤ)) : Antitone (unitFiltration v) :=
  fun _ _ h _ hu ↦ ⟨hu.1, le_trans (by exact_mod_cast h) hu.2⟩

/-- The fractional ideal `𝔭_K^m = {x | v x ≥ m}`, for `m ∈ ℤ`, as an additive subgroup of `K`. -/
def primeZPow (v : AddValuation K (WithTop ℤ)) (m : ℤ) : AddSubgroup K where
  carrier := {x | (m : WithTop ℤ) ≤ v x}
  zero_mem' := by simp
  add_mem' := fun hx hy ↦ v.map_le_add hx hy
  neg_mem' := fun {x} hx ↦ by simpa [v.map_neg] using hx

theorem mem_primeZPow {v : AddValuation K (WithTop ℤ)} {m : ℤ} {x : K} :
    x ∈ primeZPow v m ↔ (m : WithTop ℤ) ≤ v x :=
  Iff.rfl

end AddValuation

/-! ### The normalized valuation of a local field -/

section Field

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

open scoped Classical in
/-- The normalized valuation `v_K : K → ℤ ∪ {∞}` of a non-archimedean local field: `v_K(0) = ∞`,
and for `x ≠ 0`, `v_K(x)` is minus the logarithm of `|x|` in Mathlib's value group, identified with
`ℤᵐ⁰` by the (unique) isomorphism `IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt`. It takes
the value `1` (`exists_normalizedValuation_eq`) and is characterized by this and by its ring of
integers (`eq_normalizedValuation`). -/
noncomputable def normalizedValuation : AddValuation K (WithTop ℤ) :=
  AddValuation.of
    (fun x ↦ if x = 0 then ⊤ else
      ((-WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x)) : ℤ) :
        WithTop ℤ))
    (by simp) (by simp)
    (fun x y ↦ by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases hxy : x + y = 0
      · simp [hxy]
      have h (z : K) (hz : z ≠ 0) :
          IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K z) ≠ 0 := by
        simpa using hz
      simp only [hx, hy, hxy, ite_false, min_le_iff, WithTop.coe_le_coe, neg_le_neg_iff]
      rw [WithZero.log_le_log (h _ hxy) (h _ hx), WithZero.log_le_log (h _ hxy) (h _ hy),
        map_le_map_iff, map_le_map_iff]
      exact (valuation K).map_add' x y)
    (fun x y ↦ by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have h (z : K) (hz : z ≠ 0) :
          IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K z) ≠ 0 := by
        simpa using hz
      simp only [hx, hy, mul_eq_zero, or_self, ite_false, map_mul]
      rw [WithZero.log_mul (h _ hx) (h _ hy), neg_add, WithTop.coe_add])

@[inherit_doc] scoped notation "𝓋[" K "]" => normalizedValuation K

/-- `𝒰[K] m` is the unit filtration `U_K^m` of the local field `K`. -/
scoped notation "𝒰[" K "]" => unitFiltration (normalizedValuation K)

/-- `𝔭[K] m` is the fractional ideal `𝔭_K^m` of the local field `K`, for `m ∈ ℤ`. -/
scoped notation "𝔭[" K "]" => primeZPow (normalizedValuation K)

variable {K}

theorem normalizedValuation_apply {x : K} (hx : x ≠ 0) : 𝓋[K] x =
    ((-WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x)) : ℤ) :
      WithTop ℤ) := by
  classical exact if_neg hx

/-- `v_K` reverses the order of Mathlib's valuation. -/
theorem normalizedValuation_le_iff {x y : K} : 𝓋[K] x ≤ 𝓋[K] y ↔ valuation K y ≤ valuation K x := by
  by_cases hy : y = 0
  · simp [hy]
  by_cases hx : x = 0
  · simp [hx, hy, (𝓋[K]).top_iff]
  have h (z : K) (hz : z ≠ 0) :
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K z) ≠ 0 := by
    simpa using hz
  rw [normalizedValuation_apply hx, normalizedValuation_apply hy, WithTop.coe_le_coe,
    neg_le_neg_iff, WithZero.log_le_log (h _ hy) (h _ hx), map_le_map_iff]

theorem normalizedValuation_ne_top {x : K} (hx : x ≠ 0) : 𝓋[K] x ≠ ⊤ :=
  (𝓋[K]).ne_top_iff.2 hx

/-- The value of `v_K` at a nonzero element is an integer. -/
theorem exists_normalizedValuation_coe {x : K} (hx : x ≠ 0) : ∃ n : ℤ, 𝓋[K] x = n :=
  ⟨_, normalizedValuation_apply hx⟩

/-- The ring of integers of `v_K` is Mathlib's `𝒪[K]`. -/
theorem zero_le_normalizedValuation_iff {x : K} : 0 ≤ 𝓋[K] x ↔ x ∈ 𝒪[K] := by
  have h := normalizedValuation_le_iff (x := (1 : K)) (y := x)
  rwa [AddValuation.map_one, map_one] at h

variable (K) in
/-- The normalized valuation takes every integer value; in particular uniformizers exist. -/
theorem exists_normalizedValuation_eq (m : ℤ) : ∃ x : Kˣ, 𝓋[K] (x : K) = m := by
  set e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (e.symm (WithZero.exp (-m)))
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, map_eq_zero] at hx
    exact WithZero.exp_ne_zero hx
  refine ⟨Units.mk0 x h0, ?_⟩
  rw [Units.val_mk0, normalizedValuation_apply h0, hx]
  simp [e]

/-- An element of `K` with `v_K ≥ 0`, as an element of `𝒪[K]`. -/
private noncomputable def toInt (x : K) (hx : 0 ≤ 𝓋[K] x) : 𝒪[K] :=
  ⟨x, zero_le_normalizedValuation_iff.1 hx⟩

theorem zero_le_normalizedValuation_coe (x : 𝒪[K]) : 0 ≤ 𝓋[K] (x : K) :=
  zero_le_normalizedValuation_iff.2 x.2

/-- Divisibility in `𝒪[K]` is the order of `v_K`. -/
theorem integer_dvd_iff {a b : 𝒪[K]} : a ∣ b ↔ 𝓋[K] (a : K) ≤ 𝓋[K] (b : K) := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, AddValuation.map_mul]
    exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe c)
  · intro h
    by_cases ha : (a : K) = 0
    · rw [ha, AddValuation.map_zero, top_le_iff, (𝓋[K]).top_iff] at h
      rw [show b = 0 from Subtype.ext h]
      exact dvd_zero a
    have hc : 0 ≤ 𝓋[K] ((b : K) / a) := by
      obtain ⟨n, hn⟩ := exists_normalizedValuation_coe ha
      have : (b : K) = (b : K) / a * a := by field_simp
      rw [this, AddValuation.map_mul, hn] at h
      exact WithTop.le_of_add_le_add_right WithTop.coe_ne_top (by rwa [zero_add])
    refine ⟨toInt _ hc, Subtype.ext ?_⟩
    simp only [toInt, Subring.coe_mul]
    field_simp

theorem integer_isUnit_iff {a : 𝒪[K]} : IsUnit a ↔ 𝓋[K] (a : K) = 0 := by
  rw [isUnit_iff_dvd_one, integer_dvd_iff, OneMemClass.coe_one, AddValuation.map_one]
  exact ⟨fun h ↦ le_antisymm h (zero_le_normalizedValuation_coe a), fun h ↦ h.le⟩

theorem WithTop.one_le_of_pos_int {a : WithTop ℤ} (h : 0 < a) : 1 ≤ a := by
  induction a with
  | top => exact le_top
  | coe n => norm_cast at h ⊢

theorem mem_maximalIdeal_iff_normalizedValuation {a : 𝒪[K]} : a ∈ 𝓂[K] ↔ 1 ≤ 𝓋[K] (a : K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, integer_isUnit_iff]
  refine ⟨fun h ↦ WithTop.one_le_of_pos_int
    (lt_of_le_of_ne (zero_le_normalizedValuation_coe a) (Ne.symm h)), fun h h0 ↦ ?_⟩
  rw [h0] at h
  exact absurd h (by decide)

/-- The maximal ideal of `𝒪[K]` is generated by any element of valuation one. -/
theorem maximalIdeal_eq_span {ϖ : 𝒪[K]} (hϖ : 𝓋[K] (ϖ : K) = 1) : 𝓂[K] = Ideal.span {ϖ} := by
  ext a
  rw [mem_maximalIdeal_iff_normalizedValuation, Ideal.mem_span_singleton, integer_dvd_iff, hϖ]

variable (K) in
theorem exists_uniformizer_integer : ∃ ϖ : 𝒪[K], 𝓋[K] (ϖ : K) = 1 := by
  obtain ⟨x, hx⟩ := exists_normalizedValuation_eq K 1
  refine ⟨toInt x ?_, hx⟩
  rw [hx]
  decide

/-- `x ∈ 𝓂_K^m` if and only if `v_K(x) ≥ m`. -/
theorem mem_maximalIdeal_pow_iff {x : 𝒪[K]} {m : ℕ} :
    x ∈ 𝓂[K] ^ m ↔ ((m : ℤ) : WithTop ℤ) ≤ 𝓋[K] (x : K) := by
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer_integer K
  rw [maximalIdeal_eq_span hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    integer_dvd_iff, SubmonoidClass.coe_pow, AddValuation.map_pow, hϖ, nsmul_one]
  rfl

theorem coe_zsmul_int (n k : ℤ) : ((n • k : ℤ) : WithTop ℤ) = n • (k : WithTop ℤ) := by
  cases n with
  | ofNat n => simp [← WithTop.coe_nsmul]
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, ← WithTop.coe_nsmul]
    rfl

theorem addValuation_map_zpow (w : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℤ) :
    w (x ^ n) = n • w x := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (w.ne_top_iff.2 hx)
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, AddValuation.map_inv, w.map_pow, negSucc_zsmul, ← hk]

theorem normalizedValuation_units_zpow {ϖ : Kˣ} {k : ℤ} (hϖ : 𝓋[K] (ϖ : K) = k) (n : ℤ) :
    𝓋[K] ((ϖ ^ n : Kˣ) : K) = ((n * k : ℤ) : WithTop ℤ) := by
  rw [Units.val_zpow_eq_zpow_val, addValuation_map_zpow _ ϖ.ne_zero, hϖ, ← coe_zsmul_int]
  rfl

/-- The normalized valuation is the only `ℤ ∪ {∞}`-valued valuation with ring of integers `𝒪[K]`
that takes the value `1`. -/
theorem eq_normalizedValuation {w : AddValuation K (WithTop ℤ)} (hw : ∀ x, 0 ≤ w x ↔ x ∈ 𝒪[K])
    (h1 : ∃ x, w x = 1) : w = 𝓋[K] := by
  have hnonneg (x : K) : 0 ≤ w x ↔ 0 ≤ 𝓋[K] x := by
    rw [hw, zero_le_normalizedValuation_iff]
  have hunit (u : K) (hu : 𝓋[K] u = 0) : w u = 0 := by
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hinv : 𝓋[K] u⁻¹ = 0 := by rw [AddValuation.map_inv, hu, neg_zero]
    have h1 : 0 ≤ w u := (hnonneg u).2 hu.ge
    have h2 : 0 ≤ w u⁻¹ := (hnonneg _).2 hinv.ge
    refine le_antisymm ?_ h1
    have h3 : w u + w u⁻¹ = 0 := by rw [← w.map_mul, mul_inv_cancel₀ hu0, w.map_one]
    exact h3 ▸ le_add_of_nonneg_right h2
  obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq K 1
  have hw' (x : K) (n : ℤ) (hx : 𝓋[K] x = n) : w x = n • w ϖ := by
    have hu : 𝓋[K] (x * ((ϖ ^ (-n) : Kˣ) : K)) = 0 := by
      have : 𝓋[K] ((ϖ ^ (-n) : Kˣ) : K) = ((-n : ℤ) : WithTop ℤ) := by
        rw [normalizedValuation_units_zpow hϖ, mul_one]
      rw [AddValuation.map_mul, hx, this, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
    have hxu : x = x * ((ϖ ^ (-n) : Kˣ) : K) * ((ϖ : K) ^ n) := by
      rw [Units.val_zpow_eq_zpow_val, mul_assoc, ← zpow_add₀ ϖ.ne_zero, neg_add_cancel,
        zpow_zero, mul_one]
    conv_lhs => rw [hxu]
    rw [w.map_mul, hunit _ hu, zero_add, addValuation_map_zpow w ϖ.ne_zero]
  obtain ⟨x1, hx1⟩ := h1
  have hx10 : x1 ≠ 0 := by
    rintro rfl
    simp at hx1
  obtain ⟨n, hn⟩ := exists_normalizedValuation_coe hx10
  have hϖw : w ϖ = 1 := by
    have h0 : 0 ≤ w ϖ := (hnonneg _).2 (by rw [hϖ]; decide)
    have htop : w ϖ ≠ ⊤ := w.ne_top_iff.2 ϖ.ne_zero
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 htop
    have h2 := hw' x1 n hn
    rw [hx1, ← hk, ← coe_zsmul_int, ← WithTop.coe_one, WithTop.coe_inj, smul_eq_mul] at h2
    rw [← hk] at h0
    have hk0 : 0 ≤ k := by exact_mod_cast h0
    rw [← hk, Int.eq_one_of_mul_eq_one_left hk0 h2.symm]
    rfl
  refine AddValuation.ext fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨m, hm⟩ := exists_normalizedValuation_coe hx
  rw [hw' x m hm, hϖw, hm, ← WithTop.coe_one, ← coe_zsmul_int, smul_eq_mul, mul_one]

/-! ### Structure of the unit group -/

/-- `[U_K^n : U_K^(n+1)] = q_K` for `n ≥ 1`, by `u ↦ (u - 1) / ϖ^n mod 𝓂_K`. -/
private theorem relIndex_unitFiltration_succ {n : ℕ} (hn : 1 ≤ n) :
    (𝒰[K] (n + 1)).relIndex (𝒰[K] n) = Nat.card 𝓀[K] := by
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer_integer K
  have hϖ0 : (ϖ : K) ≠ 0 := by
    intro h
    simp [h] at hϖ
  have hpow : 𝓋[K] ((ϖ : K) ^ n) = ((n : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hϖ, nsmul_one]
    rfl
  have hpow0 : (ϖ : K) ^ n ≠ 0 := pow_ne_zero _ hϖ0
  have hdiv (y : K) (k : ℕ) : ((k : ℤ) : WithTop ℤ) ≤ 𝓋[K] (y / (ϖ : K) ^ n) ↔
      (((n + k : ℕ) : ℤ) : WithTop ℤ) ≤ 𝓋[K] y := by
    conv_rhs => rw [← div_mul_cancel₀ y hpow0, AddValuation.map_mul, hpow, Nat.cast_add,
      WithTop.coe_add, add_comm (((n : ℤ)) : WithTop ℤ)]
    rw [WithTop.add_le_add_iff_right WithTop.coe_ne_top]
  have hint (u : 𝒰[K] n) : 0 ≤ 𝓋[K] ((((u : Kˣ) : K) - 1) / (ϖ : K) ^ n) := by
    refine (hdiv _ 0).2 ?_
    simpa using u.2.2
  let f : 𝒰[K] n →* Multiplicative 𝓀[K] :=
    MonoidHom.mk' (fun u ↦ .ofAdd (IsLocalRing.residue 𝒪[K] (toInt _ (hint u)))) fun a b ↦ by
      rw [← ofAdd_add, ← map_add]
      congr 1
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        mem_maximalIdeal_iff_normalizedValuation]
      have h : ((toInt _ (hint (a * b)) - (toInt _ (hint a) + toInt _ (hint b)) : 𝒪[K]) : K) =
          ((((a : Kˣ) : K) - 1) * (((b : Kˣ) : K) - 1)) / (ϖ : K) ^ n := by
        simp only [toInt, AddSubgroupClass.coe_sub, Subring.coe_add, Subgroup.coe_mul,
          Units.val_mul]
        ring
      rw [h]
      refine (hdiv _ 1).2 ?_
      rw [AddValuation.map_mul]
      refine le_trans ?_ (add_le_add a.2.2 b.2.2)
      exact_mod_cast (by omega : n + 1 ≤ n + n)
  have hker : f.ker = (𝒰[K] (n + 1)).subgroupOf (𝒰[K] n) := by
    ext u
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
      mem_unitFiltration_of_pos n.succ_pos]
    change Multiplicative.ofAdd (IsLocalRing.residue 𝒪[K] (toInt _ (hint u))) = 1 ↔ _
    rw [ofAdd_eq_one, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation]
    exact hdiv _ 1
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, hz⟩ := IsLocalRing.residue_surjective y.toAdd
    have h1 : (((n : ℕ) : ℤ) : WithTop ℤ) ≤ 𝓋[K] ((ϖ : K) ^ n * z) := by
      rw [AddValuation.map_mul, hpow]
      exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe z)
    have hv : (1 : WithTop ℤ) ≤ 𝓋[K] ((ϖ : K) ^ n * z) :=
      le_trans (by exact_mod_cast hn) h1
    have h0 : 1 + (ϖ : K) ^ n * z ≠ 0 := by
      intro h
      rw [show (ϖ : K) ^ n * z = -1 by linear_combination h, AddValuation.map_neg,
        AddValuation.map_one] at hv
      exact absurd hv (by decide)
    have hmem : Units.mk0 _ h0 ∈ 𝒰[K] n := by
      rw [mem_unitFiltration_of_pos hn, Units.val_mk0, add_sub_cancel_left]
      exact h1
    refine ⟨⟨_, hmem⟩, ?_⟩
    change Multiplicative.ofAdd (IsLocalRing.residue 𝒪[K] _) = y
    rw [← ofAdd_toAdd y, ← hz]
    congr 2
    exact Subtype.ext (by simp [toInt, hϖ0])
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj,
    Subgroup.card_top]
  rfl

/-- `[U_K : U_K^1] = q_K - 1`, by reduction modulo `𝓂_K`. -/
private theorem relIndex_unitFiltration_one :
    (𝒰[K] 1).relIndex (𝒰[K] 0) = Nat.card 𝓀[K] - 1 := by
  have hint (u : 𝒰[K] 0) : 0 ≤ 𝓋[K] ((u : Kˣ) : K) := (mem_unitFiltration_zero.1 u.2).ge
  let g : 𝒰[K] 0 →* 𝓀[K] :=
    { toFun := fun u ↦ IsLocalRing.residue 𝒪[K] (toInt _ (hint u))
      map_one' := map_one (IsLocalRing.residue 𝒪[K])
      map_mul' := fun a b ↦ by
        rw [← map_mul]
        rfl }
  let f : 𝒰[K] 0 →* 𝓀[K]ˣ := g.toHomUnits
  have hker : f.ker = (𝒰[K] 1).subgroupOf (𝒰[K] 0) := by
    ext u
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_unitFiltration_of_pos one_pos,
      Units.ext_iff]
    change IsLocalRing.residue 𝒪[K] (toInt _ (hint u)) = 1 ↔ _
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[K]), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation]
    rfl
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, hz⟩ := IsLocalRing.residue_surjective (y : 𝓀[K])
    have hzu : IsUnit z := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hz]
      exact y.ne_zero
    have hzv := integer_isUnit_iff.1 hzu
    have hz0 : (z : K) ≠ 0 := by
      intro h
      simp [h] at hzv
    refine ⟨⟨Units.mk0 _ hz0, mem_unitFiltration_zero.2 hzv⟩, Units.ext ?_⟩
    change IsLocalRing.residue 𝒪[K] _ = _
    rw [← hz]
    rfl
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj,
    Subgroup.card_top, Nat.card_units]

/-- `[U_K^m : U_K^n] = q_K^(n - m)` for `1 ≤ m ≤ n`. -/
theorem relIndex_unitFiltration {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (𝒰[K] n).relIndex (𝒰[K] m) = Nat.card 𝓀[K] ^ (n - m) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ (unitFiltration_antitone _ n.le_succ)
        (unitFiltration_antitone _ hmn), ih, relIndex_unitFiltration_succ (hm.trans hmn),
      Nat.succ_sub hmn, pow_succ']

/-- `[U_K : U_K^n] = (q_K - 1) q_K^(n - 1)` for `n ≥ 1`. -/
theorem relIndex_unitFiltration_zero {n : ℕ} (hn : 1 ≤ n) :
    (𝒰[K] n).relIndex (𝒰[K] 0) = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (n - 1) := by
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (unitFiltration_antitone _ hn)
      (unitFiltration_antitone _ zero_le_one), relIndex_unitFiltration le_rfl hn,
    relIndex_unitFiltration_one, mul_comm]

/-- Reduction is injective on roots of unity of order prime to `p`: such a root of unity in `U_K^1`
is `1`. -/
theorem eq_one_of_pow_eq_one_of_mem_unitFiltration {n : ℕ} (hn : ¬ ringChar 𝓀[K] ∣ n) {ζ : Kˣ}
    (hζ : ζ ^ n = 1) (hζ' : ζ ∈ 𝒰[K] 1) : ζ = 1 := by
  have hζv : 𝓋[K] (ζ : K) = 0 := hζ'.1
  have h1 : (1 : WithTop ℤ) ≤ 𝓋[K] ((ζ : K) - 1) := hζ'.2
  set z : 𝒪[K] := ⟨ζ, zero_le_normalizedValuation_iff.1 hζv.ge⟩ with hz
  have hres : IsLocalRing.residue 𝒪[K] z = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[K]), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation]
    exact h1
  have hsum : ∑ i ∈ Finset.range n, z ^ i ≠ 0 := by
    intro h
    have h' := congr_arg (IsLocalRing.residue 𝒪[K]) h
    simp only [map_sum, map_pow, hres, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, map_zero] at h'
    exact hn ((ringChar.spec _ n).1 h')
  have h2 : (∑ i ∈ Finset.range n, z ^ i) * (z - 1) = 0 := by
    rw [geom_sum_mul, sub_eq_zero]
    exact Subtype.ext (by simpa [hz] using congr_arg Units.val hζ)
  have h3 := (mul_eq_zero.1 h2).resolve_left hsum
  rw [sub_eq_zero] at h3
  exact Units.ext (congr_arg Subtype.val h3)

/-- Teichmüller representatives: every unit of `𝒪[K]` is congruent modulo `𝓂_K` to a `(q-1)`-th
root of unity (Hensel's lemma). -/
private theorem exists_rootsOfUnity_sub_mem (w : Kˣ) (hw : 𝓋[K] (w : K) = 0) :
    ∃ ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K, (1 : WithTop ℤ) ≤ 𝓋[K] ((w : K) - (ζ : Kˣ)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have hq1 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  set a : 𝒪[K] := toInt (w : K) hw.ge with ha
  have hau : IsUnit a := integer_isUnit_iff.2 hw
  have : Fintype 𝓀[K] := Fintype.ofFinite _
  have hres : IsLocalRing.residue 𝒪[K] a ^ (Nat.card 𝓀[K] - 1) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _
      ((IsLocalRing.residue_ne_zero_iff_isUnit a).2 hau)
  have hmonic : (Polynomial.X ^ (Nat.card 𝓀[K] - 1) - 1 : Polynomial 𝒪[K]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : 𝒪[K]) (by omega : Nat.card 𝓀[K] - 1 ≠ 0)
  have h1 : (Polynomial.X ^ (Nat.card 𝓀[K] - 1) - 1 : Polynomial 𝒪[K]).eval a ∈ 𝓂[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [← Nat.card_eq_fintype_card, hres]
  have h2 : IsUnit (Ideal.Quotient.mk 𝓂[K]
      ((Polynomial.X ^ (Nat.card 𝓀[K] - 1) - 1 : Polynomial 𝒪[K]).derivative.eval a)) := by
    change IsUnit (IsLocalRing.residue 𝒪[K] _)
    rw [isUnit_iff_ne_zero]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_mul, map_pow]
    refine mul_ne_zero ?_ (pow_ne_zero _ ((IsLocalRing.residue_ne_zero_iff_isUnit a).2 hau))
    rw [map_natCast, Nat.cast_sub hq1.le, Nat.cast_one, Nat.card_eq_fintype_card,
      Nat.cast_card_eq_zero, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian (I := 𝓂[K]) _ hmonic a h1 h2
  have hb1 : (b : K) ^ (Nat.card 𝓀[K] - 1) = 1 := by
    have : b ^ (Nat.card 𝓀[K] - 1) = 1 := by simpa [sub_eq_zero] using hb
    simpa using congr_arg Subtype.val this
  have : NeZero (Nat.card 𝓀[K] - 1) := ⟨by omega⟩
  refine ⟨rootsOfUnity.mkOfPowEq (b : K) hb1, ?_⟩
  rw [mem_maximalIdeal_iff_normalizedValuation, AddSubgroupClass.coe_sub] at hba
  rw [AddValuation.map_sub_swap]
  simpa [ha, toInt] using hba

/-- `K^× = ϖ^ℤ × μ_{q-1}(K) × U_K^1` for a uniformizer `ϖ` of `K`. -/
theorem existsUnique_eq_zpow_mul_rootsOfUnity_mul {ϖ : Kˣ} (hϖ : 𝓋[K] (ϖ : K) = 1) (x : Kˣ) :
    ∃! y : ℤ × rootsOfUnity (Nat.card 𝓀[K] - 1) K × 𝒰[K] 1,
      x = ϖ ^ y.1 * (y.2.1 : Kˣ) * (y.2.2 : Kˣ) := by
  have hq1 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have : NeZero (Nat.card 𝓀[K] - 1) := ⟨by omega⟩
  have hchar : ¬ ringChar 𝓀[K] ∣ Nat.card 𝓀[K] - 1 := by
    intro h
    rw [← ringChar.spec, Nat.cast_sub hq1.le, Nat.cast_one, sub_eq_zero] at h
    have : Fintype 𝓀[K] := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero] at h
    exact zero_ne_one h
  have htors (ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K) : 𝓋[K] ((ζ : Kˣ) : K) = 0 := by
    have h : (Nat.card 𝓀[K] - 1) • 𝓋[K] ((ζ : Kˣ) : K) = 0 := by
      rw [← AddValuation.map_pow, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ζ.2,
        Units.val_one, AddValuation.map_one]
    obtain ⟨k, hk⟩ := exists_normalizedValuation_coe (ζ : Kˣ).ne_zero
    rw [hk, ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_inj, smul_eq_zero] at h
    rw [hk, h.resolve_left (NeZero.ne _), WithTop.coe_zero]
  have hval (y : ℤ × rootsOfUnity (Nat.card 𝓀[K] - 1) K × 𝒰[K] 1) :
      𝓋[K] ((ϖ ^ y.1 * (y.2.1 : Kˣ) * (y.2.2 : Kˣ) : Kˣ) : K) = (y.1 : WithTop ℤ) := by
    rw [Units.val_mul, Units.val_mul, AddValuation.map_mul, AddValuation.map_mul, htors,
      y.2.2.2.1, normalizedValuation_units_zpow hϖ, mul_one, add_zero, add_zero]
  obtain ⟨n, hn⟩ := exists_normalizedValuation_coe x.ne_zero
  set w : Kˣ := x * ϖ ^ (-n) with hw
  have hwv : 𝓋[K] (w : K) = 0 := by
    rw [hw, Units.val_mul, AddValuation.map_mul, hn, normalizedValuation_units_zpow hϖ, mul_one,
      ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
  obtain ⟨ζ, hζ⟩ := exists_rootsOfUnity_sub_mem w hwv
  have hu : (ζ : Kˣ)⁻¹ * w ∈ 𝒰[K] 1 := by
    rw [mem_unitFiltration_of_pos one_pos]
    have h : (((ζ : Kˣ)⁻¹ * w : Kˣ) : K) - 1 =
        (((ζ : Kˣ)⁻¹ : Kˣ) : K) * ((w : K) - (ζ : Kˣ)) := by
      rw [mul_sub, Units.inv_mul, Units.val_mul]
    rw [h, AddValuation.map_mul, Units.val_inv_eq_inv_val, AddValuation.map_inv, htors, neg_zero,
      zero_add]
    exact hζ
  have hx : x = ϖ ^ n * (ζ : Kˣ) * ((ζ : Kˣ)⁻¹ * w) := by
    rw [mul_assoc, mul_inv_cancel_left, hw, mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero,
      mul_one]
  refine ⟨(n, ζ, ⟨_, hu⟩), hx, ?_⟩
  rintro ⟨m, ξ, u⟩ h
  have hmn : m = n := by
    have h' := hval (m, ξ, u)
    rw [← h, hn, WithTop.coe_inj] at h'
    exact h'.symm
  subst hmn
  have h' : (ξ : Kˣ) * (u : Kˣ) = (ζ : Kˣ) * ((ζ : Kˣ)⁻¹ * w) := by
    have := h.symm.trans hx
    simpa only [mul_assoc, mul_right_inj] using this
  have h1 : ((ζ : Kˣ)⁻¹ * ξ : Kˣ) = 1 := by
    refine eq_one_of_pow_eq_one_of_mem_unitFiltration hchar ?_ ?_
    · rw [mul_pow, inv_pow, (mem_rootsOfUnity _ _).1 ζ.2, (mem_rootsOfUnity _ _).1 ξ.2, inv_one,
        one_mul]
    · have : (ζ : Kˣ)⁻¹ * ξ = ((ζ : Kˣ)⁻¹ * w) * (u : Kˣ)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, h', mul_inv_cancel_left]
      rw [this]
      exact mul_mem hu (inv_mem u.2)
  have h2 : ξ = ζ := Subtype.ext (inv_mul_eq_one.1 h1).symm
  subst h2
  have h3 : (u : Kˣ) = (ξ : Kˣ)⁻¹ * w := by
    rw [mul_inv_cancel_left] at h'
    rw [← h', inv_mul_cancel_left]
  simp only [Prod.mk.injEq, true_and]
  exact Subtype.ext h3

end Field

/-! ### Finite extensions -/

section Extension

/-- A valuative extension is an extension of valuations in the sense of `Valuation.HasExtension`.
This gives Mathlib's `𝒪[K]`-algebra structure on `𝒪[L]`. -/
instance hasExtension_valuation {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] : (valuation K).HasExtension (valuation L) where
  val_isEquiv_comap x y := by
    rw [Valuation.comap_apply, Valuation.comap_apply, ← Valuation.Compatible.vle_iff_le,
      ← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

variable (K L : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]

/-- The ramification index `e(L/K)` of an extension of local fields: Mathlib's
`Ideal.ramificationIdx` of the maximal ideal of `𝒪[L]` over `𝒪[K]`. It is characterized by
`v_L(x) = e(L/K) v_K(x)` for `x ∈ K` (`normalizedValuation_algebraMap`). -/
noncomputable def ramificationIdx : ℕ :=
  𝓂[L].ramificationIdx 𝒪[K]

/-- The extension `L/K` is tame: the residue characteristic `p` does not divide `e(L/K)`. (The
residue extension is separable, because the residue fields are finite.) -/
def IsTame : Prop :=
  ¬ ringChar 𝓀[K] ∣ ramificationIdx K L

section Basis

variable {K L}

private theorem valuation_algebraMap_le_iff (x y : K) :
    𝓋[L] (algebraMap K L x) ≤ 𝓋[L] (algebraMap K L y) ↔ 𝓋[K] x ≤ 𝓋[K] y := by
  rw [normalizedValuation_le_iff, normalizedValuation_le_iff]
  exact Valuation.HasExtension.val_map_le_iff (vR := valuation K) (vA := valuation L) _ _

/-- `v_L = e v_K` on `K` for some `e > 0`; `e` is then the ramification index. -/
private theorem exists_valuation_algebraMap :
    ∃ e : ℕ, 0 < e ∧ ∀ x : K, 𝓋[L] (algebraMap K L x) = e • 𝓋[K] x := by
  obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq K 1
  have hunit (u : K) (hu : 𝓋[K] u = 0) : 𝓋[L] (algebraMap K L u) = 0 := by
    have h1 := (valuation_algebraMap_le_iff (L := L) 1 u).2 (by rw [hu, AddValuation.map_one])
    have h2 := (valuation_algebraMap_le_iff (L := L) u 1).2 (by rw [hu, AddValuation.map_one])
    rw [map_one, AddValuation.map_one] at h1 h2
    exact le_antisymm h2 h1
  have hpos : 0 < 𝓋[L] (algebraMap K L ϖ) := by
    refine lt_of_not_ge fun h ↦ ?_
    have := (valuation_algebraMap_le_iff (L := L) (ϖ : K) 1).1 (by rwa [map_one,
      AddValuation.map_one])
    rw [hϖ, AddValuation.map_one] at this
    exact absurd this (by decide)
  have hϖ0 : algebraMap K L ϖ ≠ 0 := (map_ne_zero _).2 ϖ.ne_zero
  obtain ⟨k, hk⟩ := exists_normalizedValuation_coe hϖ0
  rw [hk] at hpos
  have hk0 : 0 < k := by exact_mod_cast hpos
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
  have he : 0 < e := by exact_mod_cast hk0
  refine ⟨e, he, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    simp [succ_nsmul]
  obtain ⟨n, hn⟩ := exists_normalizedValuation_coe hx
  have hu : 𝓋[K] (x * (ϖ : K) ^ (-n)) = 0 := by
    rw [AddValuation.map_mul, hn, addValuation_map_zpow _ ϖ.ne_zero, hϖ, ← coe_zsmul_int,
      ← WithTop.coe_add, smul_eq_mul, mul_one, add_neg_cancel, WithTop.coe_zero]
  have hxu : x = x * (ϖ : K) ^ (-n) * (ϖ : K) ^ n := by
    rw [mul_assoc, ← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [hxu]
  rw [map_mul, AddValuation.map_mul, hunit _ hu, zero_add, map_zpow₀,
    addValuation_map_zpow _ hϖ0, hk, hn, ← coe_zsmul_int, ← WithTop.coe_nsmul]
  congr 1
  simp [mul_comm]

private theorem valuation_algebraMap_eq (x : K) :
    𝓋[L] (algebraMap K L x) = ramificationIdx K L • 𝓋[K] x ∧ 0 < ramificationIdx K L := by
  obtain ⟨e, he, h⟩ := exists_valuation_algebraMap (K := K) (L := L)
  suffices ramificationIdx K L = e by exact this ▸ ⟨h x, he⟩
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer_integer K
  obtain ⟨P, hP⟩ := exists_uniformizer_integer L
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hϖL : 𝓋[L] (algebraMap 𝒪[K] 𝒪[L] ϖ : L) = 𝓋[L] ((P ^ e : 𝒪[L]) : L) := by
    change 𝓋[L] (algebraMap K L ϖ) = _
    rw [h, hϖ, SubmonoidClass.coe_pow, AddValuation.map_pow, hP]
  have hmap : 𝓂[K].map (algebraMap 𝒪[K] 𝒪[L]) = 𝓂[L] ^ e := by
    rw [maximalIdeal_eq_span hϖ, maximalIdeal_eq_span hP, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
    exact associated_of_dvd_dvd (integer_dvd_iff.2 hϖL.le) (integer_dvd_iff.2 hϖL.ge)
  have hne : 𝓂[L] ≠ ⊥ := by
    rw [maximalIdeal_eq_span hP, Ne, Ideal.span_singleton_eq_bot]
    exact hP0
  rw [ramificationIdx, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity 𝓂[K] 𝓂[L]
    (by rw [hmap]; exact pow_ne_zero _ hne), hmap]
  exact multiplicity_pow_self_of_prime
    (Ideal.prime_of_isPrime hne (IsLocalRing.maximalIdeal.isMaximal _).isPrime) _

/-- The lifts of a basis of the residue extension, times the powers `Π ^ j`, `j < e`, of a
uniformizer of `L`, form a basis of `L/K` in which the valuation is computed coordinatewise. -/
private theorem exists_adaptedBasis {P : L} (hP : 𝓋[L] P = 1) {f : ℕ}
    (bk : Module.Basis (Fin f) 𝓀[K] 𝓀[L]) (b : Fin f → 𝒪[L])
    (hb : ∀ i, IsLocalRing.residue 𝒪[L] (b i) = bk i) :
    ∃ B : Module.Basis (Fin f × Fin (ramificationIdx K L)) K L,
      (∀ ij, B ij = (b ij.1 : L) * P ^ (ij.2 : ℕ)) ∧
      ∀ (c : Fin f × Fin (ramificationIdx K L) → K) (m : ℤ),
        (m : WithTop ℤ) ≤ 𝓋[L] (∑ ij, c ij • ((b ij.1 : L) * P ^ (ij.2 : ℕ))) ↔
          ∀ ij, (m : WithTop ℤ) ≤
            ramificationIdx K L • 𝓋[K] (c ij) + (((ij.2 : ℕ) : ℤ) : WithTop ℤ) := by
  set e := ramificationIdx K L with he_def
  have hv (x : K) : 𝓋[L] (algebraMap K L x) = e • 𝓋[K] x := (valuation_algebraMap_eq x).1
  have he : 0 < e := (valuation_algebraMap_eq (L := L) (0 : K)).2
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hPpow (n : ℕ) : 𝓋[L] (P ^ n) = ((n : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hP, nsmul_one]
    rfl
  -- the valuation of a combination of the lifts
  have hres (c : Fin f → K) :
      ∃ i, 𝓋[L] (∑ i, c i • (b i : L)) = e • 𝓋[K] (c i) ∧ ∀ i', 𝓋[K] (c i) ≤ 𝓋[K] (c i') := by
    have : Nonempty (Fin f) := bk.index_nonempty
    obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i ↦ 𝓋[K] (c i))
      Finset.univ_nonempty
    refine ⟨i0, ?_, fun i ↦ hmin i (Finset.mem_univ _)⟩
    by_cases h0 : c i0 = 0
    · have : ∀ i, c i = 0 := fun i ↦ by
        have h := hmin i (Finset.mem_univ _)
        rwa [h0, AddValuation.map_zero, top_le_iff, (𝓋[K]).top_iff] at h
      simp only [this, zero_smul, Finset.sum_const_zero]
      rw [← hv, map_zero (algebraMap K L)]
    have hint (i : Fin f) : 0 ≤ 𝓋[K] (c i / c i0) := by
      obtain ⟨n, hn⟩ := exists_normalizedValuation_coe h0
      have h := hmin i (Finset.mem_univ _)
      rw [← div_mul_cancel₀ (c i) h0, AddValuation.map_mul, hn] at h
      exact WithTop.le_of_add_le_add_right WithTop.coe_ne_top (by rwa [zero_add])
    set w : 𝒪[L] := ∑ i, algebraMap 𝒪[K] 𝒪[L] (toInt _ (hint i)) * b i with hw
    have hwu : IsUnit w := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      intro h
      have h' : ∑ i, IsLocalRing.residue 𝒪[K] (toInt _ (hint i)) • bk i = 0 := by
        rw [hw, map_sum] at h
        rw [← h]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, hb, Algebra.smul_def]
        rfl
      have h1 := Fintype.linearIndependent_iff.1 bk.linearIndependent _ h' i0
      have h2 : toInt _ (hint i0) = 1 := Subtype.ext (by simp [toInt, h0])
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    have hsum : ∑ i, c i • (b i : L) = algebraMap K L (c i0) * (w : L) := by
      rw [hw, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ = algebraMap K L (c i0) * (algebraMap K L (c i / c i0) * (b i : L))
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ h0, Algebra.smul_def]
    rw [hsum, AddValuation.map_mul, integer_isUnit_iff.1 hwu, add_zero, hv]
  have formula (c : Fin f × Fin e → K) (m : ℤ) :
      (m : WithTop ℤ) ≤ 𝓋[L] (∑ ij, c ij • ((b ij.1 : L) * P ^ (ij.2 : ℕ))) ↔
        ∀ ij, (m : WithTop ℤ) ≤ e • 𝓋[K] (c ij) + (((ij.2 : ℕ) : ℤ) : WithTop ℤ) := by
    constructor
    swap
    · intro h
      refine (𝓋[L]).map_le_sum fun ij _ ↦ ?_
      rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_mul, hv, hPpow]
      refine (h ij).trans (add_le_add le_rfl ?_)
      exact le_add_of_nonneg_left (zero_le_normalizedValuation_coe _)
    intro h
    set S : Fin e → L := fun j ↦ ∑ i, c (i, j) • (b i : L) with hS
    have hsum : ∑ ij, c ij • ((b ij.1 : L) * P ^ (ij.2 : ℕ)) = ∑ j, S j * P ^ (j : ℕ) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [hS, Finset.sum_mul, smul_mul_assoc]
    have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
    obtain ⟨j0, -, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin e ↦ 𝓋[L] (S j * P ^ (j : ℕ))) Finset.univ_nonempty
    have hterm (j : Fin e) : (m : WithTop ℤ) ≤ 𝓋[L] (S j * P ^ (j : ℕ)) := by
      refine le_trans ?_ (hmin j (Finset.mem_univ _))
      by_cases htop : 𝓋[L] (S j0 * P ^ (j0 : ℕ)) = ⊤
      · simp [htop]
      have heq : 𝓋[L] (∑ j, S j * P ^ (j : ℕ)) = 𝓋[L] (S j0 * P ^ (j0 : ℕ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        refine (𝓋[L]).map_add_eq_of_lt_left ((𝓋[L]).map_lt_sum htop fun k hk ↦ ?_)
        refine lt_of_le_of_ne (hmin k (Finset.mem_univ _)) fun hjk ↦ ?_
        obtain ⟨i, hi⟩ := hres fun i ↦ c (i, k)
        obtain ⟨i', hi'⟩ := hres fun i ↦ c (i, j0)
        replace hi : 𝓋[L] (S k) = e • 𝓋[K] (c (i, k)) := hi.1
        replace hi' : 𝓋[L] (S j0) = e • 𝓋[K] (c (i', j0)) := hi'.1
        rw [AddValuation.map_mul, hPpow, hi'] at htop hjk
        rw [AddValuation.map_mul, hPpow, hi] at hjk
        have hc' : c (i', j0) ≠ 0 := by
          intro h0
          apply htop
          rw [h0, ← hv, map_zero (algebraMap K L), AddValuation.map_zero, top_add]
        obtain ⟨n', hn'⟩ := exists_normalizedValuation_coe hc'
        have hc : c (i, k) ≠ 0 := by
          intro h0
          rw [h0, ← hv (0 : K), map_zero (algebraMap K L),AddValuation.map_zero, top_add, hn',
            ← WithTop.coe_nsmul, ← WithTop.coe_add] at hjk
          exact WithTop.coe_ne_top hjk
        obtain ⟨n, hn⟩ := exists_normalizedValuation_coe hc
        rw [hn, hn', ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,
          ← WithTop.coe_add, WithTop.coe_inj, nsmul_eq_mul, nsmul_eq_mul] at hjk
        have hmod := congr_arg (· % (e : ℤ)) hjk
        simp only [Int.mul_add_emod_self_left] at hmod
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j0.2),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.2)] at hmod
        exact (Finset.mem_erase.1 hk).1 (Fin.ext (by exact_mod_cast hmod.symm))
      rwa [← heq, ← hsum]
    rintro ⟨i, j⟩
    obtain ⟨i1, hi1⟩ := hres fun i ↦ c (i, j)
    change 𝓋[L] (S j) = _ ∧ _ at hi1
    refine (hterm j).trans ?_
    rw [AddValuation.map_mul, hPpow, hi1.1]
    exact add_le_add (nsmul_le_nsmul_right (hi1.2 i) e) le_rfl
  have hli : LinearIndependent K fun ij : Fin f × Fin e ↦ (b ij.1 : L) * P ^ (ij.2 : ℕ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ij
    by_contra h0
    obtain ⟨n, hn⟩ := exists_normalizedValuation_coe h0
    have h := (formula c (e * n + ij.2 + 1)).1 (by rw [hc, AddValuation.map_zero]; exact le_top) ij
    rw [hn, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul] at h
    omega
  set B' : Fin f × Fin e → 𝒪[L] := fun ij ↦ b ij.1 * toInt P (by rw [hP]; decide) ^ (ij.2 : ℕ)
    with hB'
  have hB'coe (ij) : (B' ij : L) = (b ij.1 : L) * P ^ (ij.2 : ℕ) := by
    simp [hB', toInt]
  -- every element of `𝒪[L]` is a combination of the `B' ij` modulo `P ^ e`
  have happrox (k : ℕ) (hk : k ≤ e) (y : L) (hy : (((e - k : ℕ) : ℤ) : WithTop ℤ) ≤ 𝓋[L] y) :
      ∃ a : Fin f × Fin e → 𝒪[K],
        ((e : ℤ) : WithTop ℤ) ≤ 𝓋[L] (y - ∑ ij, algebraMap K L (a ij) * (B' ij : L)) := by
    induction k generalizing y with
    | zero => exact ⟨0, by simpa using hy⟩
    | succ k ih =>
      set n := e - (k + 1) with hn
      have hPn : P ^ n ≠ 0 := pow_ne_zero _ hP0
      have hw : 0 ≤ 𝓋[L] (y / P ^ n) := by
        rw [← div_mul_cancel₀ y hPn, AddValuation.map_mul, hPpow] at hy
        exact WithTop.le_of_add_le_add_right WithTop.coe_ne_top (by rwa [zero_add])
      set w := toInt _ hw with hwdef
      choose t ht using fun i ↦ IsLocalRing.residue_surjective
        (bk.repr (IsLocalRing.residue 𝒪[L] w) i)
      have h1 : w - ∑ i, algebraMap 𝒪[K] 𝒪[L] (t i) * b i ∈ 𝓂[L] := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, map_sum]
        conv_lhs => rw [← bk.sum_repr (IsLocalRing.residue 𝒪[L] w)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, hb, ← ht, Algebra.smul_def]
        rfl
      rw [mem_maximalIdeal_iff_normalizedValuation] at h1
      have h2 : ((w - ∑ i, algebraMap 𝒪[K] 𝒪[L] (t i) * b i : 𝒪[L]) : L) =
          y / P ^ n - ∑ i, algebraMap K L (t i) * (b i : L) := by
        rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [h2] at h1
      set z := y - ∑ i, algebraMap K L (t i) * (b i : L) * P ^ n with hz
      have h3 : (((e - k : ℕ) : ℤ) : WithTop ℤ) ≤ 𝓋[L] z := by
        have : z = (y / P ^ n - ∑ i, algebraMap K L (t i) * (b i : L)) * P ^ n := by
          rw [hz, sub_mul, div_mul_cancel₀ _ hPn, Finset.sum_mul]
        rw [this, AddValuation.map_mul, hPpow, show e - k = 1 + n by omega, Nat.cast_add,
          WithTop.coe_add]
        exact add_le_add h1 le_rfl
      obtain ⟨a, ha⟩ := ih (by omega) z h3
      have hne : n < e := by omega
      refine ⟨fun ij ↦ a ij + if ij.2 = ⟨n, hne⟩ then t ij.1 else 0, ?_⟩
      have h4 : ∑ ij : Fin f × Fin e,
          algebraMap K L ((a ij + if ij.2 = ⟨n, hne⟩ then t ij.1 else 0 : 𝒪[K]) : K) *
            (B' ij : L) =
          (∑ ij, algebraMap K L (a ij) * (B' ij : L)) +
            ∑ i, algebraMap K L (t i) * (b i : L) * P ^ n := by
        simp only [Subring.coe_add, map_add, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single ⟨n, hne⟩]
        · rw [if_pos rfl, hB'coe, mul_assoc]
        · intro j _ hj
          simp [hj]
        · simp
      rw [h4]
      convert ha using 2
      rw [hz]
      ring
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer_integer K
  have hϖ0 : (ϖ : K) ≠ 0 := by
    intro h
    simp [h] at hϖ
  have hϖpow (n : ℕ) : 𝓋[L] (algebraMap K L ((ϖ : K) ^ n)) = (((e * n : ℕ) : ℤ) : WithTop ℤ) := by
    rw [hv, AddValuation.map_pow, hϖ, ← mul_nsmul', nsmul_one]
    rfl
  have hspanO (y : 𝒪[L]) : ∃ a : Fin f × Fin e → 𝒪[K],
      (y : L) = ∑ ij, algebraMap K L (a ij) * (B' ij : L) := by
    set g : (Fin f × Fin e → 𝒪[K]) →ₗ[𝒪[K]] 𝒪[L] := Fintype.linearCombination 𝒪[K] B' with hg
    have hgcoe (a) : (g a : L) = ∑ ij, algebraMap K L (a ij) * (B' ij : L) := by
      rw [hg, Fintype.linearCombination_apply, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [Algebra.smul_def]
      rfl
    have hsmul (n : ℕ) (z : 𝒪[L]) :
        z ∈ (𝓂[K] ^ n • ⊤ : Submodule 𝒪[K] 𝒪[L]) ↔
          (((e * n : ℕ) : ℤ) : WithTop ℤ) ≤ 𝓋[L] (z : L) := by
      rw [maximalIdeal_eq_span hϖ, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      have hcoe (w : 𝒪[L]) : ((ϖ ^ n • w : 𝒪[L]) : L) = algebraMap K L ((ϖ : K) ^ n) * w := by
        rw [Algebra.smul_def, ← SubmonoidClass.coe_pow]
        rfl
      constructor
      · rintro ⟨w, -, rfl⟩
        rw [hcoe, AddValuation.map_mul, hϖpow]
        exact le_add_of_nonneg_right (zero_le_normalizedValuation_coe _)
      · intro h
        have h0 : algebraMap K L ((ϖ : K) ^ n) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ hϖ0)
        have hw : 0 ≤ 𝓋[L] ((z : L) / algebraMap K L ((ϖ : K) ^ n)) := by
          rw [← div_mul_cancel₀ (z : L) h0, AddValuation.map_mul, hϖpow] at h
          exact WithTop.le_of_add_le_add_right WithTop.coe_ne_top (by rwa [zero_add])
        refine ⟨toInt _ hw, Submodule.mem_top, Subtype.ext ?_⟩
        rw [hcoe]
        exact mul_div_cancel₀ _ h0
    letI := IsTopologicalAddGroup.rightUniformSpace K
    haveI := isUniformAddGroup_of_addCommGroup (G := K)
    have : IsHausdorff 𝓂[K] 𝒪[L] := by
      refine ⟨fun z hz ↦ ?_⟩
      by_contra h0
      have h0' : (z : L) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
      obtain ⟨k, hk⟩ := exists_normalizedValuation_coe h0'
      have h := (hsmul (k.toNat + 1) z).1 (by simpa [SModEq.zero] using hz _)
      rw [hk, WithTop.coe_le_coe] at h
      have : k.toNat + 1 ≤ e * (k.toNat + 1) := Nat.le_mul_of_pos_left _ he
      omega
    have : IsPrecomplete 𝓂[K] (Fin f × Fin e → 𝒪[K]) := by
      refine ⟨fun s hs ↦ ?_⟩
      have hi (i : Fin f × Fin e) : ∃ l : 𝒪[K], ∀ n,
          s n i ≡ l [SMOD (𝓂[K] ^ n • ⊤ : Submodule 𝒪[K] 𝒪[K])] := by
        refine IsPrecomplete.prec inferInstance fun {m n} hmn ↦ ?_
        rw [SModEq.sub_mem]
        have h := Submodule.mem_map_of_mem (f := LinearMap.proj (R := 𝒪[K])
          (φ := fun _ : Fin f × Fin e ↦ 𝒪[K]) i) (SModEq.sub_mem.1 (hs hmn))
        rw [Submodule.map_smul''] at h
        exact Submodule.smul_mono le_rfl le_top h
      choose l hl using hi
      refine ⟨l, fun n ↦ ?_⟩
      rw [SModEq.sub_mem, ← Finset.univ_sum_single (s n - l)]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have h := Submodule.mem_map_of_mem (f := LinearMap.single 𝒪[K]
        (fun _ : Fin f × Fin e ↦ 𝒪[K]) i) (SModEq.sub_mem.1 (hl i n))
      rw [Submodule.map_smul''] at h
      exact Submodule.smul_mono le_rfl le_top h
    have hsurj : Function.Surjective g := by
      refine surjective_of_mkQ_comp_surjective (I := 𝓂[K]) fun q ↦ ?_
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨a, ha⟩ := happrox e le_rfl (z : L) (by
        rw [Nat.sub_self]
        exact zero_le_normalizedValuation_coe z)
      refine ⟨a, ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have h := (hsmul 1 (z - g a)).2 (by rwa [mul_one, AddSubgroupClass.coe_sub, hgcoe])
      rw [pow_one] at h
      rwa [← neg_mem_iff, neg_sub]
    obtain ⟨a, ha⟩ := hsurj y
    exact ⟨a, by rw [← ha, hgcoe]⟩
  have hspan : ⊤ ≤ Submodule.span K
      (Set.range fun ij : Fin f × Fin e ↦ (b ij.1 : L) * P ^ (ij.2 : ℕ)) := by
    intro y _
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 ≤ 𝓋[L] (algebraMap K L ((ϖ : K) ^ n) * y) := by
      by_cases hy : y = 0
      · exact ⟨0, by simp [hy]⟩
      obtain ⟨k, hk⟩ := exists_normalizedValuation_coe hy
      refine ⟨(-k).toNat, ?_⟩
      rw [AddValuation.map_mul, hϖpow, hk, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_le_coe]
      have : (-k).toNat ≤ e * (-k).toNat := Nat.le_mul_of_pos_left _ he
      omega
    obtain ⟨a, ha⟩ := hspanO (toInt _ hn)
    have h0 : algebraMap K L ((ϖ : K) ^ n) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ hϖ0)
    have : y = ∑ ij, ((a ij : K) / (ϖ : K) ^ n) • ((b ij.1 : L) * P ^ (ij.2 : ℕ)) := by
      refine mul_left_cancel₀ h0 (Eq.trans ha ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [hB'coe, Algebra.smul_def, ← mul_assoc (algebraMap K L ((ϖ : K) ^ n)), ← map_mul,
        mul_div_cancel₀ _ (pow_ne_zero _ hϖ0)]
    rw [this]
    exact Submodule.sum_mem _ fun ij _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)
  refine ⟨Module.Basis.mk hli hspan, fun ij ↦ by rw [Module.Basis.mk_apply], formula⟩

/-- **Adapted basis.** For a finite extension `L/K` of local fields, with `f` the residue degree,
there are a uniformizer `P` of `L`, lifts `b` of a residue basis, and a `K`-basis
`B (i, j) = b i * P ^ j` of `L` (`j < e(L/K)`) for which the valuation of `∑ c_{ij} B_{ij}` is the
minimum of `e · v_K(c_{ij}) + j`. -/
theorem exists_adaptedBasis_valuation :
    ∃ (f : ℕ) (P : L) (bk : Module.Basis (Fin f) 𝓀[K] 𝓀[L]) (b : Fin f → 𝒪[L])
      (B : Module.Basis (Fin f × Fin (ramificationIdx K L)) K L), 𝓋[L] P = 1 ∧
      (∀ i, IsLocalRing.residue 𝒪[L] (b i) = bk i) ∧
      (∀ ij, B ij = (b ij.1 : L) * P ^ (ij.2 : ℕ)) ∧
      ∀ (c : Fin f × Fin (ramificationIdx K L) → K) (m : ℤ),
        (m : WithTop ℤ) ≤ 𝓋[L] (∑ ij, c ij • B ij) ↔
          ∀ ij, (m : WithTop ℤ) ≤
            ramificationIdx K L • 𝓋[K] (c ij) + (((ij.2 : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨P, hP⟩ := exists_normalizedValuation_eq L 1
  set bk := Module.finBasis 𝓀[K] 𝓀[L] with hbk
  choose b hb using fun i ↦ IsLocalRing.residue_surjective (bk i)
  obtain ⟨B, hB, hf⟩ := exists_adaptedBasis (K := K) (show 𝓋[L] (P : L) = 1 from hP) bk b hb
  refine ⟨_, P, bk, b, B, hP, hb, hB, fun c m ↦ ?_⟩
  simp only [hB]
  exact hf c m

/-- The integers of `L` are integral over `𝒪[K]`, and conversely. -/
private theorem zero_le_iff_isIntegral (x : L) : 0 ≤ 𝓋[L] x ↔ IsIntegral 𝒪[K] x := by
  constructor
  · intro hx
    obtain ⟨f, P, bk, b, B, hP, hb, hB, hf⟩ := exists_adaptedBasis_valuation (K := K) (L := L)
    have he : 0 < ramificationIdx K L := (valuation_algebraMap_eq (L := L) (0 : K)).2
    let S : Subalgebra 𝒪[K] L :=
      { carrier := {y | 0 ≤ 𝓋[L] y}
        mul_mem' := fun {a c} ha hc ↦ by
          change 0 ≤ 𝓋[L] (a * c)
          rw [AddValuation.map_mul]
          exact add_nonneg ha hc
        add_mem' := fun ha hc ↦ (𝓋[L]).map_le_add ha hc
        algebraMap_mem' := fun r ↦ by
          change 0 ≤ 𝓋[L] (algebraMap K L (r : K))
          rw [(valuation_algebraMap_eq _).1]
          exact nsmul_nonneg (zero_le_normalizedValuation_coe r) _ }
    have hfg : (Subalgebra.toSubmodule S).FG := by
      have : Subalgebra.toSubmodule S = Submodule.span 𝒪[K] (Set.range B) := by
        apply le_antisymm
        · intro y hy
          have h := (hf (B.repr y) 0).1 (by rw [B.sum_repr]; exact hy)
          have hc (ij) : 0 ≤ 𝓋[K] (B.repr y ij) := by
            by_contra hlt
            rw [not_le] at hlt
            have h0 : B.repr y ij ≠ 0 := by
              intro h0
              rw [h0, AddValuation.map_zero] at hlt
              exact not_top_lt hlt
            obtain ⟨n, hn⟩ := exists_normalizedValuation_coe h0
            have h' := h ij
            rw [hn, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul] at h'
            rw [hn, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hlt
            have : (ij.2 : ℤ) < ramificationIdx K L := by exact_mod_cast ij.2.2
            nlinarith
          rw [← B.sum_repr y]
          refine Submodule.sum_mem _ fun ij _ ↦ ?_
          exact Submodule.smul_mem _ (toInt _ (hc ij)) (Submodule.subset_span ⟨ij, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨ij, rfl⟩
          change 0 ≤ 𝓋[L] (B ij)
          rw [hB, AddValuation.map_mul, AddValuation.map_pow, hP]
          exact add_nonneg (zero_le_normalizedValuation_coe _) (nsmul_nonneg (by decide) _)
      rw [this]
      exact Submodule.fg_span (Set.finite_range _)
    exact IsIntegral.of_mem_of_fg S hfg x hx
  · intro hx
    have : IsScalarTower 𝒪[K] 𝒪[L] L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := 𝒪[L]))
    rw [← hy]
    exact zero_le_normalizedValuation_coe y

/-- The matrix of multiplication by `x ∈ 𝔭_L^m` in an adapted basis: all principal products of its
entries lie in `𝔭_K^⌈k m / e⌉`. -/
private theorem exists_basis_prod :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (B : Module.Basis ι K L),
      ∀ (x : L) (m : ℤ), (m : WithTop ℤ) ≤ 𝓋[L] x → ∀ (σ : Equiv.Perm ι) (t : Finset ι),
        (∀ i, i ∉ t → σ i = i) →
          ((⌈((t.card * m : ℤ) : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) ≤
            𝓋[K] (∏ i ∈ t, Algebra.leftMulMatrix B x (σ i) i) := by
  obtain ⟨f, P, bk, b, B, hP, hb, hB, hf⟩ := exists_adaptedBasis_valuation (K := K) (L := L)
  refine ⟨_, inferInstance, inferInstance, B, fun x m hx σ t hσ ↦ ?_⟩
  have he : 0 < ramificationIdx K L := (valuation_algebraMap_eq (L := L) (0 : K)).2
  have hentry (i' i : Fin f × Fin (ramificationIdx K L)) :
      (((m + (i.2 : ℕ)) : ℤ) : WithTop ℤ) ≤
        ramificationIdx K L • 𝓋[K] (Algebra.leftMulMatrix B x i' i) +
          (((i'.2 : ℕ) : ℤ) : WithTop ℤ) := by
    refine (hf (B.repr (x * B i)) _).1 ?_ i' |>.trans (by rw [Algebra.leftMulMatrix_eq_repr_mul])
    rw [B.sum_repr, AddValuation.map_mul, hB, AddValuation.map_mul, AddValuation.map_pow, hP,
      nsmul_one, WithTop.coe_add]
    exact add_le_add hx (le_add_of_nonneg_left (zero_le_normalizedValuation_coe _))
  by_cases h0 : ∏ i ∈ t, Algebra.leftMulMatrix B x (σ i) i = 0
  · rw [h0, AddValuation.map_zero]
    exact le_top
  rw [Finset.prod_eq_zero_iff] at h0
  push Not at h0
  choose! n hn using fun i hi ↦ exists_normalizedValuation_coe (h0 i hi)
  have hprod : 𝓋[K] (∏ i ∈ t, Algebra.leftMulMatrix B x (σ i) i) =
      (((∑ i ∈ t, n i : ℤ)) : WithTop ℤ) := by
    have h (s : Finset (Fin f × Fin (ramificationIdx K L))) (hs : s ⊆ t) :
        𝓋[K] (∏ i ∈ s, Algebra.leftMulMatrix B x (σ i) i) =
          (((∑ i ∈ s, n i : ℤ)) : WithTop ℤ) := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, AddValuation.map_mul,
          hn a (hs (Finset.mem_cons_self _ _)),
          ih ((Finset.subset_cons ha).trans hs), WithTop.coe_add]
    exact h t subset_rfl
  rw [hprod, WithTop.coe_le_coe, Int.ceil_le, div_le_iff₀ (by exact_mod_cast he)]
  have hperm : ∑ i ∈ t, ((σ i).2 : ℕ) = ∑ i ∈ t, (i.2 : ℕ) := by
    refine Equiv.Perm.sum_comp σ t (fun i ↦ (i.2 : ℕ)) fun i hi ↦ ?_
    by_contra h
    exact hi (hσ i h)
  have hsum : ∑ i ∈ t, (m + (i.2 : ℕ)) ≤
      ∑ i ∈ t, ((ramificationIdx K L : ℤ) * n i + ((σ i).2 : ℕ)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have h := hentry (σ i) i
    rwa [hn i hi, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe,
      nsmul_eq_mul] at h
  have hperm' : ∑ i ∈ t, (((σ i).2 : ℕ) : ℤ) = ∑ i ∈ t, ((i.2 : ℕ) : ℤ) := by
    exact_mod_cast hperm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hperm', ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have : (t.card : ℤ) * m ≤ (∑ i ∈ t, n i) * (ramificationIdx K L : ℤ) := by linarith
  exact_mod_cast this

/-- `Tr_{L/K}(𝔭_L^m) ⊆ 𝔭_K^⌈m/e⌉`, `det` of multiplication by `1 + x` is `1 + Tr x` modulo
`𝔭_K^⌈2m/e⌉`, and it is `1` modulo `𝔭_K^⌈m/e⌉`; all for `x ∈ 𝔭_L^m`, `m ≥ 0`. -/
private theorem trace_norm_bounds {x : L} {m : ℤ} (hm : 0 ≤ m) (hx : (m : WithTop ℤ) ≤ 𝓋[L] x) :
    ((⌈(m : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) ≤ 𝓋[K] (Algebra.trace K L x) ∧
      ((⌈(2 * m : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) ≤
        𝓋[K] (Algebra.norm K (1 + x) - (1 + Algebra.trace K L x)) ∧
      ((⌈(m : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) ≤
        𝓋[K] (Algebra.norm K (1 + x) - 1) := by
  classical
  obtain ⟨ι, _, _, B, hB⟩ := exists_basis_prod (K := K) (L := L)
  set A := Algebra.leftMulMatrix B x with hA
  have he : (0 : ℚ) < ramificationIdx K L := by
    exact_mod_cast (valuation_algebraMap_eq (L := L) (0 : K)).2
  have hmono (k l : ℤ) (h : k ≤ l) :
      ((⌈((k * m : ℤ) : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) ≤
        ((⌈((l * m : ℤ) : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_le_coe]
    gcongr
  have hdiag (i : ι) :
      ((⌈(m : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) ≤ 𝓋[K] (A i i) := by
    simpa using hB x m hx 1 {i} (by simp)
  have htr : Algebra.trace K L x = ∑ i, A i i := by
    rw [Algebra.trace_eq_matrix_trace B]
    rfl
  have htrace :
      ((⌈(m : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) ≤ 𝓋[K] (Algebra.trace K L x) := by
    rw [htr]
    exact (𝓋[K]).map_le_sum fun i _ ↦ hdiag i
  set D : Finset ι → K := fun t ↦ ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
    ((∏ i ∈ t, A (σ i) i) * ∏ i ∈ Finset.univ \ t, (1 : Matrix ι ι K) (σ i) i) with hD
  have hnorm : Algebra.norm K (1 + x) = ∑ t ∈ Finset.univ.powerset, D t := by
    rw [Algebra.norm_eq_matrix_det B, map_add, map_one, add_comm, ← hA, Matrix.det_apply]
    simp only [Matrix.add_apply, Finset.prod_add, Finset.smul_sum, hD]
    rw [Finset.sum_comm]
  have hD0 : D ∅ = 1 := by
    rw [← Matrix.det_one (n := ι) (R := K), Matrix.det_apply]
    simp [hD]
  have hD1 (a : ι) : D {a} = A a a := by
    simp only [hD]
    rw [Finset.sum_eq_single 1]
    · rw [Equiv.Perm.sign_one, one_smul, Finset.prod_singleton, Finset.prod_eq_one, mul_one]
      · rfl
      · intro i _
        exact Matrix.one_apply_eq i
    · intro σ _ hσ
      obtain ⟨b, hb, hba⟩ : ∃ b, σ b ≠ b ∧ b ≠ a := by
        by_contra! h
        refine hσ (Equiv.ext fun b ↦ ?_)
        by_contra hb
        have hb' : σ (σ b) ≠ σ b := fun h' ↦ hb (σ.injective h')
        have h1 := h b hb
        have h2 := h (σ b) hb'
        exact hb (h2.trans h1.symm)
      rw [Finset.prod_eq_zero (f := fun j ↦ (1 : Matrix ι ι K) (σ j) j) (i := b)
        (by simpa using hba) (Matrix.one_apply_ne hb), mul_zero, smul_zero]
    · simp
  have hDt (t : Finset ι) (k : ℤ) (hk : k ≤ t.card) :
      ((⌈((k * m : ℤ) : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) ≤ 𝓋[K] (D t) := by
    refine (𝓋[K]).map_le_sum fun σ _ ↦ ?_
    have hsign (y : K) : 𝓋[K] (Equiv.Perm.sign σ • y) = 𝓋[K] y := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.smul_def]
    rw [hsign]
    by_cases hσ : ∀ i, i ∉ t → σ i = i
    · rw [Finset.prod_eq_one (s := Finset.univ \ t), mul_one]
      · exact (hmono _ _ hk).trans (hB x m hx σ t hσ)
      · intro i hi
        rw [hσ i (Finset.mem_sdiff.1 hi).2, Matrix.one_apply_eq]
    · push Not at hσ
      obtain ⟨i, hi, hσi⟩ := hσ
      rw [Finset.prod_eq_zero (f := fun j ↦ (1 : Matrix ι ι K) (σ j) j) (s := Finset.univ \ t)
        (i := i) (by simpa using hi) (Matrix.one_apply_ne hσi), mul_zero, AddValuation.map_zero]
      exact le_top
  have hsmall : (Finset.univ.powerset.filter fun t : Finset ι ↦ t.card < 2) =
      insert ∅ (Finset.univ.image fun a ↦ {a}) := by
    ext t
    simp only [Finset.powerset_univ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_image]
    rw [Nat.lt_succ_iff, Nat.le_one_iff_eq_zero_or_eq_one, Finset.card_eq_zero,
      Finset.card_eq_one]
    exact or_congr_right (exists_congr fun a ↦ eq_comm)
  refine ⟨htrace, ?_, ?_⟩
  · have h : Algebra.norm K (1 + x) - (1 + Algebra.trace K L x) =
        ∑ t ∈ Finset.univ.powerset.filter fun t : Finset ι ↦ ¬ t.card < 2, D t := by
      rw [hnorm, ← Finset.sum_filter_add_sum_filter_not Finset.univ.powerset
        (fun t : Finset ι ↦ t.card < 2), hsmall, Finset.sum_insert (by simp),
        Finset.sum_image Finset.singleton_injective.injOn, hD0, htr]
      simp only [hD1, add_sub_cancel_left]
    rw [h]
    refine (𝓋[K]).map_le_sum fun t ht ↦ ?_
    have := hDt t 2 (by
      have := (Finset.mem_filter.1 ht).2
      omega)
    simpa using this
  · have h : Algebra.norm K (1 + x) - 1 = ∑ t ∈ Finset.univ.powerset.erase ∅, D t := by
      rw [hnorm, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), hD0, add_sub_cancel_left]
    rw [h]
    refine (𝓋[K]).map_le_sum fun t ht ↦ ?_
    have := hDt t 1 (by
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 ht).1)
      omega)
    simpa using this

/-- In a tame extension there is an integer whose trace is a unit. -/
private theorem exists_trace_eq_unit (ht : IsTame K L) :
    ∃ a : L, 0 ≤ 𝓋[L] a ∧ 𝓋[K] (Algebra.trace K L a) = 0 := by
  classical
  obtain ⟨f, P, bk, b, B, hP, hb, hB, hf⟩ := exists_adaptedBasis_valuation (K := K) (L := L)
  have he : 0 < ramificationIdx K L := (valuation_algebraMap_eq (L := L) (0 : K)).2
  obtain ⟨abar, habar⟩ : ∃ y : 𝓀[L], Algebra.trace 𝓀[K] 𝓀[L] y ≠ 0 := by
    by_contra! h
    exact Algebra.trace_ne_zero 𝓀[K] 𝓀[L] (LinearMap.ext h)
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective abar
  refine ⟨a, zero_le_normalizedValuation_coe a, ?_⟩
  set M := Algebra.leftMulMatrix bk abar with hM
  choose τ hτ using fun i j ↦ IsLocalRing.residue_surjective (M i j)
  have hdiag (i : Fin f) (j : Fin (ramificationIdx K L)) :
      (1 : WithTop ℤ) ≤ 𝓋[K] (B.repr ((a : L) * B (i, j)) (i, j) - τ i i) := by
    set r : 𝒪[L] := a * b i - ∑ i', algebraMap 𝒪[K] 𝒪[L] (τ i' i) * b i' with hr
    have hr1 : r ∈ 𝓂[L] := by
      rw [← IsLocalRing.residue_eq_zero_iff, hr, map_sub, sub_eq_zero, map_mul, ha, hb, map_sum]
      refine (bk.sum_repr (abar * bk i)).symm.trans (Finset.sum_congr rfl fun i' _ ↦ ?_)
      rw [map_mul (IsLocalRing.residue 𝒪[L]), hb, ← Algebra.leftMulMatrix_eq_repr_mul, ← hM, ← hτ,
        Algebra.smul_def]
      rfl
    rw [mem_maximalIdeal_iff_normalizedValuation] at hr1
    have hr2 : (a : L) * B (i, j) =
        ∑ i', algebraMap K L (τ i' i) * B (i', j) + (r : L) * P ^ (j : ℕ) := by
      have : (r : L) = (a : L) * b i - ∑ i', algebraMap K L (τ i' i) * (b i' : L) := by
        rw [hr, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
        rfl
      simp only [hB, this, sub_mul, Finset.sum_mul, mul_assoc]
      ring
    have hsum : B.repr (∑ i', algebraMap K L (τ i' i) * B (i', j)) (i, j) = τ i i := by
      simp only [← Algebra.smul_def, map_sum, map_smul, B.repr_self, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        rw [Finsupp.single_eq_of_ne (by simpa using hi'.symm), mul_zero]
      · simp
    rw [hr2, map_add, Finsupp.add_apply, hsum, add_sub_cancel_left]
    set c := B.repr ((r : L) * P ^ (j : ℕ)) with hc
    have h := (hf c ((j : ℕ) + 1)).1 (by
      rw [hc, B.sum_repr, AddValuation.map_mul, AddValuation.map_pow, hP, nsmul_one, add_comm,
        WithTop.coe_add]
      exact add_le_add hr1 le_rfl) (i, j)
    by_cases h0 : c (i, j) = 0
    · rw [h0, AddValuation.map_zero]
      exact le_top
    obtain ⟨n, hn⟩ := exists_normalizedValuation_coe h0
    rw [hn, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul] at h
    rw [hn, ← WithTop.coe_one, WithTop.coe_le_coe]
    have h' : 0 < (ramificationIdx K L : ℤ) * n := by
      have h2 : ((i, j).2 : ℕ) = (j : ℕ) := rfl
      omega
    exact Int.add_one_le_of_lt (pos_of_mul_pos_right h' (by positivity))
  set t : 𝒪[K] := (ramificationIdx K L : 𝒪[K]) * ∑ i, τ i i with htdef
  have htv : 𝓋[K] (t : K) = 0 := by
    refine integer_isUnit_iff.1 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_)
    rw [htdef, map_mul, map_natCast, map_sum]
    refine mul_ne_zero (fun h ↦ ht ((ringChar.spec _ _).1 h)) ?_
    have : ∑ i, IsLocalRing.residue 𝒪[K] (τ i i) = Algebra.trace 𝓀[K] 𝓀[L] abar := by
      rw [Algebra.trace_eq_matrix_trace bk, ← hM]
      exact Finset.sum_congr rfl fun i _ ↦ hτ i i
    rwa [this]
  have hsub : (1 : WithTop ℤ) ≤ 𝓋[K] (Algebra.trace K L a - t) := by
    have : Algebra.trace K L a - t =
        ∑ ij : Fin f × Fin (ramificationIdx K L),
          (B.repr ((a : L) * B ij) ij - τ ij.1 ij.1) := by
      rw [Finset.sum_sub_distrib, Algebra.trace_eq_matrix_trace B, htdef]
      congr 1
      · exact Finset.sum_congr rfl fun ij _ ↦ Algebra.leftMulMatrix_eq_repr_mul _ _ _ _
      · rw [Fintype.sum_prod_type]
        simp [Finset.mul_sum]
    rw [this]
    exact (𝓋[K]).map_le_sum fun ij _ ↦ hdiag ij.1 ij.2
  have hlt : 𝓋[K] (t : K) < 𝓋[K] (Algebra.trace K L a - t) := by
    rw [htv]
    exact lt_of_lt_of_le (by decide) hsub
  have h := (𝓋[K]).map_add_eq_of_lt_left hlt
  rwa [add_sub_cancel, htv] at h

end Basis

/-- Every finite extension of a local field is a local field, for a valuation that extends the given
one. -/
theorem exists_isNonarchimedeanLocalField (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    ∃ (_ : ValuativeRel L) (_ : TopologicalSpace L),
      IsNonarchimedeanLocalField L ∧ ValuativeExtension K L := by
  -- `K` is a complete nontrivially normed field; give `L` the spectral norm
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NontriviallyNormedField K := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  letI := spectralNorm.nontriviallyNormedField K L
  letI := spectralNorm.normedAlgebra K L
  have : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  set w : Valuation L NNReal := NormedField.valuation with hw
  letI := ValuativeRel.ofValuation w
  have : w.Compatible := Valuation.Compatible.ofValuation w
  have hequiv := ValuativeRel.isEquiv w (valuation L)
  have hlt (x y : L) : valuation L x < valuation L y ↔ ‖x‖ < ‖y‖ := by
    rw [← hequiv.lt_iff_lt]
    exact Iff.rfl
  have htop : IsValuativeTopology L := by
    refine IsValuativeTopology.of_zero fun s ↦ ?_
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, h⟩
      obtain ⟨z, hz, hzε⟩ := NormedField.exists_norm_lt L hε
      have hz0 : valuation L z ≠ 0 := by simpa [norm_pos_iff] using hz
      refine ⟨Units.mk0 _ hz0, fun y hy ↦ h ?_⟩
      rw [mem_ball_zero_iff]
      exact ((hlt y z).1 hy).trans hzε
    · rintro ⟨γ, h⟩
      obtain ⟨z, hz⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero L)
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [map_zero] at hz
        exact γ.ne_zero hz.symm
      refine ⟨‖z‖, norm_pos_iff.2 hz0, fun y hy ↦ h ?_⟩
      rw [mem_ball_zero_iff, ← hlt, hz] at hy
      exact hy
  have : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have : ProperSpace L := FiniteDimensional.proper K L
  have hext : ValuativeExtension K L := by
    refine ⟨@fun x y ↦ ?_⟩
    rw [Valuation.Compatible.vle_iff_le (v := w),
      Valuation.Compatible.vle_iff_le (v := valuation K)]
    change ‖algebraMap K L x‖ ≤ ‖algebraMap K L y‖ ↔ _
    rw [norm_algebraMap', norm_algebraMap', Valued.toNormedField.norm_le_iff]
    rfl
  have : ValuativeRel.IsNontrivial L := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm L
    refine ⟨⟨valuation L x, ?_, ?_⟩⟩
    · rw [Ne, map_eq_zero]
      rintro rfl
      simp at hx
      linarith
    · intro h
      rw [← map_one (valuation L)] at h
      have h1 : ¬ ‖x‖ < ‖(1 : L)‖ := by rw [norm_one, not_lt]; exact hx.le
      have h2 : ¬ ‖(1 : L)‖ < ‖x‖ := by rw [← hlt, ← h]; exact lt_irrefl _
      exact h2 (by rwa [norm_one])
  exact ⟨inferInstance, inferInstance, { }, hext⟩

variable [FiniteDimensional K L]

theorem ramificationIdx_pos : 0 < ramificationIdx K L :=
  (valuation_algebraMap_eq (0 : K)).2

variable {K} in
/-- `v_L(x) = e(L/K) v_K(x)` for `x ∈ K`. -/
theorem normalizedValuation_algebraMap (x : K) :
    𝓋[L] (algebraMap K L x) = ramificationIdx K L • 𝓋[K] x :=
  (valuation_algebraMap_eq x).1

/-- `[L : K] = e(L/K) f(L/K)`, where `q_L = q_K^f`. -/
theorem exists_card_residueField_eq_pow :
    ∃ f : ℕ, Nat.card 𝓀[L] = Nat.card 𝓀[K] ^ f ∧
      ramificationIdx K L * f = Module.finrank K L := by
  obtain ⟨f, P, bk, b, B, -⟩ := exists_adaptedBasis_valuation (K := K) (L := L)
  refine ⟨f, ?_, ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := 𝓀[K]), Module.finrank_eq_card_basis bk,
      Fintype.card_fin]
  · rw [Module.finrank_eq_card_basis B, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_comm]

variable {K L} in
/-- A `K`-automorphism of `L` preserves the valuation. -/
theorem normalizedValuation_algEquiv (g : L ≃ₐ[K] L) (x : L) : 𝓋[L] (g x) = 𝓋[L] x := by
  have h (g : L ≃ₐ[K] L) (y : L) (hy : 0 ≤ 𝓋[L] y) : 0 ≤ 𝓋[L] (g y) := by
    rw [zero_le_iff_isIntegral (K := K)] at hy ⊢
    exact hy.map (g.toAlgHom.restrictScalars 𝒪[K])
  have hw : (𝓋[L]).comap (g : L →+* L) = 𝓋[L] := by
    refine eq_normalizedValuation (fun y ↦ ?_) ?_
    · rw [← zero_le_normalizedValuation_iff]
      exact ⟨fun hy ↦ by simpa using h g.symm _ hy, fun hy ↦ h g y hy⟩
    · obtain ⟨P, hP⟩ := exists_normalizedValuation_eq L 1
      refine ⟨g.symm P, ?_⟩
      change 𝓋[L] (g (g.symm (P : L))) = 1
      rwa [g.apply_symm_apply]
  exact DFunLike.congr_fun hw x

/-- `U_K^m ⊆ U_L^{e m}`. -/
theorem map_algebraMap_unitFiltration_le (m : ℕ) :
    (𝒰[K] m).map (Units.map (algebraMap K L : K →* L)) ≤ 𝒰[L] (ramificationIdx K L * m) := by
  rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · change 𝓋[L] (algebraMap K L u) = 0
    rw [normalizedValuation_algebraMap, hu, nsmul_zero]
  · change _ ≤ 𝓋[L] (algebraMap K L u - 1)
    rw [← map_one (algebraMap K L), ← map_sub, normalizedValuation_algebraMap, Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (nsmul_le_nsmul_right hu' _)
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]

/-! ### Traces and norms -/

variable {K L} in
/-- **Traces in tame extensions** (Serre, *Local fields*, III §3, Proposition 7 and §6,
Proposition 13): `Tr_{L/K}(𝔭_L^m) = 𝔭_K^⌈m/e⌉` for every `m ∈ ℤ`. -/
theorem IsTame.map_trace_primeZPow (h : IsTame K L) (m : ℤ) :
    (𝔭[L] m).map (Algebra.trace K L).toAddMonoidHom =
      𝔭[K] ⌈(m : ℚ) / ramificationIdx K L⌉ := by
  have he : (0 : ℚ) < ramificationIdx K L := by exact_mod_cast ramificationIdx_pos K L
  obtain ⟨a, ha, htr⟩ := exists_trace_eq_unit h
  have htr0 : Algebra.trace K L a ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at htr
    exact absurd htr (by decide)
  obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq K 1
  have hϖ0 : algebraMap K L ϖ ≠ 0 := (map_ne_zero _).2 ϖ.ne_zero
  ext y
  simp only [AddSubgroup.mem_map, mem_primeZPow, LinearMap.toAddMonoidHom_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    -- reduce to `x ∈ 𝔭_L^m` with `m ≥ 0` by multiplying by a power of a uniformizer of `K`
    set k : ℕ := (-m).toNat with hk
    have hm : 0 ≤ m + ramificationIdx K L * k := by
      have : (-m).toNat ≤ ramificationIdx K L * (-m).toNat :=
        Nat.le_mul_of_pos_left _ (ramificationIdx_pos K L)
      have h1 : ((-m).toNat : ℤ) ≤ (ramificationIdx K L : ℤ) * (k : ℤ) := by
        exact_mod_cast this
      have h2 := Int.self_le_toNat (-m)
      linarith
    have hpow : 𝓋[K] ((ϖ : K) ^ k) = ((k : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_pow, hϖ, WithTop.coe_one, nsmul_one]
      rfl
    have h1 := (trace_norm_bounds (K := K) (x := algebraMap K L ((ϖ : K) ^ k) * x) hm (by
      rw [AddValuation.map_mul, normalizedValuation_algebraMap, hpow, add_comm m,
        WithTop.coe_add, ← WithTop.coe_nsmul, nsmul_eq_mul]
      exact add_le_add le_rfl hx)).1
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, AddValuation.map_mul, hpow] at h1
    have h2 : ⌈((m + ramificationIdx K L * k : ℤ) : ℚ) / ramificationIdx K L⌉ =
        (k : ℤ) + ⌈(m : ℚ) / ramificationIdx K L⌉ := by
      rw [← Int.ceil_intCast_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [h2, WithTop.coe_add] at h1
    exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).1 h1
  · intro hy
    refine ⟨algebraMap K L (y / Algebra.trace K L a) * a, ?_, ?_⟩
    · rw [AddValuation.map_mul, normalizedValuation_algebraMap]
      refine le_trans ?_ (le_add_of_nonneg_right ha)
      have hy' : ((⌈(m : ℚ) / ramificationIdx K L⌉ : ℤ) : WithTop ℤ) ≤
          𝓋[K] (y / Algebra.trace K L a) := by
        have : y = y / Algebra.trace K L a * Algebra.trace K L a := by field_simp
        rwa [this, AddValuation.map_mul, htr, add_zero] at hy
      refine le_trans ?_ (nsmul_le_nsmul_right hy' _)
      rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
      have h1 := Int.le_ceil ((m : ℚ) / ramificationIdx K L)
      rw [div_le_iff₀ he, mul_comm] at h1
      exact_mod_cast h1
    · rw [← Algebra.smul_def, map_smul, smul_eq_mul, div_mul_cancel₀ _ htr0]

variable {L} in
/-- `Tr_{L/K}(𝔭_L^m) ⊆ 𝔭_K^⌈m/e⌉` for `m ≥ 0`; tameness is not needed. -/
theorem trace_mem_primeZPow {m : ℕ} {x : L} (hx : x ∈ 𝔭[L] m) :
    Algebra.trace K L x ∈ 𝔭[K] ⌈(m : ℚ) / ramificationIdx K L⌉ := by
  have h := (trace_norm_bounds (K := K) (x := x) (m := m) (Int.natCast_nonneg m) hx).1
  push_cast at h ⊢
  exact h

variable {L} in
/-- `Nm_{L/K}(1 + x) ∈ (1 + Tr_{L/K} x) U_K^⌈2m/e⌉` for `x ∈ 𝔭_L^m`, `m ≥ 1`. -/
theorem exists_norm_one_add_eq {m : ℕ} (hm : 1 ≤ m) {x : L} (hx : x ∈ 𝔭[L] m) :
    ∃ u ∈ 𝒰[K] ⌈(2 * m : ℚ) / ramificationIdx K L⌉₊,
      Algebra.norm K (1 + x) = (1 + Algebra.trace K L x) * (u : K) := by
  have he : (0 : ℚ) < ramificationIdx K L := by exact_mod_cast ramificationIdx_pos K L
  obtain ⟨htr, hR, -⟩ := trace_norm_bounds (K := K) (x := x) (m := m) (Int.natCast_nonneg m) hx
  push_cast at htr hR
  have h1 : 0 < ⌈(m : ℚ) / ramificationIdx K L⌉ :=
    Int.ceil_pos.2 (div_pos (by exact_mod_cast hm) he)
  have h2 : 0 < ⌈(2 * m : ℚ) / ramificationIdx K L⌉₊ :=
    Nat.ceil_pos.2 (div_pos (by positivity) he)
  have htr1 : (1 : WithTop ℤ) ≤ 𝓋[K] (Algebra.trace K L x) :=
    le_trans (by exact_mod_cast h1) htr
  have hv : 𝓋[K] (1 + Algebra.trace K L x) = 0 := by
    have hlt : 𝓋[K] (1 : K) < 𝓋[K] (Algebra.trace K L x) := by
      rw [AddValuation.map_one]
      exact lt_of_lt_of_le (by decide) htr1
    rw [(𝓋[K]).map_add_eq_of_lt_left hlt, AddValuation.map_one]
  have h0 : 1 + Algebra.trace K L x ≠ 0 := by
    intro h
    simp [h] at hv
  set R := Algebra.norm K (1 + x) - (1 + Algebra.trace K L x) with hRdef
  have hu : Algebra.norm K (1 + x) / (1 + Algebra.trace K L x) - 1 =
      R / (1 + Algebra.trace K L x) := by
    rw [hRdef, sub_div, div_self h0]
  have hRv : (((⌈(2 * m : ℚ) / ramificationIdx K L⌉₊ : ℕ) : ℤ) : WithTop ℤ) ≤
      𝓋[K] (R / (1 + Algebra.trace K L x)) := by
    rw [Int.natCast_ceil_eq_ceil (by positivity)]
    rw [div_eq_mul_inv R, AddValuation.map_mul, AddValuation.map_inv, hv, neg_zero, add_zero]
    exact hR
  have hne : Algebra.norm K (1 + x) / (1 + Algebra.trace K L x) ≠ 0 := by
    intro h
    rw [h, zero_sub] at hu
    rw [← hu, AddValuation.map_neg, AddValuation.map_one] at hRv
    exact absurd (by exact_mod_cast hRv : ⌈(2 * m : ℚ) / ramificationIdx K L⌉₊ ≤ 0)
      (not_le.2 h2)
  refine ⟨Units.mk0 _ hne, ?_, ?_⟩
  · rw [mem_unitFiltration_of_pos h2, Units.val_mk0, hu]
    exact hRv
  · rw [Units.val_mk0, mul_div_cancel₀ _ h0]

/-- `Nm_{L/K}(U_L^m) ⊆ U_K^⌈m/e⌉`. -/
theorem map_norm_unitFiltration_le (m : ℕ) :
    (𝒰[L] m).map (Units.map (Algebra.norm K)) ≤ 𝒰[K] ⌈(m : ℚ) / ramificationIdx K L⌉₊ := by
  -- the norm of an integer is an integer
  have hint (y : L) (hy : 0 ≤ 𝓋[L] y) : 0 ≤ 𝓋[K] (Algebra.norm K y) := by
    have h := (trace_norm_bounds (K := K) (x := y - 1) (m := 0) le_rfl
      ((𝓋[L]).map_le_sub hy (by simp))).2.2
    rw [add_sub_cancel] at h
    simp only [Int.cast_zero, zero_div, Int.ceil_zero, WithTop.coe_zero] at h
    have := (𝓋[K]).map_le_add h (show 0 ≤ 𝓋[K] (1 : K) by simp)
    rwa [sub_add_cancel] at this
  rintro _ ⟨u, hu, rfl⟩
  have hu0 : 𝓋[L] (u : L) = 0 := hu.1
  have hN0 : 𝓋[K] (Algebra.norm K (u : L)) = 0 := by
    have hinv : 0 ≤ 𝓋[L] (u : L)⁻¹ := by rw [AddValuation.map_inv, hu0, neg_zero]
    have h1 := hint _ hu0.ge
    have h2 := hint _ hinv
    have h3 : 𝓋[K] (Algebra.norm K (u : L)) + 𝓋[K] (Algebra.norm K (u : L)⁻¹) = 0 := by
      rw [← AddValuation.map_mul, ← map_mul, mul_inv_cancel₀ u.ne_zero, map_one,
        AddValuation.map_one]
    exact le_antisymm (h3 ▸ le_add_of_nonneg_right h2) h1
  refine ⟨hN0, ?_⟩
  change _ ≤ 𝓋[K] (Algebra.norm K (u : L) - 1)
  have h := (trace_norm_bounds (K := K) (x := (u : L) - 1) (m := m) (Int.natCast_nonneg m) hu.2).2.2
  rw [add_sub_cancel] at h
  rw [Int.natCast_ceil_eq_ceil (by positivity)]
  push_cast at h ⊢
  exact h

/-! ### Towers and composita -/

variable (M : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra L M] [ValuativeExtension L M] [FiniteDimensional L M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M] [IsScalarTower K L M]

/-- `e(M/K) = e(L/K) e(M/L)`. -/
theorem ramificationIdx_mul_ramificationIdx :
    ramificationIdx K L * ramificationIdx L M = ramificationIdx K M := by
  obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq K 1
  have h := normalizedValuation_algebraMap (K := L) M (algebraMap K L ϖ)
  rw [← IsScalarTower.algebraMap_apply, normalizedValuation_algebraMap (K := K) M ϖ,
    normalizedValuation_algebraMap (K := K) L ϖ, hϖ, ← mul_nsmul', ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, WithTop.coe_inj] at h
  have h' : (ramificationIdx K L : ℤ) * ramificationIdx L M = ramificationIdx K M := by
    simpa [mul_comm] using h.symm
  exact_mod_cast h'

/-- `M/K` is tame if and only if `L/K` and `M/L` are tame. -/
theorem isTame_iff_of_tower : IsTame K M ↔ IsTame K L ∧ IsTame L M := by
  have hchar : ringChar 𝓀[L] = ringChar 𝓀[K] := (Algebra.ringChar_eq 𝓀[K] 𝓀[L]).symm
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  rw [IsTame, IsTame, IsTame, hchar, ← ramificationIdx_mul_ramificationIdx K L M, hp.dvd_mul,
    not_or]

section Compositum

private theorem valuativeExtension_trans (K L M : Type*) [Field K] [ValuativeRel K] [Field L]
    [ValuativeRel L] [Field M] [ValuativeRel M] [Algebra K L] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [ValuativeExtension K L] [ValuativeExtension L M] :
    ValuativeExtension K M :=
  ⟨@fun a b ↦ by
    rw [IsScalarTower.algebraMap_apply K L M a, IsScalarTower.algebraMap_apply K L M b,
      ValuativeExtension.vle_iff_vle, ValuativeExtension.vle_iff_vle]⟩

private theorem addValuation_le_iff_div {G : Type*} [Field G] (v : AddValuation G (WithTop ℤ))
    {x y : G} (hx : x ≠ 0) : v x ≤ v y ↔ 0 ≤ v (y / x) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 hx)
  conv_lhs => rw [← div_mul_cancel₀ y hx, v.map_mul, ← hn]
  constructor
  · intro h
    exact WithTop.le_of_add_le_add_right WithTop.coe_ne_top (by rwa [zero_add])
  · exact le_add_of_nonneg_left

/-- An embedding over `K` of finite extensions of `K` is automatically compatible with the
valuations. -/
private theorem valuativeExtension_of_tower (K E F : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra K E] [ValuativeExtension K E]
    [FiniteDimensional K E] [Algebra K F] [ValuativeExtension K F] [FiniteDimensional K F]
    [Algebra E F] [IsScalarTower K E F] : ValuativeExtension E F := by
  have h (x : E) : 0 ≤ 𝓋[F] (algebraMap E F x) ↔ 0 ≤ 𝓋[E] x := by
    rw [zero_le_iff_isIntegral (K := K), zero_le_iff_isIntegral (K := K)]
    exact isIntegral_algHom_iff
      ((Algebra.ofId E F).restrictScalars K |>.restrictScalars 𝒪[K]) (algebraMap E F).injective
  have hle (a b : E) : 𝓋[F] (algebraMap E F a) ≤ 𝓋[F] (algebraMap E F b) ↔
      𝓋[E] a ≤ 𝓋[E] b := by
    by_cases ha : a = 0
    · simp only [ha, map_zero (algebraMap E F), AddValuation.map_zero, top_le_iff,
        AddValuation.top_iff, map_eq_zero]
    rw [addValuation_le_iff_div _ ((map_ne_zero _).2 ha), ← map_div₀, h,
      ← addValuation_le_iff_div _ ha]
  refine ⟨@fun a b ↦ ?_⟩
  rw [Valuation.Compatible.vle_iff_le (v := valuation F),
    Valuation.Compatible.vle_iff_le (v := valuation E), ← normalizedValuation_le_iff,
    ← normalizedValuation_le_iff, hle]

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem natCast_ne_zero_of_not_dvd {n : ℕ} (hn : ¬ ringChar 𝓀[F] ∣ n) : (n : F) ≠ 0 := by
  intro h
  refine hn ((ringChar.spec _ _).1 ?_)
  have : (n : 𝒪[F]) = 0 := Subtype.ext (by simpa using h)
  rw [← map_natCast (IsLocalRing.residue 𝒪[F]), this, map_zero]

/-- Every element of `U_F^1` is an `n`-th power if `p ∤ n` (Hensel's lemma). -/
private theorem exists_pow_eq_of_mem_unitFiltration {n : ℕ} (hn : ¬ ringChar 𝓀[F] ∣ n) (u : Fˣ)
    (hu : u ∈ 𝒰[F] 1) : ∃ s : F, 𝓋[F] s = 0 ∧ s ^ n = u := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero _)
  set a : 𝒪[F] := toInt (u : F) (by rw [hu.1]) with ha
  have hres : IsLocalRing.residue 𝒪[F] a = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[F]), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_normalizedValuation]
    exact hu.2
  have h1 : (Polynomial.X ^ n - Polynomial.C a : Polynomial 𝒪[F]).eval 1 ∈ 𝓂[F] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [hres]
  have h2 : IsUnit (Ideal.Quotient.mk 𝓂[F]
      ((Polynomial.X ^ n - Polynomial.C a : Polynomial 𝒪[F]).derivative.eval 1)) := by
    change IsUnit (IsLocalRing.residue 𝒪[F] _)
    rw [isUnit_iff_ne_zero]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, map_natCast, Polynomial.eval_natCast]
    exact fun h ↦ hn ((ringChar.spec _ _).1 h)
  obtain ⟨s, hs, hs1⟩ := HenselianRing.is_henselian (I := 𝓂[F]) _
    (Polynomial.monic_X_pow_sub_C a hn0) 1 h1 h2
  have hs' : s ^ n = a := by simpa [sub_eq_zero] using hs
  refine ⟨s, ?_, by simpa [ha, toInt] using congr_arg Subtype.val hs'⟩
  rw [mem_maximalIdeal_iff_normalizedValuation, AddSubgroupClass.coe_sub,
    OneMemClass.coe_one] at hs1
  have hlt : 𝓋[F] (1 : F) < 𝓋[F] ((s : F) - 1) := by
    rw [AddValuation.map_one]
    exact lt_of_lt_of_le (by decide) hs1
  rw [(𝓋[F]).map_eq_of_lt_sub hlt, AddValuation.map_one]

/-- Adjoining roots of unity of order prime to `p` is unramified. -/
private theorem ramificationIdx_eq_one_of_cyclotomic {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [FiniteDimensional F E] {N : ℕ} [NeZero N] (hN : ¬ ringChar 𝓀[F] ∣ N)
    [IsCyclotomicExtension {N} F E] : ramificationIdx F E = 1 := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot F E (Set.mem_singleton N)
    (NeZero.ne N)
  have : IsGalois F E := IsCyclotomicExtension.isGalois {N} F E
  have hchar : ringChar 𝓀[E] = ringChar 𝓀[F] := (Algebra.ringChar_eq 𝓀[F] 𝓀[E]).symm
  have hζv : 𝓋[E] ζ = 0 := by
    have h : N • 𝓋[E] ζ = 0 := by
      rw [← AddValuation.map_pow, hζ.pow_eq_one, AddValuation.map_one]
    obtain ⟨k, hk⟩ := exists_normalizedValuation_coe (hζ.ne_zero (NeZero.ne N))
    rw [hk, ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_inj, smul_eq_zero] at h
    rw [hk, h.resolve_left (NeZero.ne _), WithTop.coe_zero]
  have hmem (σ : E ≃ₐ[F] E) (x : 𝒪[E]) : σ x ∈ 𝒪[E] := by
    rw [← zero_le_normalizedValuation_iff, normalizedValuation_algEquiv]
    exact zero_le_normalizedValuation_coe x
  let r (σ : E ≃ₐ[F] E) : 𝒪[E] →+* 𝒪[E] :=
    ((σ : E →+* E).comp 𝒪[E].subtype).codRestrict 𝒪[E] (hmem σ)
  have hloc (σ : E ≃ₐ[F] E) : IsLocalHom (r σ) := ⟨fun x hx ↦ by
    rw [integer_isUnit_iff] at hx ⊢
    rwa [show ((r σ x : 𝒪[E]) : E) = σ x from rfl, normalizedValuation_algEquiv] at hx⟩
  let ρ (σ : E ≃ₐ[F] E) : 𝓀[E] →ₐ[𝓀[F]] 𝓀[E] :=
    haveI := hloc σ
    { IsLocalRing.ResidueField.map (r σ) with
      commutes' := fun c ↦ by
        obtain ⟨d, rfl⟩ := IsLocalRing.residue_surjective c
        change IsLocalRing.residue 𝒪[E] (r σ (algebraMap 𝒪[F] 𝒪[E] d)) =
          IsLocalRing.residue 𝒪[E] (algebraMap 𝒪[F] 𝒪[E] d)
        congr 1
        exact Subtype.ext (σ.commutes (d : F)) }
  have hinj : Function.Injective ρ := by
    intro σ τ h
    set z : 𝒪[E] := toInt ζ hζv.ge with hz
    have hres : IsLocalRing.residue 𝒪[E] (r σ z) = IsLocalRing.residue 𝒪[E] (r τ z) :=
      DFunLike.congr_fun h (IsLocalRing.residue 𝒪[E] z)
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_iff_normalizedValuation, AddSubgroupClass.coe_sub] at hres
    change (1 : WithTop ℤ) ≤ 𝓋[E] (σ ζ - τ ζ) at hres
    have hτ0 : τ ζ ≠ 0 := (map_ne_zero τ).2 (hζ.ne_zero (NeZero.ne N))
    have hσ0 : σ ζ ≠ 0 := (map_ne_zero σ).2 (hζ.ne_zero (NeZero.ne N))
    set y : Eˣ := Units.mk0 (σ ζ / τ ζ) (div_ne_zero hσ0 hτ0) with hy
    have hy1 : y = 1 := by
      refine eq_one_of_pow_eq_one_of_mem_unitFiltration (hchar ▸ hN) (Units.ext ?_) ?_
      · rw [Units.val_pow_eq_pow_val, hy, Units.val_mk0, div_pow, ← map_pow, ← map_pow,
          hζ.pow_eq_one, map_one, map_one, div_one, Units.val_one]
      · rw [mem_unitFiltration_of_pos one_pos, hy, Units.val_mk0, div_sub_one hτ0,
          div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, normalizedValuation_algEquiv,
          hζv, neg_zero, add_zero]
        exact hres
    have h' : σ ζ = τ ζ := (div_eq_one_iff_eq hτ0).1 (congr_arg Units.val hy1)
    have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := F) (B := E) hζ
    have h2 : (σ : E →ₐ[F] E) = τ := AlgHom.ext_of_adjoin_eq_top htop (by simpa using h')
    exact AlgEquiv.ext fun y ↦ DFunLike.congr_fun h2 y
  have hcard := Nat.card_le_card_of_injective ρ hinj
  rw [IsGalois.card_aut_eq_finrank] at hcard
  have hle : Nat.card (𝓀[E] →ₐ[𝓀[F]] 𝓀[E]) ≤ Module.finrank 𝓀[F] 𝓀[E] := by
    exact card_algHom_le_finrank 𝓀[F] 𝓀[E] 𝓀[E]
  obtain ⟨f, hf, hef⟩ := exists_card_residueField_eq_pow F E
  have hff : Module.finrank 𝓀[F] 𝓀[E] = f := by
    rw [Module.natCard_eq_pow_finrank (K := 𝓀[F])] at hf
    exact Nat.pow_right_injective Finite.one_lt_card hf
  have h1 : ramificationIdx F E * f ≤ 1 * f := by
    rw [hef, one_mul]
    exact hcard.trans (hle.trans hff.le)
  have hf0 : 0 < f := hff ▸ Module.finrank_pos
  have := ramificationIdx_pos F E
  have := Nat.le_of_mul_le_mul_right h1 hf0
  omega

/-- The degree of a Kummer extension `F(t)`, `t ^ n ∈ F`, divides `n`. -/
private theorem finrank_dvd_of_kummer {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) {t : E}
    {a : F} (ha : a ≠ 0) (ht : t ^ n = algebraMap F E a)
    (htop : IntermediateField.adjoin F {t} = ⊤) : Module.finrank F E ∣ n := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n), eq_comm, map_eq_zero] at ht
    exact ha ht
  have hsplit : Polynomial.IsSplittingField F E (Polynomial.X ^ n - Polynomial.C a) := by
    have hroot : t ∈ (Polynomial.X ^ n - Polynomial.C a).rootSet E := by
      rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero
        (NeZero.pos n) a)]
      simp [ht]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap F E).injective)
        ht
    · refine top_le_iff.1 (le_trans ?_ (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hroot)))
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic t), htop]
      exact le_rfl
  have hsep : (Polynomial.X ^ n - Polynomial.C a).Separable :=
    Polynomial.separable_X_pow_sub_C a (hζ.neZero' (R := F)).out ha
  have : IsGalois F E := IsGalois.of_separable_splitting_field hsep
  have hζE := hζ.map_of_injective (algebraMap F E).injective
  have hroot (σ : E ≃ₐ[F] E) : ∃ c : rootsOfUnity n F, σ t = algebraMap F E ((c : Fˣ) : F) * t := by
    have h : (σ t / t) ^ n = 1 := by
      rw [div_pow, ← map_pow, ht, σ.commutes, div_self ((map_ne_zero _).2 ha)]
    obtain ⟨i, -, hi⟩ := hζE.eq_pow_of_pow_eq_one h
    refine ⟨rootsOfUnity.mkOfPowEq (ζ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
      one_pow]), ?_⟩
    change σ t = algebraMap F E (ζ ^ i) * t
    rw [map_pow, hi, div_mul_cancel₀ _ ht0]
  choose c hc using hroot
  have hmul (σ τ : E ≃ₐ[F] E) : c (σ * τ) = c σ * c τ := by
    refine Subtype.ext (Units.ext ((algebraMap F E).injective (mul_right_cancel₀ ht0 ?_)))
    rw [← hc, AlgEquiv.mul_apply, hc τ, map_mul, σ.commutes, hc σ]
    simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
    ring
  let φ : (E ≃ₐ[F] E) →* rootsOfUnity n F := MonoidHom.mk' c hmul
  have hφ : Function.Injective φ := by
    intro σ τ h
    have h' : σ t = τ t := by
      rw [hc σ, hc τ, show c σ = c τ from h]
    have : Algebra.adjoin F {t} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic t), htop]
      rfl
    have h2 : (σ : E →ₐ[F] E) = τ := AlgHom.ext_of_adjoin_eq_top this (by simpa using h')
    exact AlgEquiv.ext fun y ↦ DFunLike.congr_fun h2 y
  have hdvd := Subgroup.card_dvd_of_injective φ hφ
  rwa [IsGalois.card_aut_eq_finrank, hζ.card_rootsOfUnity] at hdvd

end Compositum

variable {K L M} in
/-- The compositum `M` of two tame extensions `L`, `L'` of `K` is tame over `K`. -/
theorem IsTame.of_sup_eq_top {L' : Type*} [Field L'] [ValuativeRel L'] [TopologicalSpace L']
    [IsNonarchimedeanLocalField L'] [Algebra K L'] [ValuativeExtension K L']
    [FiniteDimensional K L'] [Algebra L' M] [ValuativeExtension L' M] [FiniteDimensional L' M]
    [IsScalarTower K L' M] (h : IsTame K L) (h' : IsTame K L')
    (hM : (algebraMap L M).fieldRange ⊔ (algebraMap L' M).fieldRange = ⊤) : IsTame K M := by
  set e := ramificationIdx K L' with he
  set q := Nat.card 𝓀[L'] with hq
  have hq1 : 1 < q := Finite.one_lt_card
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hcharL' : ringChar 𝓀[L'] = ringChar 𝓀[K] := (Algebra.ringChar_eq 𝓀[K] 𝓀[L']).symm
  have hcharL : ringChar 𝓀[L] = ringChar 𝓀[K] := (Algebra.ringChar_eq 𝓀[K] 𝓀[L]).symm
  have hcharM : ringChar 𝓀[M] = ringChar 𝓀[K] := (Algebra.ringChar_eq 𝓀[K] 𝓀[M]).symm
  have hq0 : ¬ ringChar 𝓀[K] ∣ q - 1 := by
    rw [← hcharL', ← ringChar.spec, Nat.cast_sub hq1.le, Nat.cast_one, sub_eq_zero]
    intro h
    have : Fintype 𝓀[L'] := Fintype.ofFinite _
    rw [hq, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero] at h
    exact zero_ne_one h
  set N := e * (q - 1) with hNdef
  have hN : ¬ ringChar 𝓀[K] ∣ N := by
    rw [hNdef, hp.dvd_mul, not_or]
    exact ⟨h', hq0⟩
  have : NeZero N := ⟨fun h0 ↦ hN (h0 ▸ dvd_zero _)⟩
  have : NeZero e := ⟨fun h0 ↦ h' (show ringChar 𝓀[K] ∣ e from h0 ▸ dvd_zero _)⟩
  have : NeZero (N : M) := ⟨natCast_ne_zero_of_not_dvd (hcharM ▸ hN)⟩
  -- adjoin the `N`-th roots of unity to `M`
  let M' := CyclotomicField N M
  have : FiniteDimensional M M' := IsCyclotomicExtension.finiteDimensional {N} M M'
  obtain ⟨_, _, _, _⟩ := exists_isNonarchimedeanLocalField M M'
  have := valuativeExtension_trans K M M'
  have := valuativeExtension_trans L M M'
  have := valuativeExtension_trans L' M M'
  have : IsScalarTower K L M' := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K M M', IsScalarTower.algebraMap_apply K L M,
      ← IsScalarTower.algebraMap_apply L M M']
  have : IsScalarTower K L' M' := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K M M', IsScalarTower.algebraMap_apply K L' M,
      ← IsScalarTower.algebraMap_apply L' M M']
  have : FiniteDimensional K M' := FiniteDimensional.trans K M M'
  have : FiniteDimensional L M' := FiniteDimensional.trans L M M'
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot M M' (Set.mem_singleton N)
    (NeZero.ne N)
  -- the unramified extension `E = L(ζ)`
  let E := IntermediateField.adjoin L {ζ}
  have : IsCyclotomicExtension {N} L E := hζ.intermediateField_adjoin_isCyclotomicExtension L
  obtain ⟨_, _, _, _⟩ := exists_isNonarchimedeanLocalField L E
  have := valuativeExtension_trans K L E
  have : FiniteDimensional K E := FiniteDimensional.trans K L E
  have : IsScalarTower K E M' :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := valuativeExtension_of_tower K E M'
  have hunr : ramificationIdx L E = 1 :=
    ramificationIdx_eq_one_of_cyclotomic (N := N) (hcharL ▸ hN)
  -- the roots of unity of `M'` of order dividing `N` lie in `E`
  have hμ (x : M') (hx : x ^ N = 1) : x ∈ E := by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    exact pow_mem (IntermediateField.mem_adjoin_simple_self L ζ) i
  have hμ' (x : L') (hx : x ^ (q - 1) = 1) : algebraMap L' M' x ∈ E :=
    hμ _ (by
      have h1 : x ^ N = 1 := hNdef ▸ (pow_mul' x e (q - 1)).trans (by rw [hx, one_pow])
      rw [← map_pow, h1, map_one])
  -- a uniformizer `π` of `L'` with `π ^ e ∈ K(μ_{q-1})`
  obtain ⟨ϖ, hϖ⟩ := exists_normalizedValuation_eq K 1
  obtain ⟨P, hP⟩ := exists_normalizedValuation_eq L' 1
  set w : L'ˣ := Units.map (algebraMap K L' : K →* L') ϖ * (P ^ e)⁻¹ with hw
  have hwv : 𝓋[L'] (w : L') = 0 := by
    have hϖv : 𝓋[L'] (algebraMap K L' ϖ) = ((e : ℤ) : WithTop ℤ) := by
      rw [normalizedValuation_algebraMap, hϖ, WithTop.coe_one, nsmul_one]
      rfl
    have hPv : 𝓋[L'] ((P : L') ^ e) = ((e : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_pow, hP, WithTop.coe_one, nsmul_one]
      rfl
    rw [hw, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      AddValuation.map_mul, AddValuation.map_inv, hPv]
    change 𝓋[L'] (algebraMap K L' ϖ) + _ = 0
    rw [hϖv, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, add_neg_cancel,
      WithTop.coe_zero]
  obtain ⟨ξ, hξ⟩ := exists_rootsOfUnity_sub_mem w hwv
  have hξ1 : ((ξ : L'ˣ) : L') ^ (q - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ξ.2, Units.val_one]
  have hξv : 𝓋[L'] ((ξ : L'ˣ) : L') = 0 := by
    have h : (q - 1) • 𝓋[L'] ((ξ : L'ˣ) : L') = 0 := by
      rw [← AddValuation.map_pow, hξ1, AddValuation.map_one]
    obtain ⟨k, hk⟩ := exists_normalizedValuation_coe (ξ : L'ˣ).ne_zero
    rw [hk, ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_inj, smul_eq_zero] at h
    rw [hk, h.resolve_left (by omega), WithTop.coe_zero]
  have hu1 : (ξ : L'ˣ)⁻¹ * w ∈ 𝒰[L'] 1 := by
    rw [mem_unitFiltration_of_pos one_pos]
    have h : (((ξ : L'ˣ)⁻¹ * w : L'ˣ) : L') - 1 =
        (((ξ : L'ˣ)⁻¹ : L'ˣ) : L') * ((w : L') - (ξ : L'ˣ)) := by
      rw [mul_sub, Units.inv_mul, Units.val_mul]
    rw [h, AddValuation.map_mul, Units.val_inv_eq_inv_val, AddValuation.map_inv, hξv, neg_zero,
      zero_add]
    exact hξ
  obtain ⟨s, hsv, hs⟩ := exists_pow_eq_of_mem_unitFiltration (n := e)
    (by rw [hcharL']; exact h') _ hu1
  set π : L' := P * s with hπ
  have hπv : 𝓋[L'] π = 1 := by
    rw [hπ, AddValuation.map_mul, hP, hsv, add_zero, WithTop.coe_one]
  have hπe : π ^ e = algebraMap K L' ϖ / ((ξ : L'ˣ) : L') := by
    have hP0 : (P : L') ≠ 0 := P.ne_zero
    rw [hπ, mul_pow, hs, hw, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    change (P : L') ^ e * (_ * (algebraMap K L' ϖ * _)) = _
    field_simp
  set t : M' := algebraMap L' M' π with htdef
  -- `L'` is generated over `K` by `π` and roots of unity
  have hL' (x : L') : algebraMap L' M' x ∈ IntermediateField.adjoin E {t} := by
    set bk := Module.finBasis 𝓀[K] 𝓀[L'] with hbk
    have hlift (i) : ∃ b : 𝒪[L'], IsLocalRing.residue 𝒪[L'] b = bk i ∧ (b : L') ^ (q - 1) = 1 := by
      obtain ⟨z, hz⟩ := IsLocalRing.residue_surjective (bk i)
      have hzu : IsUnit z := by
        rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hz]
        exact bk.ne_zero i
      have hzv := integer_isUnit_iff.1 hzu
      have hz0 : (z : L') ≠ 0 := by
        intro h0
        simp [h0] at hzv
      obtain ⟨η, hη⟩ := exists_rootsOfUnity_sub_mem (Units.mk0 _ hz0) hzv
      have hη1 : ((η : L'ˣ) : L') ^ (q - 1) = 1 := by
        rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 η.2, Units.val_one]
      have hηv : 0 ≤ 𝓋[L'] ((η : L'ˣ) : L') := by
        have := (𝓋[L']).map_le_sub (x := (z : L')) (y := (z : L') - ((η : L'ˣ) : L')) hzv.ge
          (le_trans (by decide) hη)
        rwa [sub_sub_cancel] at this
      refine ⟨toInt _ hηv, ?_, hη1⟩
      rw [← hz, eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        mem_maximalIdeal_iff_normalizedValuation]
      exact hη
    choose b hb hb1 using hlift
    obtain ⟨B, hB, -⟩ := exists_adaptedBasis (K := K) hπv bk b hb
    rw [← B.sum_repr x, map_sum]
    refine sum_mem fun ij _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hB, map_mul, map_pow]
    refine mul_mem ?_ (mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self E t) _))
    · rw [← IsScalarTower.algebraMap_apply K L' M', IsScalarTower.algebraMap_apply K E M']
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin E {t})
        (⟨_, hμ' _ (hb1 ij.1)⟩ : E)
  have htop : IntermediateField.adjoin E {t} = ⊤ := by
    set F := IntermediateField.adjoin E {t} with hF
    have hEF (x : M') (hx : x ∈ E) : x ∈ F := F.algebraMap_mem (⟨x, hx⟩ : E)
    have hMF (x : M) : algebraMap M M' x ∈ F := by
      have h : (⊤ : Subfield M) ≤ F.toSubfield.comap (algebraMap M M') := by
        rw [← hM, sup_le_iff]
        constructor
        · rintro _ ⟨y, rfl⟩
          change algebraMap M M' (algebraMap L M y) ∈ F
          rw [← IsScalarTower.algebraMap_apply L M M']
          exact hEF _ (E.algebraMap_mem y)
        · rintro _ ⟨y, rfl⟩
          change algebraMap M M' (algebraMap L' M y) ∈ F
          rw [← IsScalarTower.algebraMap_apply L' M M']
          exact hL' y
      exact h (Subfield.mem_top x)
    refine eq_top_iff.2 fun x htriv ↦ ?_
    clear htriv
    have hx : x ∈ Algebra.adjoin M {b : M' | ∃ n ∈ ({N} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} :=
      ((IsCyclotomicExtension.iff_adjoin_eq_top {N} M M').1 inferInstance).2 ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨n, rfl, -, hy⟩ := hy
      exact hEF _ (hμ y hy)
    | algebraMap y => exact hMF y
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  -- the Kummer step
  have hdeg : Module.finrank E M' ∣ e := by
    have hNe : N = (q - 1) * e := by rw [hNdef, mul_comm]
    have hζe : IsPrimitiveRoot (ζ ^ (q - 1)) e := hζ.pow (NeZero.pos N) hNe
    have hmem : ζ ^ (q - 1) ∈ E := pow_mem (IntermediateField.mem_adjoin_simple_self L ζ) _
    have hζE : IsPrimitiveRoot (⟨_, hmem⟩ : E) e :=
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap E M') hζe (algebraMap E M').injective
    have hξE : algebraMap L' M' (ξ : L'ˣ) ∈ E := hμ' _ hξ1
    set a : E := algebraMap K E ϖ / ⟨_, hξE⟩ with ha
    have hξ0 : (⟨_, hξE⟩ : E) ≠ 0 := by
      rw [Ne, Subtype.ext_iff]
      exact (map_ne_zero _).2 (ξ : L'ˣ).ne_zero
    refine finrank_dvd_of_kummer hζE (t := t) (a := a)
      (div_ne_zero ((map_ne_zero _).2 ϖ.ne_zero) hξ0) ?_ htop
    rw [htdef, ← map_pow, hπe, ha, map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply K L' M',
      ← IsScalarTower.algebraMap_apply K E M']
    rfl
  have : FiniteDimensional E M' := FiniteDimensional.right L E M'
  have htame : IsTame L M' := by
    rw [IsTame, ← ramificationIdx_mul_ramificationIdx L E M', hunr, one_mul, hcharL]
    intro hdvd
    obtain ⟨f, -, hf⟩ := exists_card_residueField_eq_pow E M'
    exact h' ((hdvd.trans (Dvd.intro f hf)).trans hdeg)
  exact (isTame_iff_of_tower K L M).2 ⟨h, ((isTame_iff_of_tower L M M').1 htame).1⟩

end Extension

end LocalConstants
