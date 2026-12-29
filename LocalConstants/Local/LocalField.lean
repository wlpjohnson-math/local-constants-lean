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

/-- The ring of integers of `v_K` is Mathlib's `𝒪[K]`. -/
theorem zero_le_normalizedValuation_iff {x : K} : 0 ≤ 𝓋[K] x ↔ x ∈ 𝒪[K] := by
  sorry

/-- `x ∈ 𝓂_K^m` if and only if `v_K(x) ≥ m`. -/
theorem mem_maximalIdeal_pow_iff {x : 𝒪[K]} {m : ℕ} :
    x ∈ 𝓂[K] ^ m ↔ ((m : ℤ) : WithTop ℤ) ≤ 𝓋[K] (x : K) := by
  sorry

variable (K) in
/-- The normalized valuation takes every integer value; in particular uniformizers exist. -/
theorem exists_normalizedValuation_eq (m : ℤ) : ∃ x : Kˣ, 𝓋[K] (x : K) = m := by
  sorry

/-- The normalized valuation is the only `ℤ ∪ {∞}`-valued valuation with ring of integers `𝒪[K]`
that takes the value `1`. -/
theorem eq_normalizedValuation {w : AddValuation K (WithTop ℤ)} (hw : ∀ x, 0 ≤ w x ↔ x ∈ 𝒪[K])
    (h1 : ∃ x, w x = 1) : w = 𝓋[K] := by
  sorry

/-! ### Structure of the unit group -/

/-- `[U_K^m : U_K^n] = q_K^(n - m)` for `1 ≤ m ≤ n`. -/
theorem relIndex_unitFiltration {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (𝒰[K] n).relIndex (𝒰[K] m) = Nat.card 𝓀[K] ^ (n - m) := by
  sorry

/-- `[U_K : U_K^n] = (q_K - 1) q_K^(n - 1)` for `n ≥ 1`. -/
theorem relIndex_unitFiltration_zero {n : ℕ} (hn : 1 ≤ n) :
    (𝒰[K] n).relIndex (𝒰[K] 0) = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (n - 1) := by
  sorry

/-- `K^× = ϖ^ℤ × μ_{q-1}(K) × U_K^1` for a uniformizer `ϖ` of `K`. -/
theorem existsUnique_eq_zpow_mul_rootsOfUnity_mul {ϖ : Kˣ} (hϖ : 𝓋[K] (ϖ : K) = 1) (x : Kˣ) :
    ∃! y : ℤ × rootsOfUnity (Nat.card 𝓀[K] - 1) K × 𝒰[K] 1,
      x = ϖ ^ y.1 * (y.2.1 : Kˣ) * (y.2.2 : Kˣ) := by
  sorry

/-- Reduction is injective on roots of unity of order prime to `p`: such a root of unity in `U_K^1`
is `1`. -/
theorem eq_one_of_pow_eq_one_of_mem_unitFiltration {n : ℕ} (hn : ¬ ringChar 𝓀[K] ∣ n) {ζ : Kˣ}
    (hζ : ζ ^ n = 1) (hζ' : ζ ∈ 𝒰[K] 1) : ζ = 1 := by
  sorry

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

/-- Every finite extension of a local field is a local field, for a valuation that extends the given
one. -/
theorem exists_isNonarchimedeanLocalField (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    ∃ (_ : ValuativeRel L) (_ : TopologicalSpace L),
      IsNonarchimedeanLocalField L ∧ ValuativeExtension K L := by
  sorry

variable [FiniteDimensional K L]

theorem ramificationIdx_pos : 0 < ramificationIdx K L := by
  sorry

variable {K} in
/-- `v_L(x) = e(L/K) v_K(x)` for `x ∈ K`. -/
theorem normalizedValuation_algebraMap (x : K) :
    𝓋[L] (algebraMap K L x) = ramificationIdx K L • 𝓋[K] x := by
  sorry

/-- `[L : K] = e(L/K) f(L/K)`, where `q_L = q_K^f`. -/
theorem exists_card_residueField_eq_pow :
    ∃ f : ℕ, Nat.card 𝓀[L] = Nat.card 𝓀[K] ^ f ∧
      ramificationIdx K L * f = Module.finrank K L := by
  sorry

variable {K L} in
/-- A `K`-automorphism of `L` preserves the valuation. -/
theorem normalizedValuation_algEquiv (g : L ≃ₐ[K] L) (x : L) : 𝓋[L] (g x) = 𝓋[L] x := by
  sorry

/-- `U_K^m ⊆ U_L^{e m}`. -/
theorem map_algebraMap_unitFiltration_le (m : ℕ) :
    (𝒰[K] m).map (Units.map (algebraMap K L : K →* L)) ≤ 𝒰[L] (ramificationIdx K L * m) := by
  sorry

/-! ### Traces and norms -/

variable {K L} in
/-- **Traces in tame extensions** (Serre, *Local fields*, III §3, Proposition 7 and §6,
Proposition 13): `Tr_{L/K}(𝔭_L^m) = 𝔭_K^⌈m/e⌉` for every `m ∈ ℤ`. -/
theorem IsTame.map_trace_primeZPow (h : IsTame K L) (m : ℤ) :
    (𝔭[L] m).map (Algebra.trace K L).toAddMonoidHom =
      𝔭[K] ⌈(m : ℚ) / ramificationIdx K L⌉ := by
  sorry

variable {L} in
/-- `Nm_{L/K}(1 + x) ∈ (1 + Tr_{L/K} x) U_K^⌈2m/e⌉` for `x ∈ 𝔭_L^m`, `m ≥ 1`. -/
theorem exists_norm_one_add_eq {m : ℕ} (hm : 1 ≤ m) {x : L} (hx : x ∈ 𝔭[L] m) :
    ∃ u ∈ 𝒰[K] ⌈(2 * m : ℚ) / ramificationIdx K L⌉₊,
      Algebra.norm K (1 + x) = (1 + Algebra.trace K L x) * (u : K) := by
  sorry

/-- `Nm_{L/K}(U_L^m) ⊆ U_K^⌈m/e⌉`. -/
theorem map_norm_unitFiltration_le (m : ℕ) :
    (𝒰[L] m).map (Units.map (Algebra.norm K)) ≤ 𝒰[K] ⌈(m : ℚ) / ramificationIdx K L⌉₊ := by
  sorry

/-! ### Towers and composita -/

variable (M : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra L M] [ValuativeExtension L M] [FiniteDimensional L M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M] [IsScalarTower K L M]

/-- `e(M/K) = e(L/K) e(M/L)`. -/
theorem ramificationIdx_mul_ramificationIdx :
    ramificationIdx K L * ramificationIdx L M = ramificationIdx K M := by
  sorry

/-- `M/K` is tame if and only if `L/K` and `M/L` are tame. -/
theorem isTame_iff_of_tower : IsTame K M ↔ IsTame K L ∧ IsTame L M := by
  sorry

variable {K L M} in
/-- The compositum `M` of two tame extensions `L`, `L'` of `K` is tame over `K`. -/
theorem IsTame.of_sup_eq_top {L' : Type*} [Field L'] [ValuativeRel L'] [TopologicalSpace L']
    [IsNonarchimedeanLocalField L'] [Algebra K L'] [ValuativeExtension K L']
    [FiniteDimensional K L'] [Algebra L' M] [ValuativeExtension L' M] [FiniteDimensional L' M]
    [IsScalarTower K L' M] (h : IsTame K L) (h' : IsTame K L')
    (hM : (algebraMap L M).fieldRange ⊔ (algebraMap L' M).fieldRange = ⊤) : IsTame K M := by
  sorry

end Extension

end LocalConstants
