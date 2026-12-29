module

public import LocalConstants.Finite.GaussSum
public import LocalConstants.Local.LocalField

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

/-- Smooth characters are the continuous ones. -/
theorem isSmooth_iff_continuous {θ : Kˣ →* ℂˣ} : IsSmooth θ ↔ Continuous θ := by
  sorry

theorem IsSmooth.mul {θ η : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (hη : IsSmooth η) : IsSmooth (θ * η) := by
  sorry

theorem IsSmooth.inv {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) : IsSmooth θ⁻¹ := by
  sorry

/-- `a(θ) ≤ m` if and only if `θ` is trivial on `U_K^m`. -/
theorem conductorExponent_le_iff {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) {m : ℕ} :
    conductorExponent θ ≤ m ↔ ∀ u ∈ 𝒰[K] m, θ u = 1 := by
  sorry

theorem conductorExponent_inv (θ : Kˣ →* ℂˣ) : conductorExponent θ⁻¹ = conductorExponent θ := by
  sorry

theorem conductorExponent_mul_le {θ η : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (hη : IsSmooth η) :
    conductorExponent (θ * η) ≤ max (conductorExponent θ) (conductorExponent η) := by
  sorry

/-- `a(θη) = max(a(θ), a(η))` if `a(θ) ≠ a(η)`. -/
theorem conductorExponent_mul_of_ne {θ η : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (hη : IsSmooth η)
    (h : conductorExponent θ ≠ conductorExponent η) :
    conductorExponent (θ * η) = max (conductorExponent θ) (conductorExponent η) := by
  sorry

/-- A character of `K^×` is determined by its value on a uniformizer and its restrictions to
`μ_{q-1}(K)` and `U_K^1`, and these can be prescribed. -/
theorem existsUnique_character_extension {ϖ : Kˣ} (hϖ : 𝓋[K] (ϖ : K) = 1) (z : ℂˣ)
    (η : rootsOfUnity (Nat.card 𝓀[K] - 1) K →* ℂˣ) (χ : 𝒰[K] 1 →* ℂˣ) :
    ∃! θ : Kˣ →* ℂˣ, θ ϖ = z ∧ (∀ ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K, θ (ζ : Kˣ) = η ζ) ∧
      ∀ u : 𝒰[K] 1, θ (u : Kˣ) = χ u := by
  sorry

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

theorem HasLevel.level_eq {ψ : AddChar K ℂ} {l : ℤ} (h : HasLevel ψ l) : level ψ = l := by
  sorry

/-- The additive characters that have a level are the continuous nontrivial ones. -/
theorem exists_hasLevel_iff {ψ : AddChar K ℂ} : (∃ l, HasLevel ψ l) ↔ Continuous ψ ∧ ψ ≠ 1 := by
  sorry

variable (K) in
/-- Every local field has an additive character of level one. -/
theorem exists_hasLevel_one : ∃ ψ : AddChar K ℂ, HasLevel ψ 1 := by
  sorry

/-- If `ψ` has level `ℓ`, then `ψ(β ·)` has level `ℓ - v_K(β)`. -/
theorem HasLevel.mulShift {ψ : AddChar K ℂ} {l : ℤ} (h : HasLevel ψ l) {β : K} {m : ℤ}
    (hβ : 𝓋[K] β = m) : HasLevel (ψ.mulShift β) (l - m) := by
  sorry

/-! ### Leading elements -/

/-- `c` is a leading element of the character `θ` of `K^×` with respect to `ψ`:
`θ(1 + x) = ψ(c x)` for all `x ∈ 𝔭_K^⌈a/2⌉`, where `a = a(θ)`. The variable `u` is `1 + x`, and
`⌈a/2⌉` is `(a + 1) / 2` in `ℕ`. The notion is used for `a(θ) ≥ 2`, which the theorems assume. -/
def IsLeadingElement (ψ : AddChar K ℂ) (θ : Kˣ →* ℂˣ) (c : K) : Prop :=
  ∀ u ∈ 𝒰[K] ((conductorExponent θ + 1) / 2), (θ u : ℂ) = ψ (c * ((u : K) - 1))

section LeadingElement

variable {ψ : AddChar K ℂ} {l : ℤ} {θ : Kˣ →* ℂˣ}

/-- Leading elements exist if `a(θ) ≥ 2`. -/
theorem exists_isLeadingElement (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ) :
    ∃ c : Kˣ, IsLeadingElement ψ θ c := by
  sorry

/-- A leading element has valuation `ℓ - a(θ)`. -/
theorem IsLeadingElement.normalizedValuation_eq (hψ : HasLevel ψ l)
    (ha : 2 ≤ conductorExponent θ) {c : K} (hc : IsLeadingElement ψ θ c) :
    𝓋[K] c = (l - conductorExponent θ : ℤ) := by
  sorry

/-- The leading elements of `θ` form one coset `c U_K^⌊a/2⌋`. -/
theorem IsLeadingElement.isLeadingElement_iff (hψ : HasLevel ψ l) (ha : 2 ≤ conductorExponent θ)
    {c : Kˣ} (hc : IsLeadingElement ψ θ c) (c' : Kˣ) :
    IsLeadingElement ψ θ c' ↔ c⁻¹ * c' ∈ 𝒰[K] (conductorExponent θ / 2) := by
  sorry

/-- For `a ≥ 2`, every `c` with `v_K(c) = ℓ - a` is a leading element of a character `θ` of
conductor exponent `a`, whose value at a uniformizer and restriction to `μ_{q-1}(K)` can be
prescribed. -/
theorem exists_character_of_isLeadingElement (hψ : HasLevel ψ l) {a : ℕ} (ha : 2 ≤ a) {c : K}
    (hc : 𝓋[K] c = (l - a : ℤ)) {ϖ : Kˣ} (hϖ : 𝓋[K] (ϖ : K) = 1) (z : ℂˣ)
    (η : rootsOfUnity (Nat.card 𝓀[K] - 1) K →* ℂˣ) :
    ∃ θ : Kˣ →* ℂˣ, conductorExponent θ = a ∧ IsLeadingElement ψ θ c ∧ θ ϖ = z ∧
      ∀ ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K, θ (ζ : Kˣ) = η ζ := by
  sorry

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
  sorry

theorem IsSmooth.normPullback {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) :
    IsSmooth (LocalConstants.normPullback L θ) := by
  sorry

variable {L} in
/-- If `L/K` is tame, then `d(θ_L) = e(L/K) d(θ)`. -/
theorem IsTame.depth_normPullback (h : IsTame K L) {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) :
    depth (normPullback L θ) = ramificationIdx K L * depth θ := by
  sorry

variable {L} in
/-- If `h = d(θ) ≥ 1` and `b` is a leading element of `θ`, then `θ_L(1 + x) = ψ_L(b x)` for every
`x ∈ L` with `v_L(x) > e h / 2`. The variable `u` is `1 + x`. Tameness is not needed here. -/
theorem normPullback_apply_eq {ψ : AddChar K ℂ} {θ : Kˣ →* ℂˣ} (hθ : 1 ≤ depth θ) {b : K}
    (hb : IsLeadingElement ψ θ b) {u : Lˣ}
    (hu : ((ramificationIdx K L * depth θ : ℕ) : WithTop ℤ) < 2 • 𝓋[L] ((u : L) - 1)) :
    (normPullback L θ u : ℂ) = traceLift L ψ (algebraMap K L b * ((u : L) - 1)) := by
  sorry

variable {L} in
/-- If `L/K` is tame and `d(θ) ≥ 1`, a leading element of `θ` is a leading element of `θ_L`. -/
theorem IsTame.isLeadingElement_normPullback (h : IsTame K L) {ψ : AddChar K ℂ}
    {θ : Kˣ →* ℂˣ} (hθ : 1 ≤ depth θ) {b : K} (hb : IsLeadingElement ψ θ b) :
    IsLeadingElement (traceLift L ψ) (normPullback L θ) (algebraMap K L b) := by
  sorry

/-- If `a(θ) ≤ 1`, then `θ_L` is trivial on `U_L^1`. -/
theorem normPullback_apply_eq_one {θ : Kˣ →* ℂˣ} (hθ : IsSmooth θ) (ha : conductorExponent θ ≤ 1)
    {u : Lˣ} (hu : u ∈ 𝒰[L] 1) : normPullback L θ u = 1 := by
  sorry

end Pullback

end LocalConstants
