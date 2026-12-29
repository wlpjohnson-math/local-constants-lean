module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Fourier analysis on `(ℤ/D)ˣ`

* `LocalConstants.crtComponent`: the local components `χ_i` of a Dirichlet character `χ` modulo
  `D = ∏ i, m i`, for pairwise coprime `m i`, under the Chinese remainder theorem; the
  factorization `χ = ∏ i, χ_i`, its uniqueness, and the conductor and parity of `χ`.
* `LocalConstants.unitFourierCoeff`: the (unnormalized) Fourier coefficient
  `∑_{v ∈ (ℤ/D)ˣ} g(v) χ⁻¹(v)` of a function `g` on `(ℤ/D)ˣ`; Fourier inversion, translation, and
  orthogonality to functions of smaller level.

Extension of characters from subgroups is Mathlib's `MulChar.domRestrictHom_surjective`, and the
orthogonality relations are in `Mathlib.NumberTheory.DirichletCharacter.Orthogonality`.
-/

@[expose] public section

namespace LocalConstants

/-! ### Local components -/

section Components

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {R : Type*} [CommMonoidWithZero R]

/-- The component at `i` of a Dirichlet character `χ` modulo `∏ i, m i`, for pairwise coprime `m i`:
`χ_i(x) = χ(y)`, where `y ≡ x` modulo `m i` and `y ≡ 1` modulo `m j` for `j ≠ i`. -/
noncomputable def crtComponent (hm : Pairwise (Function.onFun Nat.Coprime m))
    (χ : DirichletCharacter R (∏ i, m i)) (i : ι) : DirichletCharacter R (m i) where
  toFun x := χ ((ZMod.prodEquivPi m hm).symm (Function.update 1 i x))
  map_one' := by simp
  map_mul' x y := by
    rw [← map_mul, ← map_mul]
    congr 2
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  map_nonunit' x hx := by
    refine χ.map_nonunit fun h ↦ hx ?_
    have h' := (h.map (ZMod.prodEquivPi m hm)).map (Pi.evalMonoidHom (fun j ↦ ZMod (m j)) i)
    simpa using h'

variable (hm : Pairwise (Function.onFun Nat.Coprime m))

/-- A Dirichlet character is the product of its local components, each regarded as a character
modulo `∏ i, m i`. -/
theorem prod_changeLevel_crtComponent (χ : DirichletCharacter R (∏ i, m i)) :
    ∏ i, DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
      (crtComponent hm χ i) = χ := by
  sorry

/-- Uniqueness of the local components. -/
theorem crtComponent_prod_changeLevel (φ : ∀ i, DirichletCharacter R (m i)) (i : ι) :
    crtComponent hm (∏ j, DirichletCharacter.changeLevel
      (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (φ j)) i = φ i := by
  sorry

/-- The conductor is the product of the conductors of the local components. In particular a
product of primitive characters to pairwise coprime moduli is primitive. -/
theorem conductor_eq_prod_conductor_crtComponent (h0 : ∀ i, m i ≠ 0)
    (χ : DirichletCharacter R (∏ i, m i)) :
    χ.conductor = ∏ i, (crtComponent hm χ i).conductor := by
  sorry

/-- The parity is the product of the parities of the local components. -/
theorem apply_neg_one_eq_prod_crtComponent {R : Type*} [CommRing R]
    (χ : DirichletCharacter R (∏ i, m i)) :
    χ (-1) = ∏ i, crtComponent hm χ i (-1) := by
  sorry

end Components

/-! ### Fourier coefficients -/

section Fourier

variable {D : ℕ} [NeZero D]

/-- The unnormalized Fourier coefficient `∑_{v ∈ (ℤ/D)ˣ} g(v) χ⁻¹(v)` of a function `g` on `(ℤ/D)ˣ`
at a Dirichlet character `χ`. For complex-valued `χ`, `χ⁻¹(v)` is the complex conjugate of
`χ(v)`. -/
noncomputable def unitFourierCoeff {R : Type*} [CommRing R] (g : (ZMod D)ˣ → R)
    (χ : DirichletCharacter R D) : R :=
  ∑ v : (ZMod D)ˣ, g v * χ⁻¹ (v : ZMod D)

/-- **Fourier inversion** on `(ℤ/D)ˣ`. -/
theorem eq_sum_unitFourierCoeff (g : (ZMod D)ˣ → ℂ) (v : (ZMod D)ˣ) :
    g v = (D.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ D, unitFourierCoeff g χ * χ (v : ZMod D) := by
  sorry

/-- Translation: the coefficient of `v ↦ g(a v)` at `χ` is `χ(a)` times that of `g`. -/
theorem unitFourierCoeff_mul_left {R : Type*} [CommRing R] (g : (ZMod D)ˣ → R) (a : (ZMod D)ˣ)
    (χ : DirichletCharacter R D) :
    unitFourierCoeff (fun v ↦ g (a * v)) χ = χ (a : ZMod D) * unitFourierCoeff g χ := by
  sorry

/-- **Orthogonality.** If `g` factors through `(ℤ/D')ˣ` for a divisor `D'` of `D` and has a nonzero
coefficient at `χ`, then the conductor of `χ` divides `D'`. -/
theorem conductor_dvd_of_unitFourierCoeff_ne_zero {R : Type*} [CommRing R] [IsDomain R] {D' : ℕ}
    (hD : D' ∣ D) {g : (ZMod D)ˣ → R}
    (hg : ∀ u v, ZMod.unitsMap hD u = ZMod.unitsMap hD v → g u = g v)
    {χ : DirichletCharacter R D} (h : unitFourierCoeff g χ ≠ 0) :
    χ.conductor ∣ D' := by
  sorry

/-- A subgroup of `(ℤ/D)ˣ` is the intersection of the kernels of the characters trivial on it. -/
theorem mem_iff_forall_dirichletCharacter (H : Subgroup (ZMod D)ˣ) (v : (ZMod D)ˣ) :
    v ∈ H ↔ ∀ χ : DirichletCharacter ℂ D, (∀ u ∈ H, χ (u : ZMod D) = 1) → χ (v : ZMod D) = 1 := by
  sorry

end Fourier

end LocalConstants
