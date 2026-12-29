module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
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

/-- A finite product of multiplicative characters evaluates pointwise on units. -/
private lemma prod_mulChar_apply_coe {M R' κ : Type*} [CommMonoid M] [CommMonoidWithZero R']
    (s : Finset κ) (f : κ → MulChar M R') (u : Mˣ) :
    (∏ j ∈ s, f j) (u : M) = ∏ j ∈ s, f j u := by
  induction s using Finset.cons_induction with
  | empty => simp [MulChar.one_apply_coe]
  | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, MulChar.mul_apply, ih]

omit [DecidableEq ι] in
/-- The Chinese remainder map is given by the reduction maps. -/
private lemma prodEquivPi_apply (x : ZMod (∏ i, m i)) (i : ι) :
    ZMod.prodEquivPi m hm x i = (x.cast : ZMod (m i)) :=
  RingHom.congr_fun (Subsingleton.elim
    ((Pi.evalRingHom (fun j ↦ ZMod (m j)) i).comp (ZMod.prodEquivPi m hm).toRingHom)
    (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i)))) x

/-- A Dirichlet character is the product of its local components, each regarded as a character
modulo `∏ i, m i`. -/
theorem prod_changeLevel_crtComponent (χ : DirichletCharacter R (∏ i, m i)) :
    ∏ i, DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
      (crtComponent hm χ i) = χ := by
  refine MulChar.ext fun u ↦ ?_
  have hu : ∏ i, (ZMod.prodEquivPi m hm).symm
      (Function.update 1 i ((u : ZMod (∏ i, m i)).cast : ZMod (m i))) = u := by
    rw [← map_prod]
    refine (ZMod.prodEquivPi m hm).symm_apply_eq.2 (funext fun j ↦ ?_)
    rw [prodEquivPi_apply, Finset.prod_apply]
    exact Fintype.prod_pi_mulSingle j fun i ↦ ((u : ZMod (∏ i, m i)).cast : ZMod (m i))
  rw [prod_mulChar_apply_coe]
  conv_rhs => rw [← hu, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ DirichletCharacter.changeLevel_eq_cast_of_dvd _ _ u

/-- Uniqueness of the local components. -/
theorem crtComponent_prod_changeLevel (φ : ∀ i, DirichletCharacter R (m i)) (i : ι) :
    crtComponent hm (∏ j, DirichletCharacter.changeLevel
      (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (φ j)) i = φ i := by
  refine MulChar.ext fun x ↦ ?_
  obtain ⟨w, hw⟩ : ∃ w : (ZMod (∏ i, m i))ˣ, (w : ZMod (∏ i, m i)) =
      (ZMod.prodEquivPi m hm).symm (Function.update 1 i (x : ZMod (m i))) :=
    ⟨Units.map ((ZMod.prodEquivPi m hm).symm : (∀ j, ZMod (m j)) →* ZMod (∏ i, m i))
      (MulEquiv.piUnits.symm (Pi.mulSingle i x)), by
      refine congrArg (ZMod.prodEquivPi m hm).symm (funext fun j ↦ ?_)
      rcases eq_or_ne j i with rfl | hj <;> simp [*]⟩
  have hcast : ∀ j, ((w : ZMod (∏ i, m i)).cast : ZMod (m j)) =
      Function.update (β := fun j ↦ ZMod (m j)) 1 i (x : ZMod (m i)) j := fun j ↦ by
    rw [← prodEquivPi_apply hm, hw, RingEquiv.apply_symm_apply]
  change (∏ j, DirichletCharacter.changeLevel
    (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (φ j)) ((ZMod.prodEquivPi m hm).symm
      (Function.update 1 i (x : ZMod (m i)))) = φ i x
  rw [← hw, prod_mulChar_apply_coe, Finset.prod_eq_single i]
  · rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, hcast, Function.update_self]
  · intro j _ hj
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, hcast, Function.update_of_ne hj,
      Pi.one_apply, map_one]
  · simp

/-- The conductor is the product of the conductors of the local components. In particular a
product of primitive characters to pairwise coprime moduli is primitive. -/
theorem conductor_eq_prod_conductor_crtComponent (h0 : ∀ i, m i ≠ 0)
    (χ : DirichletCharacter R (∏ i, m i)) :
    χ.conductor = ∏ i, (crtComponent hm χ i).conductor := by
  have : NeZero (∏ i, m i) := ⟨Finset.prod_ne_zero_iff.2 fun i _ ↦ h0 i⟩
  set c := fun i ↦ (crtComponent hm χ i).conductor with hc
  set ψ := fun i ↦ DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
    (crtComponent hm χ i) with hψ
  have hψc : ∀ i, (ψ i).conductor = c i := fun i ↦ DirichletCharacter.conductor_changeLevel _ _
  have hprod : ∏ i, ψ i = χ := prod_changeLevel_crtComponent hm χ
  have hdvd : ∀ s : Finset ι, (∏ i ∈ s, ψ i).conductor ∣ ∏ i ∈ s, c i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [DirichletCharacter.conductor_one]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      refine (DirichletCharacter.conductor_mul_dvd_lcm_conductor _ _).trans ?_
      rw [hψc]
      exact Nat.lcm_dvd (dvd_mul_right _ _) (ih.trans (dvd_mul_left _ _))
  have hcm : ∀ i, c i ∣ m i := fun i ↦ (crtComponent hm χ i).conductor_dvd_level
  refine Nat.dvd_antisymm (by simpa only [hprod] using hdvd Finset.univ) ?_
  refine Finset.prod_dvd_of_isRelPrime (fun i _ j _ hij ↦ ?_) fun i _ ↦ ?_
  · exact Nat.coprime_iff_isRelPrime.1 (Nat.Coprime.of_dvd (hcm i) (hcm j) (hm hij))
  have hsplit : ψ i = χ * (∏ j ∈ Finset.univ.erase i, ψ j)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, Finset.mul_prod_erase _ _ (Finset.mem_univ i), hprod]
  have h1 : c i ∣ χ.conductor.lcm (∏ j ∈ Finset.univ.erase i, ψ j).conductor := by
    rw [← hψc i, hsplit]
    refine (DirichletCharacter.conductor_mul_dvd_lcm_conductor _ _).trans ?_
    rw [DirichletCharacter.conductor_inv]
  have hco : Nat.Coprime (c i) (∏ j ∈ Finset.univ.erase i, c j) :=
    Nat.Coprime.prod_right fun j hj ↦
      Nat.Coprime.of_dvd (hcm i) (hcm j) (hm (Finset.ne_of_mem_erase hj).symm)
  refine Nat.Coprime.dvd_of_dvd_mul_right (hco.coprime_dvd_right (hdvd _)) ?_
  exact h1.trans (Nat.lcm_dvd_mul _ _)

/-- The parity is the product of the parities of the local components. -/
theorem apply_neg_one_eq_prod_crtComponent {R : Type*} [CommRing R]
    (χ : DirichletCharacter R (∏ i, m i)) :
    χ (-1) = ∏ i, crtComponent hm χ i (-1) := by
  conv_lhs => rw [← prod_changeLevel_crtComponent hm χ]
  have h := prod_mulChar_apply_coe (M := ZMod (∏ i, m i)) Finset.univ
    (fun i ↦ DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
      (crtComponent hm χ i)) (-1)
  rw [Units.val_neg, Units.val_one] at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h' := DirichletCharacter.changeLevel_eq_cast_of_dvd (crtComponent hm χ i)
    (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (-1)
  rw [Units.val_neg, Units.val_one] at h'
  rw [h', ZMod.cast_neg (Finset.dvd_prod_of_mem m (Finset.mem_univ i)),
    ZMod.cast_one (Finset.dvd_prod_of_mem m (Finset.mem_univ i))]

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
  have horth : ∀ w : (ZMod D)ˣ, ∑ χ : DirichletCharacter ℂ D, χ⁻¹ (w : ZMod D) * χ (v : ZMod D) =
      if w = v then (D.totient : ℂ) else 0 := by
    intro w
    simp_rw [MulChar.inv_apply, Ring.inverse_unit, ← ZMod.inv_coe_unit]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ w.isUnit]
    simp only [Units.val_inj]
  have htot : (D.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.totient_pos.2 (NeZero.pos D)).ne'
  simp only [unitFourierCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, horth, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  field_simp

/-- Translation: the coefficient of `v ↦ g(a v)` at `χ` is `χ(a)` times that of `g`. -/
theorem unitFourierCoeff_mul_left {R : Type*} [CommRing R] (g : (ZMod D)ˣ → R) (a : (ZMod D)ˣ)
    (χ : DirichletCharacter R D) :
    unitFourierCoeff (fun v ↦ g (a * v)) χ = χ (a : ZMod D) * unitFourierCoeff g χ := by
  have ha : χ (a : ZMod D) * χ⁻¹ (a : ZMod D) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]
  simp only [unitFourierCoeff, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun v ↦ ?_
  rw [Equiv.coe_mulLeft, Units.val_mul, map_mul, mul_left_comm, ← mul_assoc (χ _), ha, one_mul]

/-- **Orthogonality.** If `g` factors through `(ℤ/D')ˣ` for a divisor `D'` of `D` and has a nonzero
coefficient at `χ`, then the conductor of `χ` divides `D'`. -/
theorem conductor_dvd_of_unitFourierCoeff_ne_zero {R : Type*} [CommRing R] [IsDomain R] {D' : ℕ}
    (hD : D' ∣ D) {g : (ZMod D)ˣ → R}
    (hg : ∀ u v, ZMod.unitsMap hD u = ZMod.unitsMap hD v → g u = g v)
    {χ : DirichletCharacter R D} (h : unitFourierCoeff g χ ≠ 0) :
    χ.conductor ∣ D' := by
  refine DirichletCharacter.conductor_dvd_of_mem_conductorSet χ
    ((DirichletCharacter.factorsThrough_iff_ker_unitsMap hD).2 fun k hk ↦ ?_)
  rw [MonoidHom.mem_ker] at hk ⊢
  have hinv : (fun v ↦ g (k * v)) = g := funext fun v ↦ hg _ _ (by rw [map_mul, hk, one_mul])
  have h1 := unitFourierCoeff_mul_left g k χ
  rw [hinv] at h1
  have h2 : χ (k : ZMod D) = 1 := by
    refine mul_right_cancel₀ h ?_
    rw [one_mul, ← h1]
  exact Units.ext (by rw [MulChar.coe_toUnitHom, h2, Units.val_one])

/-- A subgroup of `(ℤ/D)ˣ` is the intersection of the kernels of the characters trivial on it. -/
theorem mem_iff_forall_dirichletCharacter (H : Subgroup (ZMod D)ˣ) (v : (ZMod D)ˣ) :
    v ∈ H ↔ ∀ χ : DirichletCharacter ℂ D, (∀ u ∈ H, χ (u : ZMod D) = 1) → χ (v : ZMod D) = 1 := by
  refine ⟨fun hv χ hχ ↦ hχ v hv, fun h ↦ ?_⟩
  by_contra hv
  have hq : (v : (ZMod D)ˣ ⧸ H) ≠ 1 := fun h1 ↦ hv ((QuotientGroup.eq_one_iff v).1 h1)
  have : NeZero (Monoid.exponent ((ZMod D)ˣ ⧸ H) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' Group.exponent_dvd_nat_card)⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    ((ZMod D)ˣ ⧸ H) ℂ hq
  have happ : ∀ u : (ZMod D)ˣ,
      MulChar.ofUnitHom (φ.comp (QuotientGroup.mk' H)) (u : ZMod D) = (φ u : ℂ) := fun u ↦ by
    rw [MulChar.ofUnitHom_coe]
    rfl
  refine hφ (Units.ext ?_)
  rw [Units.val_one, ← happ]
  refine h _ fun u hu ↦ ?_
  rw [happ, (QuotientGroup.eq_one_iff u).2 hu, map_one, Units.val_one]

end Fourier

end LocalConstants
