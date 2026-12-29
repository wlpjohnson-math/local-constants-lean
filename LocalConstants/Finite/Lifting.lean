module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic

/-!
# The Hasse–Davenport lifting relation, core argument

For an extension `E / K` of finite fields, a multiplicative character `ρ` and a nontrivial additive
character `φ` of `K`,
`∑_{x ∈ E} ρ(N x) φ(Tr x) = -(-G(ρ, φ)) ^ [E : K]`.

The proof is the classical one: `λ(f) = ρ((-1) ^ deg f f(0)) φ(-a_{deg f - 1})` is multiplicative on
monic polynomials, the sum of `λ` over the monic polynomials of degree `N` is `1`, `G`, `0`, `0`, …,
and the logarithmic derivative of the resulting `L`-function `1 + G T` is computed by unique
factorization. No division occurs, so the coefficients may lie in any domain.

## References

* K. Ireland, M. Rosen, *A classical introduction to modern number theory*, Section 11.4.
-/

public section

open Polynomial UniqueFactorizationMonoid IntermediateField

namespace LocalConstants.Lifting

variable {K : Type*} [Field K] [Fintype K] {R : Type*} [CommRing R]
  (ρ : MulChar K R) (φ : AddChar K R)

/-- The multiplicative function `λ` on monic polynomials. -/
private noncomputable def lam (f : K[X]) : R :=
  ρ ((-1) ^ f.natDegree * f.coeff 0) * φ (-f.nextCoeff)

omit [Fintype K] in
private lemma lam_one : lam ρ φ 1 = 1 := by
  have h : (1 : K[X]).nextCoeff = 0 := by rw [← C_1, nextCoeff_C_eq_zero]
  rw [lam, h, natDegree_one, coeff_one, ite_eq_left rfl, pow_zero, mul_one, map_one, one_mul,
    neg_zero, AddChar.map_zero_eq_one]

omit [Fintype K] in
private lemma lam_mul {f g : K[X]} (hf : f.Monic) (hg : g.Monic) :
    lam ρ φ (f * g) = lam ρ φ f * lam ρ φ g := by
  simp only [lam, hf.natDegree_mul hg, mul_coeff_zero, hf.nextCoeff_mul hg, neg_add,
    AddChar.map_add_eq_mul, pow_add]
  rw [mul_mul_mul_comm ((-1 : K) ^ f.natDegree), map_mul]
  ring

omit [Fintype K] in
private lemma lam_pow {f : K[X]} (hf : f.Monic) (k : ℕ) : lam ρ φ (f ^ k) = lam ρ φ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, lam_one]
  | succ k ih => rw [pow_succ, pow_succ, lam_mul ρ φ (hf.pow k) hf, ih]

/-- The monic polynomial of degree `N` with lower coefficients `a`. -/
private noncomputable def ofCoeffs {N : ℕ} (a : Fin N → K) : K[X] :=
  X ^ N + ∑ i : Fin N, C (a i) * X ^ (i : ℕ)

omit [Fintype K] in
private lemma ofCoeffs_monic {N : ℕ} (a : Fin N → K) : (ofCoeffs a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

omit [Fintype K] in
private lemma natDegree_ofCoeffs {N : ℕ} (a : Fin N → K) : (ofCoeffs a).natDegree = N := by
  refine natDegree_eq_of_degree_eq_some ?_
  rw [ofCoeffs, degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt a

omit [Fintype K] in
private lemma coeff_ofCoeffs {N : ℕ} (a : Fin N → K) (i : Fin N) :
    (ofCoeffs a).coeff i = a i := by
  simp [ofCoeffs, coeff_X_pow, i.isLt.ne, Fin.val_inj]

open Classical in
/-- The monic polynomials of degree `N`. -/
private noncomputable def monics (N : ℕ) : Finset K[X] :=
  Finset.univ.image (ofCoeffs (K := K) (N := N))

private lemma mem_monics {N : ℕ} {f : K[X]} : f ∈ monics N ↔ f.Monic ∧ f.natDegree = N := by
  classical
  simp only [monics, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨ofCoeffs_monic a, natDegree_ofCoeffs a⟩
  · rintro ⟨hf, rfl⟩
    refine ⟨fun i ↦ f.coeff i, ?_⟩
    rw [ofCoeffs, Fin.sum_univ_eq_sum_range (fun i ↦ C (f.coeff i) * X ^ i)]
    exact hf.as_sum.symm

/-- The coefficients of the `L`-function. -/
private noncomputable def b (N : ℕ) : R := ∑ f ∈ monics N, lam ρ φ f

private lemma b_eq_sum (N : ℕ) : b ρ φ N = ∑ a : Fin N → K, lam ρ φ (ofCoeffs a) := by
  classical
  refine Finset.sum_image fun x _ y _ h ↦ funext fun i ↦ ?_
  rw [← coeff_ofCoeffs x, h, coeff_ofCoeffs]

private lemma b_zero : b ρ φ 0 = 1 := by
  have h : ∀ a : Fin 0 → K, ofCoeffs a = 1 := fun a ↦ by simp [ofCoeffs]
  rw [b_eq_sum]
  rw [Fintype.sum_unique, h, lam_one]

private lemma b_one : b ρ φ 1 = gaussSum ρ φ := by
  rw [b_eq_sum, gaussSum]
  refine Fintype.sum_equiv ((Equiv.funUnique (Fin 1) K).trans (Equiv.neg K)) _ _ fun a ↦ ?_
  have h : ofCoeffs a = X + C (a 0) := by simp [ofCoeffs]
  rw [h, lam, natDegree_X_add_C, nextCoeff_X_add_C]
  simp

private lemma b_of_two_le [IsDomain R] (hφ : φ ≠ 1) {N : ℕ} (hN : 2 ≤ N) : b ρ φ N = 0 := by
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hφ
  have hlam : ∀ a : Fin N → K, lam ρ φ (ofCoeffs a) =
      ρ ((-1) ^ N * a ⟨0, by omega⟩) * φ (-a ⟨N - 1, by omega⟩) := by
    intro a
    rw [lam, natDegree_ofCoeffs, nextCoeff_of_natDegree_pos (by rw [natDegree_ofCoeffs]; omega),
      natDegree_ofCoeffs, coeff_ofCoeffs a ⟨0, by omega⟩, coeff_ofCoeffs a ⟨N - 1, by omega⟩]
  have hshift : b ρ φ N = φ c * b ρ φ N := by
    rw [b_eq_sum, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (Pi.single (⟨N - 1, by omega⟩ : Fin N) (-c)))
      _ _ fun a ↦ ?_).symm
    have h0 : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
      simp only [ne_eq, Fin.mk.injEq]
      omega
    simp only [Equiv.coe_addRight]
    rw [hlam, hlam, Pi.add_apply,Pi.add_apply, Pi.single_eq_of_ne h0,
      Pi.single_eq_same, add_zero, neg_add, neg_neg, AddChar.map_add_eq_mul]
    ring
  by_contra h
  exact hc (mul_right_cancel₀ h (by rw [one_mul, ← hshift]))

open Classical in
/-- The monic irreducible polynomials of degree at most `N`. -/
private noncomputable def irr (N : ℕ) : Finset K[X] :=
  {P ∈ (Finset.range (N + 1)).biUnion monics | Irreducible P}

private lemma mem_irr {N : ℕ} {P : K[X]} :
    P ∈ irr N ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ N := by
  classical
  simp only [irr, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_monics]
  constructor
  · rintro ⟨⟨d, hd, hP, rfl⟩, h⟩
    exact ⟨hP, h, by omega⟩
  · rintro ⟨hP, h, hd⟩
    exact ⟨⟨_, by omega, hP, rfl⟩, h⟩

open Classical in
/-- `deg f` is the sum of `deg P` over the prime powers `P ^ k` dividing `f`. -/
private lemma sum_natDegree_primePow {f : K[X]} (hf : f.Monic) {N : ℕ} (hN : f.natDegree = N) :
    ∑ P ∈ irr N, ∑ k ∈ Finset.Icc 1 N, (if P ^ k ∣ f then P.natDegree else 0) = N := by
  have hf0 : f ≠ 0 := hf.ne_zero
  have hmonic : ∀ P ∈ normalizedFactors f, P.Monic := fun P hP ↦ by
    rw [← normalize_normalized_factor P hP]
    exact monic_normalize (irreducible_of_normalized_factor P hP).ne_zero
  have hprod : (normalizedFactors f).prod = f := by
    refine eq_of_monic_of_associated ?_ hf (prod_normalizedFactors hf0)
    simpa using monic_multiset_prod_of_monic (normalizedFactors f) id hmonic
  have hdeg : ∑ P ∈ (normalizedFactors f).toFinset,
      (normalizedFactors f).count P * P.natDegree = N := by
    have h := natDegree_multiset_prod_of_monic _ hmonic
    rw [hprod, hN, Finset.sum_multiset_map_count] at h
    simpa only [smul_eq_mul] using h.symm
  have hsub : (normalizedFactors f).toFinset ⊆ irr N := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    refine mem_irr.2 ⟨hmonic P hP, irreducible_of_normalized_factor P hP, ?_⟩
    exact hN ▸ natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hP) hf0
  have hcount : ∀ P ∈ irr N, ∑ k ∈ Finset.Icc 1 N, (if P ^ k ∣ f then P.natDegree else 0) =
      (normalizedFactors f).count P * P.natDegree := by
    intro P hP
    obtain ⟨hPm, hPi, -⟩ := mem_irr.1 hP
    have hdvd : ∀ k, P ^ k ∣ f ↔ k ≤ (normalizedFactors f).count P := by
      intro k
      rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hPm.ne_zero) hf0,
        normalizedFactors_pow, normalizedFactors_irreducible hPi, hPm.normalize_eq_self,
        Multiset.nsmul_singleton, Multiset.le_count_iff_replicate_le]
    have hle : (normalizedFactors f).count P ≤ N := by
      have h := natDegree_le_of_dvd ((hdvd _).2 le_rfl) hf0
      rw [hPm.natDegree_pow, hN] at h
      exact (Nat.le_mul_of_pos_right _ hPi.natDegree_pos).trans h
    have hfilter : {k ∈ Finset.Icc 1 N | P ^ k ∣ f} =
        Finset.Icc 1 ((normalizedFactors f).count P) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, hdvd]
      omega
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
      Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hcount, ← Finset.sum_subset hsub, hdeg]
  intro P _ hP
  rw [Multiset.mem_toFinset] at hP
  rw [Multiset.count_eq_zero_of_notMem hP, zero_mul]

/-- The coefficients of the logarithmic derivative of the `L`-function. -/
private noncomputable def c (m : ℕ) : R :=
  ∑ P ∈ irr m with P.natDegree ∣ m, (P.natDegree : R) * lam ρ φ P ^ (m / P.natDegree)

open Classical in
private lemma sum_lam_of_dvd {P : K[X]} (hP : P.Monic) (k N : ℕ) :
    ∑ f ∈ monics N with P ^ k ∣ f, lam ρ φ f =
      if k * P.natDegree ≤ N then lam ρ φ P ^ k * b ρ φ (N - k * P.natDegree) else 0 := by
  have hPk : (P ^ k).Monic := hP.pow k
  have hdeg : (P ^ k).natDegree = k * P.natDegree := hP.natDegree_pow k
  split_ifs with h
  · rw [b, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun g _ ↦ P ^ k * g) (fun g hg ↦ ?_)
      (fun g _ g' _ e ↦ mul_left_cancel₀ hPk.ne_zero e) (fun f hf ↦ ?_) (fun g hg ↦ ?_)
    · obtain ⟨hg1, hg2⟩ := mem_monics.1 hg
      refine Finset.mem_filter.2 ⟨mem_monics.2 ⟨hPk.mul hg1, ?_⟩, dvd_mul_right _ _⟩
      rw [hPk.natDegree_mul hg1, hdeg, hg2]
      omega
    · obtain ⟨hf1, g, rfl⟩ := Finset.mem_filter.1 hf
      obtain ⟨hf2, hf3⟩ := mem_monics.1 hf1
      have hg : g.Monic := hPk.of_mul_monic_left hf2
      rw [hPk.natDegree_mul hg, hdeg] at hf3
      exact ⟨g, mem_monics.2 ⟨hg, by omega⟩, rfl⟩
    · rw [lam_mul ρ φ hPk (mem_monics.1 hg).1, lam_pow ρ φ hP]
  · refine Finset.sum_eq_zero fun f hf ↦ absurd ?_ h
    obtain ⟨hf1, hf2⟩ := Finset.mem_filter.1 hf
    obtain ⟨hf3, hf4⟩ := mem_monics.1 hf1
    rw [← hdeg, ← hf4]
    exact natDegree_le_of_dvd hf2 hf3.ne_zero

private lemma natCast_mul_b (N : ℕ) :
    (N : R) * b ρ φ N = ∑ m ∈ Finset.Icc 1 N, c ρ φ m * b ρ φ (N - m) := by
  classical
  have h1 : (N : R) * b ρ φ N = ∑ P ∈ irr N, ∑ k ∈ Finset.Icc 1 N, (P.natDegree : R) *
      ∑ f ∈ monics N with P ^ k ∣ f, lam ρ φ f := by
    calc (N : R) * b ρ φ N
        = ∑ f ∈ monics N, ∑ P ∈ irr N, ∑ k ∈ Finset.Icc 1 N,
            (if P ^ k ∣ f then (P.natDegree : R) * lam ρ φ f else 0) := by
          rw [b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          obtain ⟨hf1, hf2⟩ := mem_monics.1 hf
          conv_lhs => rw [← sum_natDegree_primePow hf1 hf2]
          simp only [Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, Nat.cast_zero, ite_mul,
            zero_mul]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
  have h2 : ∀ P ∈ irr (K := K) N, ∑ k ∈ Finset.Icc 1 N, (P.natDegree : R) *
      ∑ f ∈ monics N with P ^ k ∣ f, lam ρ φ f =
      ∑ m ∈ Finset.Icc 1 N, if P.natDegree ∣ m then
        (P.natDegree : R) * lam ρ φ P ^ (m / P.natDegree) * b ρ φ (N - m) else 0 := by
    intro P hP
    obtain ⟨hPm, hPi, -⟩ := mem_irr.1 hP
    have hd : 0 < P.natDegree := hPi.natDegree_pos
    simp only [sum_lam_of_dvd ρ φ hPm, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k * P.natDegree) (fun k hk ↦ ?_)
      (fun k _ k' _ e ↦ Nat.eq_of_mul_eq_mul_right hd e) (fun m hm ↦ ?_) (fun k _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨Nat.mul_pos (by omega) hd, hk.2⟩, dvd_mul_left _ _⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hm2⟩, k, rfl⟩ := hm
      have hk : 0 < k := Nat.pos_of_mul_pos_left hm1
      refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk, ?_⟩, by rwa [mul_comm]⟩,
        mul_comm _ _⟩
      exact (Nat.le_mul_of_pos_left _ hd).trans hm2
    · rw [Nat.mul_div_cancel _ hd, mul_assoc]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [c, Finset.sum_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext P
  simp only [Finset.mem_filter, mem_irr]
  constructor
  · rintro ⟨⟨hP, hPi, -⟩, hd⟩
    exact ⟨⟨hP, hPi, Nat.le_of_dvd (by omega) hd⟩, hd⟩
  · rintro ⟨⟨hP, hPi, h⟩, hd⟩
    exact ⟨⟨hP, hPi, h.trans hm.2⟩, hd⟩

private lemma c_eq [IsDomain R] (hφ : φ ≠ 1) (n : ℕ) :
    c ρ φ (n + 1) = -(-gaussSum ρ φ) ^ (n + 1) := by
  induction n with
  | zero =>
    have h := natCast_mul_b ρ φ 1
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, b_zero, mul_one, Nat.cast_one,
      one_mul, b_one] at h
    rw [zero_add, pow_one, neg_neg, h]
  | succ n ih =>
    have h := natCast_mul_b ρ φ (n + 2)
    rw [b_of_two_le ρ φ hφ (by omega), mul_zero, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_eq_zero, zero_add, Nat.sub_self, b_zero,
      mul_one, show n + 2 - (n + 1) = 1 by omega, b_one, ih] at h
    · linear_combination -h
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [b_of_two_le ρ φ hφ (by omega), mul_zero]

variable {E : Type*} [Field E] [Fintype E] [Algebra K E]

/-- A monic irreducible polynomial whose degree divides `[E : K]` has `deg P` roots in `E`. -/
private lemma card_filter_minpoly_eq [DecidableEq K] {P : K[X]} (hP : P.Monic)
    (hi : Irreducible P) (hd : P.natDegree ∣ Module.finrank K E)
    [DecidablePred fun x : E ↦ minpoly K x = P] :
    (Finset.univ.filter fun x : E ↦ minpoly K x = P).card = P.natDegree := by
  classical
  have : Fact (Irreducible P) := ⟨hi⟩
  have hfin : Module.finrank K (AdjoinRoot P) = P.natDegree :=
    (AdjoinRoot.powerBasis hi.ne_zero).finrank
  have : Module.Finite K (AdjoinRoot P) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K) (K := AdjoinRoot P) (L := E)
    (hfin ▸ hd)
  have hroot : aeval (f (AdjoinRoot.root P)) P = 0 := by
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hsplit : (P.map (algebraMap K E)).Splits := by
    rw [minpoly.eq_of_irreducible_of_monic hi hroot hP]
    exact Normal.splits inferInstance _
  have hset : (Finset.univ.filter fun x : E ↦ minpoly K x = P) = (P.rootSet E).toFinset := by
    ext x
    rw [Finset.mem_filter, Set.mem_toFinset, mem_rootSet_of_ne hP.ne_zero]
    refine ⟨fun h ↦ h.2 ▸ minpoly.aeval K x, fun h ↦ ⟨Finset.mem_univ _, ?_⟩⟩
    exact (minpoly.eq_of_irreducible_of_monic hi h hP).symm
  rw [hset, Set.toFinset_card]
  exact card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) hsplit

/-- `ρ(N x) φ(Tr x)` depends only on the minimal polynomial of `x`. -/
private lemma apply_norm_mul_apply_trace (x : E) :
    ρ (Algebra.norm K x) * φ (Algebra.trace K E x) =
      lam ρ φ (minpoly K x) ^ (Module.finrank K E / (minpoly K x).natDegree) := by
  have hx : IsIntegral K x := IsIntegral.of_finite K x
  have hr : Module.finrank K⟮x⟯ E = Module.finrank K E / (minpoly K x).natDegree := by
    rw [← adjoin.finrank hx, ← Module.finrank_mul_finrank K K⟮x⟯ E,
      Nat.mul_div_cancel_left _ Module.finrank_pos]
  have hn : Algebra.norm K x = ((-1) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0) ^
      Module.finrank K⟮x⟯ E := by
    rw [Algebra.norm_eq_norm_adjoin K x, ← adjoin.powerBasis_gen hx,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen,
      adjoin.powerBasis_dim, minpoly_gen]
  have ht : Algebra.trace K E x = Module.finrank K⟮x⟯ E • -(minpoly K x).nextCoeff := by
    rw [trace_eq_trace_adjoin K x, ← adjoin.powerBasis_gen hx,
      PowerBasis.trace_gen_eq_nextCoeff_minpoly, adjoin.powerBasis_gen, minpoly_gen]
  have hpos : Module.finrank K⟮x⟯ E ≠ 0 := Module.finrank_pos.ne'
  rw [hn, ht, ← hr, lam, map_pow ρ, AddChar.map_nsmul_eq_pow, mul_pow]

/-- The **Hasse–Davenport lifting relation**, in terms of norm and trace. -/
theorem sum_apply_norm_mul_apply_trace [IsDomain R] (hφ : φ ≠ 1) :
    ∑ x : E, ρ (Algebra.norm K x) * φ (Algebra.trace K E x) =
      -(-gaussSum ρ φ) ^ Module.finrank K E := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Module.finrank_pos (R := K) (M := E))
  rw [zero_add] at hn
  rw [hn, ← c_eq ρ φ hφ n, ← hn, c]
  have hmaps : ∀ x ∈ (Finset.univ : Finset E), minpoly K x ∈
      {P ∈ irr (K := K) (Module.finrank K E) | P.natDegree ∣ Module.finrank K E} := by
    intro x _
    have hx : IsIntegral K x := IsIntegral.of_finite K x
    exact Finset.mem_filter.2 ⟨mem_irr.2 ⟨minpoly.monic hx, minpoly.irreducible hx,
      minpoly.natDegree_le x⟩, minpoly.degree_dvd hx⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨hP1, hd⟩ := Finset.mem_filter.1 hP
  obtain ⟨hPm, hPi, -⟩ := mem_irr.1 hP1
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : E ↦ minpoly K x = P),
      ρ (Algebra.norm K x) * φ (Algebra.trace K E x) =
        lam ρ φ P ^ (Module.finrank K E / P.natDegree) := by
    intro x hx
    rw [apply_norm_mul_apply_trace ρ φ x, (Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_minpoly_eq hPm hPi hd,
    nsmul_eq_mul]

end LocalConstants.Lifting
