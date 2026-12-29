# Correspondence with the literature and the papers

This document compares the Lean formalization with the published results it transcribes and with
the papers that use them, result by result. For the landing page, see the [README](../README.md);
for `Spec.lean` and the trusted base, see [Auditing.md](Auditing.md).

- [How to read this document](#how-to-read-this-document)
- [Summary table](#summary-table)
- [Assumption packages](#assumption-packages)
- [Result-by-result notes](#result-by-result-notes)
- [Conventions](#conventions)
- [Terminology](#terminology)

## How to read this document

Status:

- **Formalized**: a Lean theorem implies the source's statement, after the translation described
  in [Conventions](#conventions).
- **Partial**: Lean proves part of the statement, or a weaker statement.
- **Assumed**: the statement is a field of an assumption package.
- **Statement only**: the Lean statement exists; its proof is still `sorry`.
- **Not formalized**: nothing in the repository states it.

The papers are cited by the printed numbers of their December 2026 drafts:

- **I**: *Converse theorems for Gauss sums in prime degree and the Nien–Zhang conjectures*
  (`ff_I_odd_prime_power`);
- **II**: *Cyclotomic detection and obstructions to Gauss sum converse theorems*
  (`ff_II_cyclotomic`);
- **III**: the two-power degree paper (`ff_III_two_power`);
- **LO**: the local-order paper (`ff_LO_local_order`).

Lean names are in the namespace `LocalConstants`, except those starting with `Nat.` or `Int.`.

## Summary table

| Source result | Used by | Status | Lean |
|---|---|---|---|
| Gauss sum `G_ψ(ρ) = ∑ ρ(x) ψ(Tr x)` | I §1.1; II §1; III §1; LO §1 | Definition | `traceGaussSum`, `traceLift`; `traceGaussSum_eq_sum_units` (statement only) |
| Norm lift `η ∘ N` | I §1.1; II (2.1) | Definition | `normLift`; `normLift_normLift` (statement only) |
| Transitivity of the trace in Gauss sums | I Lemma 8; III Theorem C | Statement only | `traceGaussSum_traceLift` |
| Every nontrivial `ψ` is `ψ₀(c ·)` for a unique `c` | I §1.1; LO §2 | Statement only | `existsUnique_eq_mulShift_traceChar` |
| Galois action on Gauss sums | I Lemma 2.2(a); II Lemma 2.2(a); III Lemma 2.1(c); LO Lemma 2.1(b) | Statement only | `map_traceGaussSum`, `map_traceGaussSum_eq_pow`, `StickelbergerData.exists_ringEquiv_pow` |
| `G_ψ(ρ^q) = G_ψ(ρ)`, `G_{ψ₀}(ρ^p) = G_{ψ₀}(ρ)` | I Lemma 2.2(b); II Lemma 2.2(b); III Lemma 2.1(b); LO Lemma 2.1(b) | Statement only | `traceGaussSum_pow_card`, `traceGaussSum_traceChar_pow` |
| Scaling `G_{ψ(c ·)}(ρ) = ρ(c)⁻¹ G_ψ(ρ)` | I Lemma 2.2(c); II Lemma 2.2(c); III Lemma 2.1(a); LO Lemma 2.1(a) | Statement only | `traceGaussSum_mulShift` |
| Absolute value; `G_ψ(1) = -1` | I Lemma 2.2(d); II Lemma 2.2(d); III Lemma 2.1(d); LO Lemma 2.1(c) | Statement only | `traceGaussSum_mul_conj`, `traceGaussSum_one` |
| Hasse–Davenport lifting relation | I Proposition 5.5, Lemma 8; II Lemma 2.2(e); III Theorem C | Statement only | `neg_traceGaussSum_normLift` |
| Hasse–Davenport product formula | II Lemma 2.2(e); III Theorem C | Assumed | `HasseDavenportProduct`; `HasseDavenportProduct.prod_traceGaussSum` (statement only) |
| Pure Gauss sums, subfield of index two | I Lemma 8.1; II Proposition 7.1; III Lemma 3.1 | Statement only | `traceGaussSum_of_finrank_eq_two`, `traceGaussSum_of_finrank_eq_two_of_charTwo`, `traceGaussSum_of_finrank_eq_two_of_odd` |
| Stickelberger's evaluation, semiprimitive case | the general form of the previous row | Statement only | `traceGaussSum_semiprimitive` |
| Teichmüller character `ω`, prime `𝔓`, valuation `v_𝔓(p) = 1` | I §2.1; II §2.1; III §2.3; LO §2 | Definition | `StickelbergerData`, `StickelbergerData.val`; existence `StickelbergerData.exists_of_isPrime` (statement only) |
| `ω` generates the character group | I §2.1 | Statement only | `StickelbergerData.orderOf_ω`, `StickelbergerData.exists_eq_zpow_neg` |
| Stickelberger's theorem, `v_𝔓(G(ω^{-a})) = s_p([a]_M)/(p-1)` | I Lemma 2.1, (11.1); II Lemma 2.1; III Theorem 2.3; LO Lemma 2.2 | Assumed for `ψ₀`; the rest statement only | `StickelbergerFactorization`; `.val_traceGaussSum` (every `ψ`), `.val_traceGaussSum_eq_sum_fract`, `.multiplicity_traceGaussSum` |
| Primes above `p`; ideals determined by valuations | I Lemma 2.4(b), proof; II Lemma 2.4(b); LO Lemma 2.2, proof | Statement only | `StickelbergerData.exists_eq_comap`, `StickelbergerData.span_singleton_eq_iff_val` |
| Stickelberger's congruence | II Proposition 2.5(b) | Assumed | `StickelbergerCongruence` |
| Cyclic shift of digits; digit sum as a sum of fractional parts | I Lemma 2.1, second equality, Lemma 2.5(a); III Lemma 2.2(a),(b) | Statement only | `Nat.digit_pow_mul_mod`, `Nat.sub_one_mul_sum_pow_mul_mod`, `sum_fract_pow_mul_div`, `residueDigitSum_mul_left` |
| Complement formula | I Remark 11.2; II Lemma 2.7(a); III Lemma 2.2(b); LO Lemma 2.3(a) | Statement only | `residueDigitSum_add_neg` |
| `s_p(x) ≡ x` modulo `p - 1` | I Lemma 2.4(c); II Lemma 2.4(c) | Statement only | `residueDigitSum_modEq` |
| Adding one; blocks of digits | I §11.3, (F1), and inside (F4) | Statement only | `Nat.sum_digits_succ_add`, `Nat.sum_digits_add_pow_mul` |
| Hermite's identity, distribution relation | I Lemma 2.5(c), proof; II Lemma 2.7(b); III Lemma 2.2(c); LO Lemma 2.3(b) | Statement only | `Int.sum_fract_add_div`, `Int.sum_fract_sub_half_add_div` |
| `B_{1,λ} = C⁻¹ ∑ λ(v) v` | I §2.3; II §2.4; III §2.5; LO §2.3 | Definition | `bernoulliOne`; `bernoulliOne_eq_sum_units`, `bernoulliOne_eq_zero_of_even` (statement only) |
| `B_{1,λ} ≠ 0` for odd primitive `λ` | I Lemma 2.7; II Lemma 2.8; III Lemma 2.5; LO Lemma 2.4 | Assumed | `OddBernoulliNonvanishing` |
| `L(0, λ) = -B_{1,λ}` | the proof of the previous row | Statement only | `LFunction_zero_eq_neg_bernoulliOne` |
| Euler factors at omitted primes | II Lemma 2.8, proof; III Lemma 2.5; LO Lemma 2.4, proof | Statement only | `bernoulliOne_eq_mul_prod`, `OddBernoulliNonvanishing.bernoulliOne_ne_zero_iff` |
| Local components of a character | I §1.9 | Definition | `crtComponent`; `prod_changeLevel_crtComponent`, `crtComponent_prod_changeLevel`, `conductor_eq_prod_conductor_crtComponent`, `apply_neg_one_eq_prod_crtComponent` (statement only) |
| Fourier coefficients on `(ℤ/D)ˣ` | I §2.3; LO §2 | Definition | `unitFourierCoeff`; `eq_sum_unitFourierCoeff`, `unitFourierCoeff_mul_left` (statement only) |
| Orthogonality | I Lemma 2.11; II Lemma 2.10 | Statement only | `conductor_dvd_of_unitFourierCoeff_ne_zero` |
| A subgroup is the intersection of kernels of characters | I Proposition 7.2, proof | Statement only | `mem_iff_forall_dirichletCharacter` |

## Assumption packages

| Package | Published source |
|---|---|
| `StickelbergerFactorization` | L. C. Washington, *Introduction to cyclotomic fields*, §6.2; B. C. Berndt, R. J. Evans, K. S. Williams, *Gauss and Jacobi sums*, Chapter 11; S. Lang, *Cyclotomic fields I and II*, Chapter 1 |
| `StickelbergerCongruence` | Lang, Chapter 1; Berndt–Evans–Williams, Chapter 11 |
| `OddBernoulliNonvanishing` | Washington, Chapter 4 |
| `HasseDavenportProduct` | Berndt–Evans–Williams, Chapter 11 |

The sources are cited by chapter, as in the papers. The theorem numbers inside those chapters have
not been checked against the books and remain to be added.

## Result-by-result notes

- **Stickelberger.** The package assumes the theorem only for the canonical additive character and
  for `E = ℚ(ζ_{pM})`, `M = |K| - 1`. The forms for every nontrivial additive character of a subfield
  are theorems that take the package.
- **Hasse–Davenport product formula.** Paper II states it for a character of prime order; the
  package states it for any order, as in the source.
- **Stickelberger's congruence** is stated after multiplication by `∏ a_i!`, which is prime to `𝔓`.
- **Orthogonality.** Papers I and II take a primitive character modulo `m'`, regarded modulo `N`.
  Lean takes any character modulo `N` and concludes about its conductor.

## Conventions

- **Characters at zero.** Mathlib's multiplicative characters vanish at non-units, so sums over
  `Kˣ` become sums over `K`.
- **Sign of the exponent.** Stickelberger's theorem is stated for `ω ^ (-a)`, with `ω(x) ≡ x`
  modulo `𝔓`, as in the papers.
- **Valuation.** `StickelbergerData.val` is normalized by `v_𝔓(p) = 1`, as in papers I, II and LO.
  Paper III, Theorem 2.3, uses `v_𝔓(ζ_p - 1) = 1`; that is `multiplicity_traceGaussSum`.
- **Bernoulli numbers.** `bernoulliOne χ` uses the modulus of `χ`, not its conductor. For the
  trivial character modulo `1` it is `1`, not `1/2`; the theorems assume `χ ≠ 1` or `C ≠ 1`.
- **Fourier coefficients** are not normalized, as in papers I–III; paper LO divides by `φ(N)`.

## Terminology

| Papers | Lean |
|---|---|
| `s_p([a]_M)`, `M = p^L - 1` | `residueDigitSum p L a` |
| `s_p(n)` | `(p.digits n).sum` |
| canonical character `ψ₀` | `AddChar.traceChar k hζ` |
| `ψ₀(c ·)` | `(AddChar.traceChar k hζ).mulShift c` |
| `σ_u` | the automorphism of `StickelbergerData.exists_ringEquiv_pow` |
| `λ₀`, `λ°`, `λ^♮` (primitive character inducing `λ`) | `λ.primitiveCharacter` |
| `cond(λ)` | `λ.conductor` |
