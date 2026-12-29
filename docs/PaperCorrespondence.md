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

- **Formalized**: a Lean theorem is the source's statement, after the translation described in
  [Conventions](#conventions).
- **Formalized, more general**: the Lean theorem assumes less or proves more, and implies the
  source's statement; the status says how.
- **Formalized via a bridge**: the Lean theorem uses another normalization or formulation, and a named
  lemma connects it with the source's statement.
- **Absorbed**: a step of a proof with no separate Lean statement; the theorems that take over its
  role are named.
- **Partial**: Lean proves part of the statement, or a weaker statement.
- **Assumed**: the statement is a field of an assumption package.
- **Statement only**: the Lean statement exists; its proof is still `sorry`.
- **Not formalized**: nothing in the repository states it; the reason is given.

Every definition and every result a reader takes away (main theorems, corollaries, results cited by
another paper, lemmas of independent interest) has its own Lean statement. Proofs need not follow
the papers: steps used only inside one proof may be restructured, and are then marked Absorbed.

The papers are cited by the printed numbers of their December 2026 drafts:

- **I**: *Converse theorems for Gauss sums in prime degree and the Nien–Zhang conjectures*
  (`ff_I_odd_prime_power`);
- **II**: *Cyclotomic detection and obstructions to Gauss sum converse theorems*
  (`ff_II_cyclotomic`);
- **III**: the two-power degree paper (`ff_III_two_power`);
- **LO**: the local-order paper (`ff_LO_local_order`);
- **DB**: *The depth-bounded local converse problem* (`depth_bounded`).

Lean names are in the namespace `LocalConstants`, except those starting with `Nat.` or `Int.`.

## Summary table

| Source result | Used by | Status | Lean |
|---|---|---|---|
| Gauss sum `G_ψ(ρ) = ∑ ρ(x) ψ(Tr x)` | I §1.1; II §1; III §1; LO §1 | Definition | `traceGaussSum`, `traceLift`; `traceGaussSum_eq_sum_units` (proved) |
| Norm lift `η ∘ N` | I §1.1; II (2.1) | Definition | `normLift`; `normLift_normLift` (proved) |
| Transitivity of the trace in Gauss sums | I Lemma 8; III Theorem C | Formalized | `traceGaussSum_traceLift` |
| Every nontrivial `ψ` is `ψ₀(c ·)` for a unique `c` | I §1.1; LO §2 | Formalized | `existsUnique_eq_mulShift_traceChar` |
| Galois action on Gauss sums | I Lemma 2.2(a); II Lemma 2.2(a); III Lemma 2.1(c); LO Lemma 2.1(b) | Formalized | `map_traceGaussSum`, `map_traceGaussSum_eq_pow`, `StickelbergerData.exists_ringEquiv_pow` |
| `G_ψ(ρ^q) = G_ψ(ρ)`, `G_{ψ₀}(ρ^p) = G_{ψ₀}(ρ)` | I Lemma 2.2(b); II Lemma 2.2(b); III Lemma 2.1(b); LO Lemma 2.1(b) | Formalized | `traceGaussSum_pow_card`, `traceGaussSum_traceChar_pow` |
| Scaling `G_{ψ(c ·)}(ρ) = ρ(c)⁻¹ G_ψ(ρ)` | I Lemma 2.2(c); II Lemma 2.2(c); III Lemma 2.1(a); LO Lemma 2.1(a) | Formalized | `traceGaussSum_mulShift` |
| Absolute value; `G_ψ(1) = -1` | I Lemma 2.2(d); II Lemma 2.2(d); III Lemma 2.1(d); LO Lemma 2.1(c) | Formalized | `traceGaussSum_mul_conj`, `traceGaussSum_one` |
| Hasse–Davenport lifting relation | I Proposition 5.5, Lemma 8; II Lemma 2.2(e); III Theorem C | Formalized | `neg_traceGaussSum_normLift` |
| Hasse–Davenport product formula | II Lemma 2.2(e); III Theorem C | Assumed | `HasseDavenportProduct`; `HasseDavenportProduct.prod_traceGaussSum` (proved) |
| Pure Gauss sums, subfield of index two | I Lemma 8.1; II Proposition 7.1; III Lemma 3.1 | Formalized | `traceGaussSum_of_finrank_eq_two`, `traceGaussSum_of_finrank_eq_two_of_charTwo`, `traceGaussSum_of_finrank_eq_two_of_odd` |
| Stickelberger's evaluation, semiprimitive case | the general form of the previous row | Formalized | `traceGaussSum_semiprimitive` |
| Teichmüller character `ω`, prime `𝔓`, valuation `v_𝔓(p) = 1` | I §2.1; II §2.1; III §2.3; LO §2 | Definition | `StickelbergerData`, `StickelbergerData.val`; existence `StickelbergerData.exists_of_isPrime` (proved) |
| `ω` generates the character group | I §2.1 | Formalized | `StickelbergerData.orderOf_ω`, `StickelbergerData.exists_eq_zpow_neg` |
| Stickelberger's theorem, `v_𝔓(G(ω^{-a})) = s_p([a]_M)/(p-1)` | I Lemma 2.1, (11.1); II Lemma 2.1; III Theorem 2.3; LO Lemma 2.2 | Assumed for `ψ₀`; the rest proved | `StickelbergerFactorization`; `.val_traceGaussSum` (every `ψ`), `.val_traceGaussSum_eq_sum_fract`, `.multiplicity_traceGaussSum` |
| Primes above `p`; ideals determined by valuations | I Lemma 2.4(b), proof; II Lemma 2.4(b); LO Lemma 2.2, proof | Formalized | `StickelbergerData.exists_eq_comap`, `StickelbergerData.span_singleton_eq_iff_val` |
| Stickelberger's congruence | II Proposition 2.5(b) | Assumed | `StickelbergerCongruence` |
| Cyclic shift of digits; digit sum as a sum of fractional parts | I Lemma 2.1, second equality, Lemma 2.5(a); III Lemma 2.2(a),(b) | Formalized | `Nat.digit_pow_mul_mod`, `Nat.sub_one_mul_sum_pow_mul_mod`, `sum_fract_pow_mul_div`, `residueDigitSum_mul_left` |
| Complement formula | I Remark 11.2; II Lemma 2.7(a); III Lemma 2.2(b); LO Lemma 2.3(a) | Formalized | `residueDigitSum_add_neg` |
| `s_p(x) ≡ x` modulo `p - 1` | I Lemma 2.4(c); II Lemma 2.4(c) | Formalized | `residueDigitSum_modEq` |
| Adding one; blocks of digits | I §11.3, (F1), and inside (F4) | Formalized | `Nat.sum_digits_succ_add`, `Nat.sum_digits_add_pow_mul` |
| Hermite's identity, distribution relation | I Lemma 2.5(c), proof; II Lemma 2.7(b); III Lemma 2.2(c); LO Lemma 2.3(b) | Formalized | `Int.sum_fract_add_div`, `Int.sum_fract_sub_half_add_div` |
| `B_{1,λ} = C⁻¹ ∑ λ(v) v` | I §2.3; II §2.4; III §2.5; LO §2.3 | Definition | `bernoulliOne`; `bernoulliOne_eq_sum_units`, `bernoulliOne_eq_zero_of_even` (proved) |
| `B_{1,λ} ≠ 0` for odd primitive `λ` | I Lemma 2.7; II Lemma 2.8; III Lemma 2.5; LO Lemma 2.4 | Assumed; discharge: proved | `OddBernoulliNonvanishing`; `oddBernoulliNonvanishing` |
| `L(0, λ) = -B_{1,λ}` | the proof of the previous row | Formalized | `LFunction_zero_eq_neg_bernoulliOne` |
| Euler factors at omitted primes | II Lemma 2.8, proof; III Lemma 2.5; LO Lemma 2.4, proof | Formalized | `bernoulliOne_eq_mul_prod`, `OddBernoulliNonvanishing.bernoulliOne_ne_zero_iff` |
| Local components of a character | I §1.9 | Definition | `crtComponent`; `prod_changeLevel_crtComponent`, `crtComponent_prod_changeLevel`, `conductor_eq_prod_conductor_crtComponent`, `apply_neg_one_eq_prod_crtComponent` (proved) |
| Fourier coefficients on `(ℤ/D)ˣ` | I §2.3; LO §2 | Definition | `unitFourierCoeff`; `eq_sum_unitFourierCoeff`, `unitFourierCoeff_mul_left` (proved) |
| Orthogonality | I Lemma 2.11; II Lemma 2.10 | Formalized | `conductor_dvd_of_unitFourierCoeff_ne_zero` |
| A subgroup is the intersection of kernels of characters | I Proposition 7.2, proof | Formalized | `mem_iff_forall_dirichletCharacter` |

### Local part

| Source result | Used by | Status | Lean |
|---|---|---|---|
| Normalized valuation `v_K`; `𝒪_K`, `𝔭_K^m` | DB §2.1 | Definition | `normalizedValuation`, `primeZPow`; `zero_le_normalizedValuation_iff`, `mem_maximalIdeal_pow_iff`, `exists_normalizedValuation_eq`, `eq_normalizedValuation` (proved) |
| Unit filtration `U_K^m` | DB §2.1 | Definition | `unitFiltration`; `mem_unitFiltration_zero`, `mem_unitFiltration_of_pos` (proved); `relIndex_unitFiltration`, `relIndex_unitFiltration_zero` (proved) |
| `U_K = μ_{q-1}(K) × U_K^1`, `K^× = ϖ^ℤ × U_K`; reduction injective on `μ_n`, `p ∤ n` | DB §2.1, (3.1), beginning of §3 | Formalized | `existsUnique_eq_zpow_mul_rootsOfUnity_mul`, `eq_one_of_pow_eq_one_of_mem_unitFiltration` |
| `e(L/K)`; tame extensions | DB §2.1 | Definition | `ramificationIdx`, `IsTame`; `ramificationIdx_pos`, `normalizedValuation_algebraMap`, `exists_card_residueField_eq_pow`, `ramificationIdx_mul_ramificationIdx`, `isTame_iff_of_tower` (proved) |
| Finite extensions of local fields are local fields; Galois invariance of `v_L`; composita of tame extensions | DB §2.1, (3.2), Proposition 3.4, proof | Formalized | `exists_isNonarchimedeanLocalField`, `normalizedValuation_algEquiv`, `IsTame.of_sup_eq_top` |
| Tame traces and norms | DB Lemma 2.1, (2.1) | Formalized, more general (norm statements for every finite extension) | `IsTame.map_trace_primeZPow`, `exists_norm_one_add_eq`, `map_norm_unitFiltration_le` |
| Conductor exponent `a(χ)`; `d(χ) = max(a(χ) - 1, 0)` | DB §2.2 | Definition | `IsSmooth`, `conductorExponent`, `depth`; `isSmooth_iff_continuous`, `IsSmooth.mul`, `IsSmooth.inv`, `conductorExponent_le_iff`, `conductorExponent_inv`, `conductorExponent_mul_le` (proved) |
| Depth of a product of characters of different depths | DB Lemma 2.2 (D2), characters only | Formalized | `conductorExponent_mul_of_ne` |
| Level of an additive character | DB §2.3 | Definition | `HasLevel`, `level`; `HasLevel.level_eq`, `exists_hasLevel_iff`, `exists_hasLevel_one`, `HasLevel.mulShift` (proved) |
| `ψ_K` has level one for `K/F` tame | DB §2.3, before (2.3) | Formalized, more general (any level of ψ, any tame extension) | `IsTame.hasLevel_traceLift` |
| Tate's formula, as a definition | DB (ε2) | Definition | `unitQuotientSum`, `tateGaussSum`, `tateEpsilon`; `unitQuotientSum_eq_sum`, `tateEpsilon_eq_tateGaussSum`, `tateEpsilon_of_conductorExponent_eq_zero`, `tateEpsilon_ne_zero`, `norm_tateEpsilon` (proved) |
| Change of additive character, `s = 1/2`, characters only | DB (ε4) | Formalized | `tateEpsilon_mulShift` |
| Leading elements | DB §2.3, before Proposition 2.5 | Definition | `IsLeadingElement`; `exists_isLeadingElement`, `IsLeadingElement.normalizedValuation_eq`, `IsLeadingElement.isLeadingElement_iff`, `exists_character_of_isLeadingElement` (proved) |
| Stationary phase | DB Proposition 2.5(i) | Formalized, more general (any level of ψ) | `tateEpsilon_eq_unitQuotientSum` |
| Deligne's twisting formula for characters | DB Proposition 2.5(ii) | Formalized | `conductorExponent_mul_of_le_half`, `IsLeadingElement.mul_of_le_half`, `tateEpsilon_mul_of_le_half` |
| Leading elements under tame norms | DB Lemma 2.6(i) | Formalized, more general (pointwise formula for every finite extension) | `normPullback` (definition); `IsSmooth.normPullback`, `IsTame.depth_normPullback`, `normPullback_apply_eq`, `IsTame.isLeadingElement_normPullback` |
| `θ_L` trivial on `U_L^1` if `a(θ) ≤ 1` | DB Lemma 2.6(ii) | Formalized | `normPullback_apply_eq_one` |
| `E = F(t)`, `t^n = ϖ` | DB beginning of §3, (3.1) | Formalized | `irreducible_X_pow_sub_C_of_normalizedValuation_eq_one`, `finrank_eq_of_pow_eq_uniformizer`, `ramificationIdx_eq_of_pow_eq_uniformizer`, `card_residueField_eq_of_pow_eq_uniformizer`, `normalizedValuation_eq_one_of_pow_eq_uniformizer`, `isTame_iff_of_pow_eq_uniformizer`, `isGalois_and_exists_generator_of_pow_eq_uniformizer`, `map_algebraMap_unitFiltration_le` |
| `Tr(t^{-1}) = Tr(t^{-2}) = 0` | DB Proposition 4.2(ii), proof | Formalized, more general (every `t^j` with `n ∤ j`) | `trace_zpow_eq_zero_of_pow_eq_uniformizer` |
| Characters with prescribed values | DB Construction 3.1(a),(b) | Formalized | `exists_character_of_isLeadingElement`, `existsUnique_character_extension` |
| Statements about representations of `W_F` | DB Lemmas 2.2 (D1), (D3), 2.3, 2.4, 2.7, 2.8; (ε1), (ε5) | Not formalized | |
| Dependence on `s` | DB (ε3), (2.3) | Not formalized | |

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
- **Valuations of local fields** are additive, with values in `WithTop ℤ`, and `v_K(0) = ⊤`.
- **`1 + x`.** Statements about `θ(1 + x)` quantify over the unit `u = 1 + x`.
- **Rounding.** `⌊a/2⌋` and `⌈a/2⌉` are `a / 2` and `(a + 1) / 2` in `ℕ`; `⌈m/e⌉` is a ceiling in `ℚ`.
- **Level of `ψ`.** The paper takes level one in DB §2.3 from "Standing conventions" on. Lean allows any
  level `ℓ`; a leading element then has valuation `ℓ - a(θ)`.
- **Depth of a character** is defined as `a(θ) - 1` in `ℕ`. The paper defines depth by the upper
  numbering and derives this formula from class field theory.
- **Local constant.** `tateEpsilon θ ψ` is the value at `s = 1/2`. It is defined by Tate's formula, for
  unramified `θ` too; nothing is claimed about the functional equation.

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
| `v_K`, `U_K^m`, `𝔭_K^m` | `𝓋[K]`, `𝒰[K] m`, `𝔭[K] m` |
| `q_K` | `Nat.card 𝓀[K]` |
| `a(θ)`, `d(θ)` | `conductorExponent θ`, `depth θ` |
| `ψ_L = ψ ∘ Tr`, `θ_L = θ ∘ Nm` | `traceLift L ψ`, `normPullback L θ` |
| `ε_K(θ)` | `tateEpsilon θ ψ_K` |
