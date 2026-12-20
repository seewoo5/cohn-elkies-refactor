# Refactoring notes

Working log for the refactoring of `SpherePacking.lean` (OpenAI ten-proofs, commit `94bc0fe`,
55,616 lines, 2,218 declarations, no `sorry`, standard axioms) following `RefactoringPlan.md`.
The references used are the report (`ten-proofs-oai.pdf`, Chapter 1 and Appendix A), the
walkthrough notes (`reasoning-walkthroughs.pdf`, Chapter 1) and the two blog posts.

## 0. Starting point (measured on the original file)

| Quantity | Value |
|---|---|
| Lines | 55,616 (2,822 blank; no docstrings, no comments) |
| Lines of length ≤ 60 characters | 49,979 (90 %) |
| Declarations | 2,218 (1,807 theorems, 375 defs, 10 structures, 20 instances) |
| Theorems never used elsewhere in the file | 69 (1,037 lines) |
| Theorems used exactly once | 1,127 (34,566 lines) |
| Longest declaration | `horizontalStrip_norm_extension_majorization` (271 lines) |

Names of the report that were *not* formalized: the Schwartz/radial reduction of §2.1 for `L¹`
eigenfunctions, Proposition 3.1 in its general form (both eigenvalues, no sign hypothesis),
Proposition 3.7 for `L¹` functions, the self-Fourier function `f₀`, the constants `A₊(d)`,
`A₋(d)`, Theorem 1.2, and Appendix A.

## 1. Step 1 — the golfed single file `SpherePackingRefactored.lean`

(filled in as the work progresses)

### 1.0 Result in numbers (final state, 2026-09-20)

| | lines |
|---|---|
| original `SpherePacking.lean` | 55,616 |
| `CohnElkies/` after golfing, before the new theorems (Step 1, 52 modules) | 24,242 (−56 %) |
| `CohnElkies/` at the end of Step 3 (53 modules, including the new material: `SignUncertainty/*` ≈ 2,350 lines, `UpperBound/SelfFourier` ≈ 220, Propositions 3.1/3.7; 2026-09-14) | 24,647 |
| final `CohnElkies/` (61 modules; adds Appendix A ≈ 890 lines, the Cohn–Gonçalves existence theorem ≈ 1,340 lines, the general Poisson principle and (22) ≈ 470 lines, the conformal transfer strip ↔ half-plane and the report's proof of Lemma 3.2 ≈ 500 lines, §1.6, §7) | 27,265 |
| final `CohnElkiesForMathlib/` (22 modules; adds `coth`, the compact-support theorem, weak sequential compactness, the no-concentration lemma, Gauss's digamma integral, subharmonic functions and the half-plane Poisson principle, the right invariance of Haar measures on compact groups ≈ 1,280 lines) | 4,585 |
| total (single file `SpherePackingRefactored.lean`, assembled from both) | 32,199 (−42 %) |

Excluding the newly formalized material (≈ 7,800 lines: both signs of Propositions 3.1/3.7, `f₀`,
the `L¹` theory, Appendix A, the existence of extremizers, the Poisson principles and (22)), the
refactored code is ≈ 56 % shorter than the original. The whole library compiles with the lakefile options
(`maxSynthPendingDepth = 3`, Mathlib's standard linter set) under the default `maxHeartbeats`,
with no `set_option backward.*`, no `sorry`, no axiom beyond `propext`, `Classical.choice`,
`Quot.sound`. After the cleanup pass (§2.3) the only warnings left are the five `sorry`s of the
comparator challenge file (by design) and three `linter.unnecessarySeqFocus` hits in
`Parameters.lean`, where the suggested `(tac1; tac2)` does not work because `simp` already closes
one of the two `Complex.ext` goals. The lakefile option
`maxSynthPendingDepth = 3` (inherited from the original project) is still needed by at least one
proof (`SignUncertainty/SchwartzFamily.lean`); it is applied by `lake build` but not by a bare
`lake env lean <file>`. The single file is the library `SpherePackingRefactored`
(`lake build SpherePackingRefactored`), assembled by the scratchpad script `assemble.py` from the
modules in topological order, each wrapped in a named section.

### 1.1 Method

The refactoring was carried out on a modular copy of the file and the single file
`SpherePackingRefactored.lean` is assembled from the modules at the end (Step 2 modules are
therefore the primary artefact; the single file is their concatenation with imports removed).

1. *Mechanical split.* The original file was cut at (balanced) section boundaries into 52
   modules forming an import chain; each cut reproduces the exact scope stack (namespaces,
   sections, `open`/`variable`/`set_option` commands in force) so the modules compile with no
   change of meaning. Verified by a full build.
2. *Mechanical reformatting.* A conservative line joiner rewrote the ~65-column source to
   100 columns (mathlib width), joining continuation lines only where a newline is not
   syntactically significant (not inside `by`/`=>`/`calc`/structure-instance blocks, not into
   `·` bullets or `|` alternatives, not after `let`/tactic combinators). Every module was
   re-checked with `lake env lean`. Effect: 56,056 → 40,011 lines (−28 %) with unchanged proofs.
3. *Global scripted pass.* Renaming table (see §1.2), `Real.pi → π`, `Complex.I → I`,
   `Real.sqrt → √`, and iterated deletion of declarations that are never used.
4. *Per-module golfing* by parallel agents with a fixed contract: declarations used by later
   modules keep their name and statement, everything else may be inlined, merged or removed;
   proofs are golfed; Mathlib lemmas replace local reproofs; plus/minus duplicates become
   statements generic in the polynomial `P`.
5. *Semantic changes* (two-sign generalization of Proposition 3.1/3.7, generic polynomial `P`
   and `f₀`, digamma via Mathlib, new statements of §1.6), then module reorganization,
   `mathlib-quality:cleanup`, and the blueprint.

### 1.2 Renaming table (report notation ↔ Lean)

Lean 4 identifiers cannot contain `λ` (a keyword), `₊`, `₋`, or superscripts, and single
letters such as `A`, `B`, `Q`, `b`, `v`, `V`, `E` occur as bound variables in hundreds of
declarations. Hence: `ℓ` stands for `λ = d/2`; `Aε`, `Bε`, `Qε`, `a₀ε`, `bε` for the
ε-dependent parameters; `PPlus`/`PMinus`/`fPlus`/`fMinus` for `P₊`/`P₋`/`f₊`/`f₋` (with the
notations `P₊`, `P₋`, `f₊`, `f₋`, `f₀` available for statements; these notations were dropped later).
The renaming was completed on 2026-10-13 (§11). Definitions renamed globally
(theorem names were renamed module by module, see the per-module notes):

| Report | Original Lean name | New Lean name |
|---|---|---|
| LP_d (3) | `linearProgram` | `LP` |
| a₀ (34) | `shortCutoff` | `a₀ε` |
| A (34) | `shortEndpoint` | `Aε` |
| B (34) | `shellLocation` | `Bε` |
| Q (34) | `shellWeight` | `Qε` |
| b(a) (34) | `shortMargin` | `bε` |
| β (34) | `beta` | `β` |
| w_s (35) | `shortShellDensity` | `w_s` |
| w_B (35) | `positiveShellDensity` | `w_B` |
| h_ε (36) | `mellinShellPhase` | `h_ε` |
| h_ε(iu) (real) | `realHyperbolicShellPhase` | `h_εI` |
| P₊ (38) | `plusPolynomial` | `PPlus` |
| P₋ (38) | `minusPolynomial` | `PMinus` |
| E_λ(t) (38) | `saddleEnvelope` | `E` |
| X_{f₊}(t) (38) | `plusSaddleSpectrum` | `XPlus` |
| X_{f₋}(t) (38) | `minusSaddleSpectrum` | `XMinus` |
| E_λ in the variable z = λ − it | `saddleMellinEnvelope` | `mellinEnvelope` |
| M_{f₊}(z) | `plusSaddleMellinData` | `MPlus` |
| M_{f₋}(z) | `minusSaddleMellinData` | `MMinus` |
| f₊(r) (38) | `plusSaddleProfile` | `fPlus` |
| f₋(r) (38) | `minusSaddleProfile` | `fMinus` |
| x ↦ f₊(|x|) | `plusSaddleFunction` | `fPlusFun` |
| x ↦ f₋(|x|) | `minusSaddleFunction` | `fMinusFun` |
| f₊(0) = f₋(0) (42) | `saddleOriginValue` | `originValue` |
| ψ = Γ'/Γ | `saddleDigamma` | `digamma` |
| v(u) (44) | `saddleLogRadius` | `logRadius` |
| R_{ε,d} (Thm 4.1) | `saddleSourceRadius` | `R_ε` |
| u_* (43) | `saddleSmallRadiusStarOrdinate` | `u_star` |
| r_* = e^{v(u_*)} | `saddleSmallRadiusStar` | `r_star` |
| N (Lemma 4.10) | `saddleSmallResidueTruncation` | `N_ℓ` |
| y = π e^{2h₁'} r² (Lemma 4.10) | `saddleSmallRadiusVariable` | `y_r` |
| A_{λ,n} (78) | `plusSaddleSmallRadiusCoefficient` | `A_ℓn` |
| h₁' (Lemma 4.10) | `saddleShellDerivativeOne` | `h₁'` |
| θ = π(1+σ)/2 (15) | `stripAngle` | `θ` |
| P_σ (15) | `stripPoissonKernel` | `P_σ` |
| M_σ (15) | `stripBottomMass` | `M_σ` |
| h_λ (14) | `lowerGammaBoundaryLog` | `h_ℓ` |
| H_σ (18) | `lowerStripPoissonMajorant` | `H_σ` |
| h_{λ,D} (Lemma 3.2) | `lowerGammaBoundaryCapped` | `h_ℓD` |
| f_T (Lemma 3.3) | `lowerRiemannLog` | `f_T` |
| K_λ (holomorphic Poisson kernel, blog) | `stripHolomorphicPoissonKernel` | `K_ℓ` |
| K̃_λ | `stripRegularizedHolomorphicPoissonKernel` | `K'_ℓ` |
| W[b] | `stripRegularizedOuter` | `W_b` |
| W_D = W[h_{λ,D}] | `lowerStripCappedGammaOuter` | `W_D` (removed 2026-09-16: the general `W_b` is used directly) |
| μ_{λ,η} (37) | `upperGammaMeasureDensity` | `μ_ℓ` |
| V_γ (48) | `upperGammaVariance` | `V_γ` |
| third moment of μ_{λ,η} (48) | `upperGammaThirdMoment` | `M₃_γ` |
| V(u) (44) | `saddleSourceGaussianVariance` | `V_u` |
| S_d | `radialSurfaceArea` | `sphereArea` |
| ‖g‖₁ | `radialL1Mass` | `L1norm` |
| φ (12) | `normalizedRadialLogProfile` | `φ_g` |
| Z (12) | `normalizedRadialMellinStrip` | `Z_g` |
| X_f (8), complex argument | `radialMellinStrip` | `X_f` |
| m_λ (10) | `mellinMultiplier` | `m_ℓ` |
| v(u) with real λ | `saddleSourceStationaryLogRadius` | `v_ℓ` (`vℓ` until 2026-10-13) |
| anti-self-Fourier witness (Thm 3.8) | `AntiFourierWitness` | `AntiSelfFourierWitness` |
| α_ε = lim R_{ε,d}/√d (84) | `limitingSaddleRadius` | `α_ε` |
| z = λ(1+u) − iλT | `saddleSourceMellinContour` | `z_contour` |
| e^{L_u(T)} (46) | `saddleSourceCenteredEnvelope` | `expL` |
| G_{λ,η} (45) | `upperGammaCenteredPhase` | `G_ℓη` |
| L_u (46) | `saddleSourceCenteredPhase` | `L_u` |
| D_γ (45) | `upperGammaDamping` | `D_γ` |
| D_u (47) at u = 1 + δ | `upperSaddleDamping` | `D_uδ` (`D_u` until 2026-10-13; `D_u` is now the version in `u`, see §11) |
| D_s (49) | `upperShortShellDamping` | `D_s` |
| D_B (49) | `positiveShellDamping` | `D_B` |
| V_s (49) | `upperShortShellVariance` | `V_s` |
| V_B (49) | `upperPositiveShellVariance` | `V_B` |
| M₃ (48) | `upperSaddleThirdMoment` | `M₃` |
| X_f(t) (8) | `radialMellinFrequency` | `X_fℝ` |

### 1.3 Differences from the report that were kept (proof arguments)

The formalized proofs follow the report's strategy; where the original Lean file proved a step by
a different argument, that argument was kept (rewriting it would not make the file more readable).
The blueprint (Step 3) has a chapter "Report versus formalization" with the precise statements;
the list:

- **Lemma 3.2, interior bound (no longer a difference since 2026-09-19).** The report maps the
  strip to the upper half-plane and applies the Poisson principle to `log|Z|`; this is now the
  proof of the Poisson principle for the strip (`norm_le_exp_integral_P_σ_of_strip` in
  `CohnElkies/LowerBound/CappedMajorization.lean`, §7), on top of a subharmonic-function library
  and the half-plane Poisson principle in `CohnElkiesForMathlib/Analysis/Complex/`. The earlier
  proof, which stays on the strip — the holomorphic Poisson integral `W_b` of the boundary datum
  and a Phragmén–Lindelöf maximum principle for a horizontal strip applied to `e^{-W_b} Z`
  (`PhragmenLindelof.horizontal_strip_norm_extension` in
  `CohnElkiesForMathlib/Analysis/Complex/PhragmenLindelof.lean`, where only the *modulus* of the
  function is assumed to extend continuously to the closed strip; Mathlib's
  `PhragmenLindelof.horizontal_strip` needs `DiffContOnCl`) — is kept as an alternative proof in
  the leaf module `CohnElkies/LowerBound/PhragmenLindelofMajorization.lean`
  (`norm_le_exp_integral_P_σ_of_strip_of_isBigO`, for Phragmén–Lindelöf growth instead of
  boundedness; `norm_le_exp_integral_P_σ_of_strip_phragmenLindelof`,
  `norm_Z_g_le_exp_integral_of_cap_phragmenLindelof`). Lemma 3.2's capped bound is the instance
  with the capped majorant `h_{λ,D}`, and the uncapped bound is recovered by dominated convergence
  in `D`.
- **Lemma 3.3 (one-sided).** Only the upper half of the two-sided Riemann-sum estimate (19) is
  proved, with a unified error term for even and odd `d` (`LowerBound/CenteredMax*.lean`).
- **Lemma 3.5 (single tail majorant).** Instead of integrating the bounds (24), (25) separately
  over `|s| ≤ Bλ` and `|s| > Bλ`, the two are averaged into one inverse-quadratic majorant
  `exp H_σ(λS) ≤ C e^{-γλ} (1+|S|)^{-2}` (`LowerBound/CappedMajorant.lean`, `LowerBound/Main.lean`).
- **Lemma 4.8 / Corollary 4.9 (strict inequality instead of asymptotic).** The saddle-point lemmas
  conclude with the uniform strict bound `|I_{λ,P}(u) - P(iu)√(2π/(λV(u)))| < |P(iu)|√(2π/(λV(u)))`
  on the stated ranges, which is what the sign conclusions need, rather than the full relative
  asymptotic; the radius coverage uses continuity of `v` and the intermediate value theorem, not
  strict monotonicity (`UpperBound/SaddleTails*.lean`, `UpperBound/Coverage.lean`).
- **Lemma 4.10 (positivity form).** The residue truncation is stated as the two bounds
  `e^y |S_N(y) - e^{-y}| < ½`, `e^y |𝓡_λ(r)| < ½` uniformly on `0 ≤ r ≤ r_*`, whose sum gives
  `f₊(r)/f₊(0) > 0`, instead of the relative asymptotic (82) (`UpperBound/SmallRadius*.lean`).
- **Lemma 3.4 / equation (22).** The digamma log-moment identity (22) is not used: the limit
  `lim_{σ↑1} J_σ` is computed through a Frullani/Wallis-kernel integral
  (`integral_poissonLogistic_mul_wallisPhaseKernel`, `LowerBound/LimitingDensity.lean`), and the
  endpoint expectation is normalized so that the limiting value reads `log(π/2) − 1`
  (`limitingPoissonEndpointExpectation_eq_log_pi_div_two_sub_one`); the conclusion (23) is the same.
- **Theorem 1.1, upper half.** The `limsup ≤ √(e/2π)` half is not a separate theorem: it is fused
  with the lower bound in the sandwich argument of `Asymptotics/Framework.lean`
  (`sharpQuotient_of_uniform_lower_and_ordered_upper`).
- **Cohn–Elkies bound.** The report cites `Δ_d ≤ LP_d` as an external input; the formalization
  proves it (`SpherePacking/CohnElkiesBound.lean`, via Poisson summation and the reduction to
  periodic packings from the Sphere-Packing-Lean project).
- **Stirling input.** Mathlib has Stirling's formula for `n!` but not for `Real.Gamma`; the
  asymptotics of `v_d^{1/d} √d` are therefore derived from `Stirling.tendsto_stirlingSeq_sqrt_pi`
  through an even/odd split in `d` (`Asymptotics/Stirling.lean`).
- **Rotational average.** The report writes `ℛf(x) = ∫_{O(d)} f(Ux) dU`, and so does the
  formalization (`rotationalAverage`). Until 2026-09-20 it used `∫_{O(d)} f(U⁻¹x) dU`, inherited
  from the original file, because the rotation invariance of that form only needs the *left*
  invariance of the Haar measure; the `Ux` form needs its *right* invariance, which holds because
  compact groups are unimodular and is now proved in
  `CohnElkiesForMathlib/MeasureTheory/Measure/Haar/Compact.lean`. See §5.1 and §8.
- **Radial reduction.** The passage from unrestricted to radial admissible functions (report §2.1)
  is done by averaging over the Haar probability measure of `O(d)` exactly as in the report
  (`Radialization.lean`, `Admissible/Radialization.lean`); no change.

### 1.4 Parameter choices

The original file used larger safety margins than the report (§4, equation (34)): `a₀ = ε³`
instead of `ε²`, `A = 10 log(1/ε)` instead of `log(1/ε)`, `b(a) = 1 − 10ε(1+a)` instead of
`1 − 2ε(1+a)`, and the residue cutoff `N = ⌈20 log λ⌉` instead of `⌈log λ⌉` (Lemma 4.10). After the
main refactor each of the four was switched to the report's value, one at a time (on an isolated
copy, then merged): **all four go through**, and the final code uses exactly the report's
parameters (`CohnElkies/Parameters.lean`, `N_ℓ` in `UpperBound/SmallRadius.lean`):

| quantity | report | Lean (now) | what the old margin had been used for |
|---|---|---|---|
| `u_*, u₀, U, B, Q, β`, window exponent `1/12` | as in (34)/(43) | same | — |
| `N` (Lemma 4.10) | `⌈log λ⌉` | same | `(1/2)^{N+1} ≤ e^{-10 log λ}` in the factorial-tail majorant; with `N ≥ log λ` the majorant is `exp(3C − log λ/8)`, still `→ 0` because the window costs only `λ^{3/8}` |
| `a₀` | `ε²` | same | only `a₀ → 0` and the ratio of Lemma 4.6 (`1/a₀` against the Gaussian `e^{-x²/8}`) |
| `A` | `log(1/ε)` | same | only `A → ∞`, `ε(1+A) → 0` and `e^{εA/2}` in the ratio of Lemma 4.6 |
| `b(a)` | `1 − 2ε(1+a)` | same | the damping margin of Lemma 4.2/(54): `b(a) e^{(u−1)a} cosh(ua)/cosh a ≤ 1 − cε`; with the report's taper `c = 4` is false near `a = 0`, so the absolute constant is `c = 2` (the report only says "absolute constants `ε₀, c, C`"), and the constants derived from it were adjusted downstream (`2ε D_γ ≤ D_u`, `V_s ≤ (1−2ε) V_γ`, `εℓ/(4e)` in the damping bound, the cubic-window constants, the negative-contour Gamma majorant) |

Changed modules: `Parameters`, `UpperBound/{WallisRadius, ShellEstimates, SaddleDamping,
SaddleContour, SaddleTails, GaussianError, SmallRadius}` (−163/+164 lines); no statement used
outside these modules changed; the limiting radius constant `1/π` is untouched.

### 1.5 Mathlib reuse

Hand-rolled material replaced by Mathlib (details per module in the golfing notes below):

- **Special functions.** `Real.digamma` (the file defined `saddleDigamma` as `(log ∘ Γ)'` and
  reproved its properties), `Real.Gamma_nat_add_one_add_half`, `Real.Wallis`
  (`Real.Wallis.W`, `Real.Wallis.tendsto_W_nhds_pi_div_two` for the radius normalization),
  `Stirling.tendsto_stirlingSeq_sqrt_pi`, `Stirling.log_stirlingSeq_formula`,
  `Real.log_two_gt_d9`, `Real.isLittleO_log_id_atTop`, `Real.one_lt_cosh`, `Real.cosh_le_cosh`.
- **Fourier analysis.** `fourier_gaussian_innerProductSpace`, `Real.fourier_comp_linearEquiv`
  usage pattern (candidate for Mathlib), `UnitAddTorus.mFourierCoeff_eq_integral`,
  `UnitAddTorus.integral_preimage`, `QuotientAddGroup.isOpenQuotientMap_mk`,
  `IsOpenQuotientMap.piMap` (Poisson summation on the torus).
- **Complex analysis.** `hasDerivAt_ofReal_cpow_const`, `Complex.re_add_im`, `Complex.exp_conj`,
  `RCLike.re_to_complex`; the strip maximum principle is structured along
  `PhragmenLindelof.horizontal_strip`.
- **Measure theory / integration.** `integral_gaussian`, `integral_add_compl`,
  `setIntegral_mono_set`, `integral_sub_left_eq_self`, `Measure.integral_comp_mul_left`,
  `integral_eq_zero_iff_of_nonneg`, `integral_re`/`integral_im`, `Integrable.of_bound`,
  `Integrable.congr`, `Measure.haarMeasure_self`, the `IsHaarMeasure`/`IsProbabilityMeasure`
  instance paths on `O(d)`.
- **Sphere packings / lattices.** `measure_ball_pos`, `measure_ball_lt_top`,
  `Measure.finite_const_le_meas_of_disjoint_iUnion`, `ZSpan.setFinite_inter`, `ZLattice.rank`,
  `Homeomorph.smulOfNeZero`, `Measure.addHaar_ball`, `Metric.finite_isBounded_inter_isClosed`.
- **Asymptotics / topology.** `IsBigO.of_bound`, `Filter.Tendsto.congr'`,
  `Tendsto.atTop_div_const`, `Real.pow_rpow_inv_natCast`, `Real.exp_half`, `Real.sqrt_div`,
  `Convex.linear_preimage`, `abs_le_one_iff_mul_self_le_one`.

Material with **no** Mathlib counterpart, kept in the project and marked as Mathlib candidates
(Step 2 moves them to `CohnElkiesForMathlib/`): Stirling asymptotics for `Real.Gamma`, the
`ENat`-valued infinite sum API, the Phragmén–Lindelöf principle for a strip with a merely
continuous modulus, the Poisson kernel of a strip, the Fourier transform under a linear
equivalence, convolution of symmetric decreasing functions, Poisson summation for a general
lattice with Schwartz functions.

### 1.6 Newly formalized statements

- **Radial reduction (report §2.1) and the non-radial admissible class.** On the owner's request the
  class `Admissible` lost its `radial` field: it is now the report's `𝒜_d` (the comparator's
  `PackingBounds.FullAdmissible`), the radial subclass is `RadialAdmissible`, and the module
  `CohnElkies/Admissible/Radialization.lean` proves that the rotational average `Admissible.radialize f`
  of an admissible function is radial admissible with the same `f(0)/𝓕f(0)` and remains nonpositive
  outside any ball where `f` is (`radialize_nonpos_of_le_norm`), hence `LP_eq_radial`; Theorem 3.8
  and Theorem 1.1 are stated for all of `𝒜_d`. Details and the rename table: §5.
- **Two-sign lower bound (Propositions 3.1 and 3.7, Schwartz case).** The original file's
  `AntiSelfFourierWitness d R` (real radial Schwartz `f ≠ 0`, `𝓕 f = -f`, `f 0 = 0`, `f ≥ 0` outside
  the ball of radius `R`) is now a special case of
  `RadialEigenfunction d ς` (`ς : ℤˣ`, fields `real`, `radial`, `ne_zero`,
  `fourier_eq : 𝓕 g = (ς : ℂ) • g`, `zero : g 0 = 0`), and the whole Mellin-strip chain of §3 is
  stated for it (the eigenvalue enters only through `∫ g = 𝓕 g 0 = ς g 0 = 0` and `|ς| = 1` in the
  bottom-boundary identity (17)). New theorems in `CohnElkies/LowerBound/Main.lean`:
  `exists_interior_mass_bound` (Proposition 3.1: `∃ C γ > 0, ∀ᶠ d, ∀ ς g, ∫_{‖x‖<c√d} |g| ≤
  C e^{-γ d} ‖g‖₁` for `0 < c < π⁻¹`), `eventually_not_nonneg_outside` (Proposition 3.7 for
  Schwartz eigenfunctions of either sign), and the identity (13)
  `setIntegral_Iic_abs_logProfile : ∫_{v ≤ 0} |φ_g| = (∫_{‖x‖<R} |g|)/‖g‖₁`
  (`LowerBound/LogProfile.lean`); the former `uniformAntiFourierSignRadius` is a two-line corollary.
- **Generic saddle polynomial and the self-Fourier function `f₀` (Lemma 4.3, Corollary 4.9 for
  `P₀`).** The upper construction is now stated once for a polynomial `P` with the hypotheses
  actually used: `IsSaddlePolynomial ε P` (entire, `‖P z‖ ≤ (1+|β|)(1+‖z‖)³`,
  `conj (P z) = P (-conj z)`) and, on the saddle range `u ≥ u₀`, `SaddleRangeBounds P u₀`
  (`0 < ‖P(iu)‖`, `‖P(T+iu) − P(iu)‖ ≤ C(|T|+|T|³)‖P(iu)‖`); the objects `spectrum` (`X_P`),
  `M_P`, `f_P` (with a prescribed origin value), `f_PSchwartz`,
  `fourier_eq_of_f_P` (`𝓕 f_P = f_Q` when `P(−z) = Q(z)`), and the sign chain
  `eventually_f_P_re_mul_pos_of_radius` (`0 < s·Re f_P(r)` for `r ≥ R_{ε,d}` whenever
  `0 < s·Re P(iu)` on the range) replace about forty `plus…`/`minus…` pairs; `f₊`, `f₋` are the
  specializations `P = P₊, P₋` (by `rfl`). The new module `CohnElkies/UpperBound/SelfFourier.lean`
  defines `PZero z = -(1+z²)`, `XZero`, `MZero`, `fZero` (origin value `0`, since
  `P₀(−i) = 0` kills the residue at `z = 0`), the Schwartz realization `fZeroSchwartz` with
  `fourier_fZeroSchwartz : 𝓕 f₀ = f₀` (from `P₀(−z) = P₀(z)`), and the strict exterior
  positivity `eventually_fZero_re_pos_of_radius` (for all small `ε`, large `d`, `r ≥ R_{ε,d}`),
  bundled as `eventually_exists_radialEigenfunction_fZero : ∃ g : RadialEigenfunction d 1, …`.
  Since `P₀` has degree 2, its range bounds are proved directly rather than through the degree-3
  machinery of Lemma 4.4. The strict version `eventually_fMinus_re_neg_of_radius` was added.
- **The `L¹` class, `A₊(d)`, `A₋(d)` and the lower bound of Theorem 1.2 (report §2.1 and
  Proposition 3.7).** `SignEigenfunction d ς` (comparator block of `Basic.lean`) is the class (6)
  represented by continuous Fourier-inversion representatives: `𝓕 g = ς g` is required pointwise,
  which forces `g = ς 𝓕 g` to be continuous (`SignEigenfunction.continuous`,
  `CohnElkies/SignUncertainty/Basic.lean`); `signRadius g = r(g)` and
  `signUncertaintyConstant ς d = A_ς(d)` are `ℝ≥0∞`-valued infima (scoped notations `A₊`, `A₋`).
  The reduction of §2.1 is formalized in `CohnElkies/SignUncertainty/`:
  `Radialization.lean` (the rotational average `rotationalAverage g x = ∫ g (U x) dU` over the
  Haar probability measure of `O(d)`: continuous, integrable, radial, `𝓕(Rg) = R(𝓕 g)`,
  `‖Rg‖₁ ≤ ‖g‖₁`, signs preserved; `SignEigenfunction.rotationalAverage_ne_zero` for an
  eigenfunction nonnegative outside a ball, via the entire Fourier–Laplace transform along rays
  and `fourier_eq_zero_of_eq_zero_outside`, the signed version of the compact-support lemma; the
  eigenfunction `SignEigenfunction.radialize` with `signRadius_radialize_le`),
  `L1Approximation.lean` (continuity of translation in `L¹`, Young's inequality, approximate
  identities), `SchwartzFamily.lean` (parametric integrals of Schwartz families are Schwartz;
  `schwartzConvolution`), `Mollifiers.lean` (the Gaussians `κ_n`, `η_n`, flat bump mollifiers),
  `Radialization.lean` also carries the radial reduction for the constants themselves,
  `signUncertaintyConstant_eq_radial : A_ς(d) = ⨅ (g : SignEigenfunction d ς) (_ : g radial),
  signRadius g` (report §2.1), with the helper `exists_nonneg_outside_of_signRadius_lt_top`;
  `SchwartzApproximation.lean` (`approximant` `q_n`, `projected` `p_n`, `eigenProjection`,
  `exists_schwartz_approximation`: radial Schwartz eigenfunctions `g_n` with `g_n 0 = 0` and
  `g_n → g` in `L¹`) and `LowerBound.lean` (`eventually_not_nonneg_outside_signEigenfunction`,
  Proposition 3.7 for the `L¹` class; `eventually_ofReal_le_signUncertaintyConstant`:
  `c √d ≤ A_ς(d)` eventually for `c < π⁻¹`; `le_liminf_signUncertaintyConstant_div_sqrt`).
  Deviation from the report (documented in the module docstrings): the convolution uses a compactly
  supported normalized bump `φ_n` instead of the Gaussian `κ_n` (so `q_n = (η_n g) ⋆ φ_n` is a
  test function by `schwartzConvolution`; the Gaussians enter through
  `𝓕 q_n = ς (g ⋆ κ_n) 𝓕 φ_n`), and the corrector `ψ_ς` is `φ + ς 𝓕 φ` for a bump `φ` (or its
  dilate by 2) rather than the Gaussian/Hermite functions `ψ_±`.
- **Theorem 1.2** (`CohnElkies/SignUncertainty/UpperBound.lean`, `Main.lean`). Upper bound: a
  `RadialEigenfunction d ς` that is nonnegative outside the ball of radius `R` yields a
  `SignEigenfunction d ς` (its real part) with `signRadius ≤ R`
  (`RadialEigenfunction.signUncertaintyConstant_le_of_nonneg_outside`); applied to `f₊ − f₋`
  (`= antiFourierPart f₋`, eigenvalue `−1`, positive outside `R_{ε,d}` by `f₊ ≥ 0 > f₋`) and to
  `f₀` (eigenvalue `+1`) this gives `A_ς(d) ≤ R_{ε,d}` eventually
  (`eventually_signUncertaintyConstant_le`), hence
  `limsup A_ς(d)/√d ≤ α_ε → π⁻¹` (`limsup_signUncertaintyConstant_div_sqrt_le`). Combined with the
  lower bound: `signUncertaintyConstant_div_sqrt_tendsto (ς) : Tendsto (fun d ↦ A_ς(d) / ofReal √d)
  atTop (𝓝 (ofReal π⁻¹))` in `ℝ≥0∞` (the comparator statement), with the corollaries
  `eventually_signUncertaintyConstant_lt_top` and the real-valued
  `tendsto_toReal_signUncertaintyConstant_div_sqrt : (A_ς(d)).toReal / √d → π⁻¹`.
  All four new results depend only on `propext`, `Classical.choice`, `Quot.sound`.

- **Appendix A: Proposition A.1 and `A₊(d) ≤ A₋(d)`** (first left out on 2026-09-13, then
  formalized on 2026-09-15 at the owner's request, in `L¹` generality). For a radial
  `g : SignEigenfunction d (-1)` the tail integral `tailIntegral d g x = (λ/2)∫_1^∞ t^{λ-1} g(tx) dt`
  (`x ≠ 0`, value `0` at `0`; report (87)) is the `toFun` of `SignEigenfunction.tailIntegral :
  SignEigenfunction d 1`: continuous, integrable with `‖T_d g‖₁ ≤ ½‖g‖₁`, self-Fourier pointwise,
  nonzero, and `signRadius (T_d g) ≤ signRadius g`, strictly when `signRadius g < ⊤`
  (`CohnElkies/SignUncertainty/{MellinCancellation, TailIntegral, AppendixA}.lean`). The route:
  the central Mellin cancellation `∫ g(x)‖x‖^{-λ} dx = 0` (report (88)) from the Gaussian duality
  `J(t) = -t^{-λ} J(1/t)` and the Gamma integral; absolute convergence of `∫_0^∞ s^{λ-1} g(sx) ds`
  along rays for radial `g`, which gives the small-scale representation
  `T_d g x = -(λ/2)∫_0^1 s^{λ-1} g(sx) ds` (report (89)), continuity and the self-Fourier identity by
  Fubini and Fourier scaling; positivity of `T_d g` outside the ball of radius `r(g)`, where the
  vanishing of `T_d g` at one point would make `g` and `𝓕 g = -g` compactly supported, hence zero.
  The report's `A₊(d) < A₋(d)` needs an extremizer for `A₋(d)` (Cohn–Gonçalves 2019, Theorem 1.4,
  not proved in the report); with the existence theorem formalized below,
  `signUncertaintyConstant_one_lt_neg_one (hd : 0 < d) : A₊(d) < A₋(d)` is proved in
  `CohnElkies/SignUncertainty/AppendixA.lean` by radializing the extremizer and applying
  `signRadius_tailIntegral_lt`. (A first version proved the non-strict `A₊(d) ≤ A₋(d)` by the radial
  reduction and the infimum, and the strict inequality conditionally on an extremizer; both were
  removed on 2026-09-16 as subsumed by the unconditional theorem, at the owner's request.) Schwartz
  preservation by `T_d` is not needed and not formalized.
  The compact-support theorem this rests on, "`f` and `𝓕 f` compactly supported (or vanishing
  outside balls) ⇒ `f = 0` a.e.", is not in Mathlib and now lives in
  `CohnElkiesForMathlib/Analysis/Fourier/CompactSupport.lean` for any nontrivial finite-dimensional
  real inner product space (`Real.ae_eq_zero_of_hasCompactSupport_fourierIntegral`,
  `Real.eq_zero_of_hasCompactSupport_fourierIntegral` for continuous `f`,
  `Real.fourierIntegral_eq_zero_of_eq_zero_outside_ball`, via the entire Fourier–Laplace transform
  along a ray, `Real.fourierLaplaceRay`).

- **Existence of extremizers for `A₋(d)` (Cohn–Gonçalves 2019, Theorem 1.4) and the unconditional
  `A₊(d) < A₋(d)`** (2026-09-15, at the owner's request: "I still prefer unconditional result",
  following the Cohn–Gonçalves paper, arXiv:1712.04438). Their §3.2 proof extracts a weak `L²`
  limit of an `L¹`-normalized minimizing sequence and uses Mazur's lemma, Fatou, and a uniform
  negative-mass bound from Nazarov's uncertainty principle in Jaming's form (or the
  Amrein–Berthier inequality). None of these is in Mathlib; the formalization replaces the
  quantitative input by a *qualitative* compactness lemma and avoids Mazur's lemma altogether by
  testing the weak limit against explicit `L²` functions. The pieces:
  - `CohnElkies/SignUncertainty/OriginCorrection.lean` (408 lines): Cohn–Gonçalves (3.1), the
    Gaussian difference `φ_t = (e^{-tπ|x|²} - e^{-2tπ|x|²})/(t^{-d/2} - (2t)^{-d/2})`
    (`gaussianDifference`) with `φ_t ≥ 0`, `φ_t(0) = 0`, `𝓕φ_t(0) = 1`, `𝓕𝓕φ_t = φ_t` and
    `𝓕φ_t(ξ) < 0` for `|ξ|² > t d log 2/π` (`fourierGaussianDifference_neg_of_lt`), the
    perturbation `ψ_t = φ_t - 𝓕φ_t` (`gaussianPerturbation`, `𝓕ψ_t = -ψ_t`, `ψ_t(0) = -1`), and
    the last paragraph of their Lemma 3.1: for integrable `g` with `𝓕 g = -g`, `g ≠ 0`, `g ≥ 0`
    outside the ball of radius `R > 0` and `g(0) ≥ 0`, `h = g + g(0) ψ_t` with
    `t = πR²/(d log 2)` is in `𝓔₋(d)` with `r(h) ≤ R` (`originCorrection`,
    `signRadius_originCorrection_le`). Also the cone structure of `𝓔_ς(d)`
    (`SignEigenfunction.smul`, `normalize` with `‖g/‖g‖₁‖₁ = 1`, in `SignUncertainty/Basic.lean`).
  - `CohnElkies/SignUncertainty/Finiteness.lean` (297 lines): `0 < A_ς(d) < ∞` for every `d ≥ 1`
    and both signs (`signUncertaintyConstant_pos`, `signUncertaintyConstant_lt_top`). Positivity is
    the half-mass argument of Cohn–Gonçalves §3.1 (`½ ≤ vol(B_ρ)` whenever some `g ∈ 𝓔_ς(d)` is
    nonnegative outside `B_ρ`, `SignEigenfunction.half_le_volume_ball`); finiteness of `A₋(d)` uses
    the explicit element `ψ_{1/4} - ψ_{1/2} ∈ 𝓔₋(d)` (`explicitSignEigenfunction`: it vanishes at
    the origin, is anti-self-Fourier, and is positive outside an explicit ball since its slowest
    Gaussian `e^{-π|x|²/4}` has positive coefficient); `A₊(d) < A₋(d)` gives the other sign
    (`signUncertaintyConstant_lt_top`, in `AppendixA.lean`).
    Before this, finiteness was only known for large `d` (from Theorem 1.2's upper bound).
  - `CohnElkiesForMathlib/Analysis/InnerProductSpace/WeakSequentialCompactness.lean` (135 lines):
    every bounded sequence in a separable Hilbert space has a weakly convergent subsequence
    (`InnerProductSpace.tendsto_subseq_inner_left_of_norm_le`,
    `isSeqCompact_toWeakSpace_image_closedBall`), obtained from Mathlib's sequential
    Banach–Alaoglu theorem `WeakDual.isSeqCompact_closedBall` through the Riesz isometry; also the
    characterization of weak convergence by inner products
    (`tendsto_toWeakSpace_iff_forall_tendsto_inner_left/right`, `tendsto_toWeakSpace_iff_forall_tendsto`).
  - `CohnElkiesForMathlib/Analysis/Fourier/EigenfunctionConcentration.lean` (277 lines): for
    `c ≠ 0` and `R`, there is `κ > 0` such that every integrable `f` with `𝓕 f = c f` pointwise and
    `‖f‖₁ = 1` has mass `≥ κ` outside the closed ball of radius `R`
    (`Real.exists_pos_le_setIntegral_norm_compl_closedBall_of_fourier_eq_mul`). Proof by
    contradiction: if the tail masses of such `f_n` tend to `0`, the truncations `1_B f_n` are
    bounded in `L²`, a weak limit `g` exists, testing against `1_B e^{2πi⟨x,ξ⟩}` gives pointwise
    convergence `𝓕(1_B f_n) → 𝓕(1_B g)`, hence `f_n = c⁻¹𝓕 f_n → G := c⁻¹𝓕(1_B g)` pointwise;
    bounded convergence on `B` and Fatou on `Bᶜ` give `∫_B |G| = 1`, `G = 0` off `B`, and
    `𝓕 G = c G`, contradicting the compact-support theorem. Also `memLp_indicator_of_ae_norm_le`,
    `Integrable.continuous_fourier`, `Real.norm_fourier_sub_fourier_indicator_le`.
  - the existence proof, now the second half of `CohnElkies/SignUncertainty/AppendixA.lean`
    (originally the module `Extremizer.lean`, 567 lines): `IsMinimizingSequence a f` (normalized
    `f_n ∈ 𝓔₋(d)` with `r(f_n) ≤ a + 1/(n+1)`), the uniform bound `∫_{B_{a+1}} f_n ≤ -κ` from the
    concentration lemma, the weak `L²` limit `g` (`‖f_n‖₂ ≤ 1`), and its properties by testing:
    `g ∈ L¹` (against `1_K sign g`), `∫_{B_{a+1}} g ≤ -κ` so `g ≠ 0`, `∫ g ≤ 0`, `g ≥ 0` a.e. on
    `{|x| > a}`, and `𝓕 g = -g` a.e. (against smooth compactly supported functions, via
    `∫ (𝓕u) ϕ = ∫ u (𝓕ϕ)` and `ae_eq_zero_of_integral_contDiff_smul_eq_zero`); the continuous
    representative `G = -Re 𝓕 g` satisfies `𝓕 G = -G` everywhere, `G(0) = -∫ g ≥ 0` and `G ≥ 0` on
    `{|x| ≥ a}`, and the origin correction yields `h ∈ 𝓔₋(d)` with `r(h) ≤ a`, hence `r(h) = A₋(d)`
    (`exists_signRadius_eq_signUncertaintyConstant_neg_one`). Conclusion:
    `signUncertaintyConstant_one_lt_neg_one (hd : 0 < d) : signUncertaintyConstant 1 d <
    signUncertaintyConstant (-1) d`.
  All new declarations depend only on `propext`, `Classical.choice`, `Quot.sound`. The
  infinitely-many-roots part of Theorem 1.4 is not formalized (not needed). On 2026-09-16 the
  module `Extremizer.lean` was merged into `AppendixA.lean` (owner's request), and the non-strict
  `A₊(d) ≤ A₋(d)` together with the conditional strict inequality were removed as subsumed.

- **The two report lemmas the formal proofs bypass** (2026-09-16, at the owner's request, so that
  every blueprint node is formalized):
  - *Poisson principle for the strip* (2026-09-16, by Phragmén–Lindelöf; since 2026-09-19
    `norm_le_exp_integral_P_σ_of_strip_of_isBigO` in
    `CohnElkies/LowerBound/PhragmenLindelofMajorization.lean`, see §7): for `ℓ > 0`, a function
    `Z` holomorphic on the open strip `|Im z| < ℓ`, continuous on its closure, of
    Phragmén–Lindelöf growth `O(exp(B e^{c|Re z|}))` with `c < π/(2ℓ)` (in particular bounded:
    `norm_le_exp_integral_P_σ_of_strip_phragmenLindelof`), and a continuous `b` with
    `|b y| ≤ A(1+|y|)` such that `‖Z(y − iℓ)‖ ≤ e^{b y}` and `‖Z(y + iℓ)‖ ≤ 1`, one has
    `‖Z(s + iσℓ)‖ ≤ exp(∫ P_σ(T) b(s − ℓT) dT)` for `−1 < σ < 1`. This is the form in which the
    report applies the principle (to `log|Z|` with the continuous capped majorant `min{h_λ, D}`);
    the proof generalizes the earlier `Z_g`/`h_{λ,D}`-specific argument (holomorphic Poisson
    integral `W_b`, edge traces, Phragmén–Lindelöf), and Lemma 3.2's capped bound
    `norm_Z_g_le_exp_integral_of_cap` was its instance until the report's own proof through the
    upper half-plane replaced it on the main chain (§7). The `W_D`-specific lemmas were deleted
    (−229/+317 lines in `CappedMajorization.lean`, four unused declarations removed from
    `CappedMajorant.lean`).
  - *Gauss's digamma integral* `Real.digamma_eq_integral (hm : 0 < m) : digamma m = ∫ t in Ioi 0,
    (e^{-t}/t − e^{-mt}/(1 − e^{-t}))` (`CohnElkiesForMathlib/Analysis/SpecialFunctions/Gamma/DigammaIntegral.lean`,
    187 lines; listed as a TODO in Mathlib's `Digamma.lean`): from the harmonic representation
    `ψ(m) = lim (log n − Σ_{k≤n} (m+k)⁻¹)`, Frullani for `log n`, Laplace integrals for `(m+k)⁻¹`,
    the finite geometric sum, and the explicit error bound `‖∫ e^{-nt} g‖ ≤ (m+1)/n` for the
    bounded remainder `g(t) = 1/t − e^{-(m+1)t}/(1−e^{-t})` — no dominated convergence.
  - *Equation (22)* `integral_poissonLogisticDensity_mul_log_sqrt (hx : 0 ≤ x) :
    ∫ p(u) log √(x² + u²) du = ψ((x+1)/2) + log 2` (`CohnElkies/LowerBound/LogMomentDigamma.lean`,
    378 lines): for `x > 0`, `log √(x²+u²) = ∫₀^∞ (e^{-t} − e^{-xt} cos(ut))/t dt` (real part of the
    complex Frullani formula), Fubini with the cosine transform `t/sinh t` of `p` (21), Gauss's
    integral at `m = (x+1)/2` with `t = 2s`, and a final real Frullani integral `log 2`; the case
    `x = 0` by dominated convergence (majorant `p(u)|u| + π 1_{[-1,1]}|log u|`) and continuity of
    `ψ` at `1/2`. The report's route (differentiate in `x`, trigamma integral, match constants at
    `∞`) is avoided. Neither result is used by the main theorems (Lemma 3.4 keeps the Frullani
    route); they exist so that the blueprint has no informal node.

## 2. Step 2 — module layout

Done 2026-09-14. The 63 modules of Step 1 formed a linear import chain in the order of the
original file, interleaving lower-bound and upper-bound material. The textual usage analysis
(scratchpad `depgraph.py`) showed the real structure is a DAG, and the tree was reorganized
accordingly: every module now has minimal imports, the lower and upper bounds are importable
independently of each other, the numbered fragments were merged into modules named after their
content (none above 1,500 lines; every file starts with a module docstring citing the report
sections it covers), and the two `set_option backward.*` lines inherited from the original file
were removed from all modules (51 compiled unchanged, 2 needed small proof adjustments, no
statement changed). Totals: `CohnElkies/` 53 modules, 24,833 lines; `CohnElkiesForMathlib/` 12
modules, 2,193 lines.

### 2.1 `CohnElkies/` (namespace `CohnElkies` unless noted)

| module | content |
|---|---|
| `Basic` | comparator block (see §4), `Euclidean`, `TestFunction`, `Admissible` (= `PackingBounds.FullAdmissible`, the class `𝒜_d` of (2)), `RadialAdmissible` (`𝒜_d^rad`), `LP` (= `fullLinearProgram`), `normalizedCost`, `RadialEigenfunction`, … |
| `Parameters` | `a₀ε, Aε, Bε, Qε, bε, β`, the polynomials `PPlus`, `PMinus`, `PZero` (imports only Mathlib) |
| `Radial`, `MellinFourier` | `v_d`, radial profiles, `X_f`, the multiplier `m_ℓ`, the Mellin–Fourier functional equation (report §2.2) |
| `SchwartzTools` | `dilate`, `IsRadial.fourier`, `IsRealValued.fourier_of_radial`, exponential tilts, the change of variables `r = R e^v` |
| `Admissible/{Nonempty, Radialization}` | `𝒜_d^rad ≠ ∅` via a bump autocorrelation; the radial reduction of report §2.1 (`Admissible.radialize`, `LP_eq_radial`) |
| `LowerBound/{Balanced, LogProfile, MellinStrip, PoissonKernel, GammaBoundary, LimitingDensity, CappedMajorant, StripToHalfPlane, CappedMajorization, CenteredMax, Main, LogMomentDigamma, PhragmenLindelofMajorization}` | report §3: `φ_g`, `Z_g`, the strip and its boundary values, `P_σ`, `h_ℓ`, the conformal map strip → upper half-plane and the harmonic-measure identity, the Poisson principle for the strip (the report's proof, through the half-plane) and Lemma 3.2 (capped), Lemma 3.3–3.6, Propositions 3.1 and 3.7; the log-moment identity (22); the alternative Phragmén–Lindelöf proof of the strip principle (leaf module) |
| `UpperBound/{Envelope, MellinProfile, Residues, WallisRadius, ShellEstimates, SaddleDamping, FourierPair, SmallRadius, Schwartz, SaddleContour, GammaPhase, SaddleTails, GaussianError, Coverage, Signs, SelfFourier}` | report §4: envelope and generic `f_P`, residues, the radius `R_{ε,d}`, Lemmas 4.2–4.10 (generic in the polynomial), `f₊`, `f₋`, `f₀`, exterior signs |
| `Asymptotics/{Framework, Stirling, Main, Manuscript}` | the sandwich argument, Stirling for `v_d`, Theorem 1.1 in all its forms |
| `SpherePacking/{Basic, Periodic, PeriodicApproximation, CohnElkiesBound, Radialization}` | packings, periodic packings, the Cohn–Elkies bound via Poisson summation, the `O(d)` radial symmetrization of test functions |
| `PackingBound`, `Manuscript` | `Δ_d ≤ LP_d` and Theorem 1.1 in the form of the comparator (`PackingBounds.*`), the manuscript conclusions |
| `SignUncertainty/{Basic, Radialization, L1Approximation, SchwartzFamily, Mollifiers, SchwartzApproximation, LowerBound, UpperBound, Main}` | report §2.1 and Theorem 1.2 (§1.6) |
| `SignUncertainty/{MellinCancellation, TailIntegral, AppendixA}` | Appendix A: `T_d`, Proposition A.1, the existence of extremizers for `A₋(d)` (Cohn–Gonçalves, Theorem 1.4) and `A₊(d) < A₋(d)` (§1.6) |
| `SignUncertainty/{OriginCorrection, Finiteness}` | Cohn–Gonçalves 2019: Lemma 3.1 (origin correction), `0 < A_ς(d)` and `A₋(d) < ∞` for every `d ≥ 1` (§1.6) |

Root `CohnElkies.lean` imports `PackingBound`, `Manuscript`, `SignUncertainty.Main`, `SignUncertainty.AppendixA` and the leaves `LowerBound.LogMomentDigamma`, `LowerBound.PhragmenLindelofMajorization`. Import graph (scratchpad
`depgraph_after.txt`): shared infrastructure `Basic`, `Parameters`, `Radial`, `MellinFourier`,
`SchwartzTools`; `LowerBound/*` imports none of `UpperBound/*` and vice versa; the two bounds meet
in `Asymptotics/Main`; the sphere-packing modules depend only on `Basic` and `Asymptotics`.

### 2.2 `CohnElkiesForMathlib/` (Mathlib directory structure, Mathlib namespaces, depends only on Mathlib)

| module | content |
|---|---|
| `Analysis/Complex/PhragmenLindelof` | maximum principle in a horizontal strip for a function whose *modulus* extends continuously (`PhragmenLindelof.horizontal_strip_norm_extension`) |
| `Analysis/Complex/PoissonHalfPlane` | the Poisson kernel `P(z, x) = π⁻¹ Im z/((x − Re z)² + (Im z)²)` and the Poisson integral `P[b]` of the upper half-plane for data with `b(x)/(1+x²)` integrable: mass `1`, harmonicity (as `Im` of the holomorphic Nevanlinna integral), monotonicity, boundary values `P[b](z) → b(x₀)` at continuity points, monotone convergence of the truncations `P[max b (−n)]` (§7) |
| `Analysis/Complex/Subharmonic/Defs` | `EReal.truncateToReal a x = (max x a).toReal` with its order and measurability API; `SubharmonicOn u U` for `u : ℂ → EReal` (upper semicontinuous, `≠ ⊤`, sub-mean-value inequality through the truncations), circle integrability of the truncations, `SubharmonicOn.mono` (§7) |
| `Analysis/Complex/Subharmonic/Basic` | harmonic ⇒ subharmonic, `u + h` for harmonic `h`, `log ‖f‖` subharmonic for analytic `f` (Jensen), the upper semicontinuous regularization, the strong maximum principle `SubharmonicOn.eqOn_const_of_isMaxOn` and the weak one `SubharmonicOn.le_zero_of_limsup_frontier` (§7) |
| `Analysis/Complex/Subharmonic/HalfPlane` | the extended maximum principle on the upper half-plane with a finite exceptional boundary set (`SubharmonicOn.le_zero_of_halfPlane`), Ahlfors's Poisson principle `SubharmonicOn.le_poissonIntegralHalfPlane` and its form `AnalyticOnNhd.log_norm_le_poissonIntegralHalfPlane` for `log ‖f‖` (§7) |
| `Analysis/Complex/Trigonometric` | complements of Mathlib's hyperbolic cotangent `Real.coth` (in Mathlib since `v4.37.0`, §14): derivative, antitonicity of `coth` and of `log ∘ coth`, the bounds `log (coth x) ≤ 4 exp (-2x)` and `abs_log_coth_div_le`, and the integrability of `log (coth (π|y|/2))` and of its damped quotient |
| `Analysis/Fourier/CompactSupport` | a function and its Fourier transform cannot both be compactly supported (`Real.ae_eq_zero_of_hasCompactSupport_fourierIntegral`), via the entire Fourier–Laplace transform along a ray |
| `Analysis/Fourier/EigenfunctionConcentration` | eigenfunctions of the Fourier transform do not concentrate on a ball (`Real.exists_pos_le_setIntegral_norm_compl_closedBall_of_fourier_eq_mul`), by weak compactness and the compact-support theorem |
| `Analysis/Fourier/FourierTransform` | `Real.fourier_comp_linearEquiv` |
| `Analysis/Fourier/FourierTransformDeriv` | `𝓕 g ∈ L¹` when `g` has two integrable derivatives |
| `Analysis/Fourier/PoissonSummation` | Poisson summation for lattices in `ℝ^d` and Schwartz functions (from the Sphere-Packing-Lean project) |
| `Analysis/InnerProductSpace/WeakSequentialCompactness` | weak sequential compactness of bounded sequences in separable Hilbert spaces (`InnerProductSpace.tendsto_subseq_inner_left_of_norm_le`), from Mathlib's sequential Banach–Alaoglu via the Riesz isometry |
| `Analysis/SpecialFunctions/FrullaniIntegral` | real and complex exponential Frullani integrals, the Wallis product as a Laplace integral (`Frullani.*`, `Real.Wallis.*`) |
| `Analysis/SpecialFunctions/Gamma/{Basic, Beta, Digamma, DigammaIntegral}` | `Γ(z+k)`, `‖Γ z‖ ≤ Γ(Re z)`, residues, `‖Γ(½+ix)‖²`, `‖Γ(ix)‖²`, the `coth` form of their quotient (`Complex.log_norm_Gamma_I_mul_sub_log_norm_Gamma_one_half_add_I_mul`); `Real.digamma x := (Complex.digamma x).re` (the real part of Mathlib's `Complex.digamma`, as `Real.Gamma` is the real part of `Complex.Gamma`), identified with `logDeriv Real.Gamma` (`Real.digamma_eq_logDeriv_Gamma`, `Complex.digamma_ofReal`), with recurrence, `log(x−1) ≤ ψ ≤ log x`, `ψ − log → 0` and the harmonic representation; Gauss's integral `Real.digamma_eq_integral` (a Mathlib TODO) |
| `Analysis/SpecialFunctions/ImproperIntegrals` | integrability of even functions, `e^{-a|x|}`, `|x|^n e^{-a|x|}`, `e^{-a|x|}|log|x||` |
| `Analysis/SpecialFunctions/Stirling` | `log k!/k − log k → −1` |
| `MeasureTheory/Measure/Haar/Compact` | a Haar measure on a compact group is right invariant (`IsHaarMeasure.isMulRightInvariant_of_compactSpace`, with the additive version): compact groups are unimodular |
| `Topology/Algebra/InfiniteSum/ENat` | `ℕ∞`-valued sums of constants and `Set.encard` of a disjoint union (the general `tsum` API is Mathlib's, §14) |
| `Topology/Sequences` | `Filter.tendsto_of_even_odd` |

Kept in the project by judgement (entangled with project notions): the strip Poisson kernels
`P_σ`, the `O(d)` Haar/radial-symmetrization block (stated for `Fin d`; a Mathlib version should
use `Matrix.orthogonalGroup`), the "even antitone weight ⇒ Poisson convolution maximal at 0"
lemma, the `r = R e^v` change of variables. The rename table (89 entries, `CohnElkies.*` →
Mathlib-style names) is in the scratchpad file `rename_table.md`; merged duplicates:
`SpherePacking.Alternative.{Ambient, Schwartz, IsRealValued, IsRadial, quotient, IsAdmissible,
IsUnrestrictedAdmissible}` → `CohnElkies.{Euclidean, TestFunction, IsRealValued, IsRadial,
quotient, Admissible}`, `PackingBounds.FullAdmissible` (with `FullAdmissible.radialization`),
`upperFirstBranchSaddleDamping` → `D_u`, three proofs of `IsRadial (𝓕 f)`
→ `IsRadial.fourier`. `Numerics.lean` (empty after the removal of the decimal certificate) is gone.

Lake targets: `defaultTargets = ["CohnElkiesForMathlib", "CohnElkies", "ComparatorChallenges",
"SpherePackingRefactored"]`; the original `SpherePacking` library (the 55,616-line reference file)
was kept, but not as a default target, until the toolchain update to Lean/Mathlib `v4.34.0`
(2026-09-18), when the copy was removed (it is `openai/ten-proofs` at commit `94bc0feb`, for Lean
`v4.33.1`); `lake build` and the CI (`lean-action`) build only the refactored code. Because the modules form a DAG, Lake starts one Lean process per core; each one
needs 2–4 GB, so the workflows and `scripts/ci-pages.sh` set `LEAN_NUM_THREADS=2` (verified to
cap Lake at two concurrent processes).

### 2.3 Cleanup pass

The `mathlib-quality:cleanup` checklist (lint fixes, `have` inlining, the instant-win golfing
rules, formatting, docstrings, extraction of long `have` blocks) was applied per module by three
agents after the reorganization (its per-declaration procedure is not affordable at 27k lines);
the mechanical `show` → `change` replacement (37 places) was done by script. The project is licensed Apache-2.0 (`LICENSE`, `NOTICE`; owner decision 2026-09-14), like the
`SpherePacking.lean` it derives from. Mathlib's header linter (`linter.style.header`), which
demands a per-file copyright header, is turned off in the lakefile: the 65 module files carry no
such headers.

## 3. Step 3 — blueprint

Tooling: `verso-blueprint` is versioned by branches/tags matching the Lean toolchain; the project
used the `v4.33.0` tag while on Lean `v4.33.1` and the `v4.34.0` tag since the toolchain update
(2026-09-18, see §6), with the same layout as the template: the library
`CohnElkiesBlueprint` in the same Lake workspace (`lakefile.toml`: `require VersoBlueprint`,
`lean_lib CohnElkiesBlueprint`; Mathlib is required *last* so that its pins of the shared
dependencies win over Verso's — otherwise `lake update` switches `proofwidgets` and invalidates
the Mathlib cache), the top-level document `CohnElkiesBlueprint/Blueprint.lean`, the chapters
`CohnElkiesBlueprint/Chapters/*.lean` (each imports `CohnElkies`, so that every `(lean := …)`
link is checked against the actual declaration), the generator `CohnElkiesBlueprintMain.lean`,
`scripts/ci-pages.sh` (`lake exe vbp build`, output in `_out/site/html-multi/`) and the GitHub
Pages workflows `pages.yml`/`blueprint-pages.yml` copied from the template. No toolchain or
Mathlib bump was needed. (The template's `lean_action_ci.yml` also deploys `docgen` output to
Pages; both workflows target the same Pages site — which one should own it is the repository
owner's decision.)

Content (100 nodes, 67 proof sketches, 86 `lean :=` links, written to follow the report's
statements and proofs in natural language):

| chapter | nodes | content |
|---|---|---|
| Introduction | 14 | setting, (1)–(6), `𝒜_d`, `LP_d`, Theorems 1.1 and 1.2, the packing exponent, nonemptiness of `𝒜_d` |
| The Cohn–Elkies bound | 8 | periodic packings, Poisson summation, `Δ_d ≤ LP_d` (proved in the formalization, cited in the report) |
| Preliminaries | 19 | Gamma identities, digamma, Stirling, radial reduction (Schwartz and `L¹`), Schwartz approximation, radial Mellin transform, (9)–(10) |
| Lower bound | 17 | (12)–(13), Lemmas 3.2–3.6, Propositions 3.1, 3.7, Theorem 3.8 |
| Upper bound | 28 | Theorem 4.1, the ansatz (34)–(39), saddle geometry (43)–(49), Lemmas 4.2–4.10, the upper halves of Theorems 1.1 and 1.2 |
| Appendix A | 13 | `T_d`, Proposition A.1, `A₊(d) ≤ A₋(d)`, and the existence of extremizers for `A₋(d)` (Cohn–Gonçalves 2019: (3.1), Lemma 3.1, `0 < A_ς(d) < ∞`, weak sequential compactness, the no-concentration lemma, Theorem 1.4) with the unconditional `A₊(d) < A₋(d)` (§1.6) |
| Report versus formalization | 7 | the Phragmén–Lindelöf replacement of the Poisson principle, capped Lemma 3.2, one-sided Lemma 3.3, the Frullani route for Lemma 3.4, the inverse-quadratic Lemma 3.5, the fused Theorem 1.1, the bump-mollifier Schwartz approximation, the parameter table |

Every node names its Lean counterpart (checked by the scratchpad scripts `check_bp.py` and
`check_names.py` against the sources; the rename table of Step 2 was applied). Appendix A,
initially left informal (2026-09-13), was formalized on 2026-09-15 including the existence of
extremizers; the last two informal nodes — the report's strip Poisson principle and the digamma
log-moment identity (22), which the formal proofs bypass — were formalized on 2026-09-16 (§1.6),
so no node is tagged `not-formalized` any more. On 2026-09-16 the statements of all nodes were
also reduced to their mathematical content (the owner's request): Lean names appear only in the
`lean` attributes (and in proof texts), and where the report's statement is not what the code
proves, the node states the formalized version (e.g. `lemma_gamma_asymptotics` is the digamma
asymptotic `ψ(x) − log x → 0` only; Lemma 3.3 in its one-sided form; the weak signs of Theorem 4.1
and Corollary 4.9; explicit constants in Lemmas 4.2, 4.4–4.7). The site builds with
`LEAN_NUM_THREADS=2 ./scripts/ci-pages.sh` (`_out/site/html-multi/`, ~30 MB). Verso `v4.33.0`
specifics learned: the lemma directive is `:::lemma_`, directive arguments must sit on one line
(so a few headers exceed 100 characters), there is no `notReady`/status flag. The rendered
summary page (2026-09-16) reports 104 entries (groups excluded), all fully closed: statement and
proof formalized, no `sorry`, no incomplete dependency.

### Per-module golfing notes

- **B01 (Basic, LowerBound/Balanced, Radial, MellinFourier)**: 1,455 → 879 lines. Inlined
  single-use lemmas (`mellinDenominator_re_pos`, `IsEven`, `fourierInv_apply_zero`, …), merged
  the two `balancingScale_inv_*` lemmas, folded the compactly-supported-eigenfunction argument
  into `analyticOnNhd_complexMGF_nnMeasure`/`eq_zero_of_fourier_eq_self`, collapsed the 17
  Gaussian-pairing lemmas behind the Mellin–Hankel identity (9) into four
  (`gaussianPairing_fourier`, `mellin_gaussianPairing`, `mellin_gaussianPairing_fourier`,
  `fourier_riesz_pairing`). Mathlib substitutions: `Real.fourierInv_eq_fourier_neg`,
  `integral_eq_zero_iff_of_nonneg`, `Continuous.ae_eq_iff_eq`, `EuclideanSpace.single`,
  `Real.rpow_inv_natCast_pow`, `Measurable.pow_const`, `Complex.inv_cpow`. Not in Mathlib: a
  Fourier dilation lemma (`fourier_dilate_apply` keeps its change of variables) and the
  `a ↦ a^{b-1}e^{-ra}` Gaussian-mixture Fubini step. `IsRadial (𝓕 f)` is proved in three places
  (to be unified in the module reorganization).
- **B03 (UpperBound/Envelope2)**: 1,395 → 821 lines. The ~430-line verbatim plus/minus
  pole-subtraction block (Lemma 4.3) became one development for an abstract
  `IsPoleDatum M ρ` (meromorphic, simple poles at `z = -2n` with residues `ρ n`), instantiated by
  `isPoleDatum_plus`/`isPoleDatum_minus`; the horizontal-line growth bounds became
  `mellinEnvelope_mul_shiftedLine_bound`, generic in `P` under the single hypothesis
  `‖P z‖ ≤ (1 + |β|)(1 + ‖z‖)³`. `try dsimp`/`simpa using!` removed throughout; `open Real`.
- **B02 (UpperBound/Envelope1)**: 1,500 → 910 lines. New generic layer for an arbitrary
  polynomial `P` (`regularMellinFactor`, `M_P`, `nthPoleNumerator`, `poleResidue`,
  `nthPoleRegularPart` and their meromorphy/pole-decomposition lemmas), of which the plus/minus
  statements are one-line corollaries; continuity results now come from
  `Differentiable.continuous` instead of parametric-integral arguments; the `sinc` bounds and the
  shell integrals were factored. Not in Mathlib: the residues of `Γ(z/2)` at `z = -2n` for `n ≥ 1`
  (`Complex.tendsto_self_mul_Gamma_nhds_zero` covers only `n = 0`).
- **B04 (UpperBound/Envelope3)**: 1,351 → 699 lines, 73 → 49 declarations. Growth/integrability of
  the Mellin data on horizontal lines, the rectangular contour shifts and the Fourier
  representation of the profiles are now stated once for an abstract Mellin datum
  (`shiftedLine_moment_integrable`, `IsRapidContourIntegrand`, `X_P_norm_moment_integrable`,
  `mellinInv_eq_fourier`, `contDiffOn_profile`, `M_P_conj_vertical`); the plus/minus
  results are corollaries. `HasDerivAt.congr_deriv`, `tendsto_nhds_unique`, `pow_le_one₀`,
  `one_le_pow₀` replaced ad-hoc arguments.
- **B05 (UpperBound/Residues, UpperBound/WallisRadius)**: 1,620 → 1,054 lines. The residue
  expansions (41)/(78) are proved once for an abstract triple (Mellin datum, regular part, residues)
  (`integral_regularPart_eq`, `normalized_eq_residue_sum_add_remainder`), the plus/minus versions
  being 19-line corollaries; pos/neg principal-value limits merged. **Mathlib reuse**: the local
  `wallisProduct` and its limit were replaced by `Real.Wallis.W`, `Real.Wallis.W_pos`,
  `Real.Wallis.tendsto_W_nhds_pi_div_two`; `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
  is now used through one generic rectangle lemma. Not in Mathlib: `tanh a ≤ a`
  (`sinh_le_mul_cosh`).
- **B06 (LowerBound/LogProfile, LowerBound/MellinStrip)**: 1,410 → 905 lines. The polar
  change of variables `v ↦ R e^v` and the `L¹`/`∫` computations for `φ` (12)–(13) are shared
  helpers (`mul_exp_changeOfVariables`, `integral_comp_radialProfile`,
  `integral_logProfile_weight`); the modulus of `Z` on the strip is one lemma `norm_Z_g`; the
  exponential-tilt derivative lemmas are stated at function level. Mathlib: `DFunLike.ne_iff`,
  `mul_pow_sub_one`, `Complex.ofReal_cpow`, `VectorFourier.fourierIntegral_const_smul`.
- **B07 (LowerBound/PoissonKernel, LowerBound/GammaBoundary1)**: 1,960 → 1,205 lines. The
  strip Cayley map `stripConformalMap` and the Poisson primitive `Q_σ` carry the kernel computations; the
  pos/neg halves of the regularized holomorphic kernel and of the half-line integrability
  arguments were merged (`K'_ℓ_eq`, `integrable_of_even`); the ∫_{v≤0}|φ| ≥ ½ chain and the
  Fourier-inversion bound of Lemma 3.6 became two lemmas (`half_le_setIntegral_Iic_abs`,
  `negativeHalfline_le_of_fourierInversion`). Observation: the hypothesis `y ≠ 0` of
  `h_ℓ_halfInteger_factorized` is unnecessary (kept for the contract).
- **B08 (LowerBound/GammaBoundary2, LowerBound/ComplexFrullani)**: 1,315 → 833 lines. Shared
  helpers for the even/odd dimension dispatch (`natCast_div_two_cases`), the monotone Riemann
  bracketing of Lemma 3.3 (`monotone_riemann_bracket`, from `MonotoneOn.sum_le_integral`), and
  the `log √(c² + (x/2)²)` monotonicity. Mathlib: `Real.log_two_gt_d9`, `inv_le_comm₀`,
  `abs_choice`. Unused hypothesis found: `hd : 0 < d` in
  `h_ℓ_dimension_exp_integrable` (kept for the contract).
- **B09 (LowerBound/LimitingDensity)**: 1,378 → 821 lines. The two Wallis phase kernels
  (plain and regularized) became one kernel `wallisPhaseKernel a` with a parameter, halving the
  moment/tail estimates behind Lemma 3.4; `wallisComplexLogPhase` names the antiderivative
  `1 + z log z − (z+1) log(z+1)` once. Mathlib: `Real.cos_lt_cos_of_nonneg_of_le_pi`,
  `Real.arctan_tan`, `Set.range`. Kept the report's route through `|Γ(ix)|²` for (7) rather than
  `Complex.Gamma_mul_Gamma_one_sub`.
- **B10 (UpperBound/ShellEstimates1, ShellEstimates2)**: 2,013 → 1,281 lines. The polynomial
  bounds (72) of Lemma 4.8 are four statements generic in `P` (`norm_imaginary_cubic_growth`,
  `norm_div_norm_imaginary_le`, `norm_translation_coeffs`, `norm_sub_div_norm_imaginary_le`), the
  plus/minus versions being corollaries; the gamma second/third moments (48) come from one lemma
  `upperGammaMoment_bounds` generic in the exponent; `intervalIntegral_thirdMoment_le` serves both
  shells. Mathlib: `Real.add_one_le_exp`, `pow_le_pow_left₀`, `div_eq_div_iff`.
- **B11 (UpperBound/ShellEstimates3, UpperBound/FourierPair)**: 1,542 → 1,055 lines. The
  exponential-series tail estimates of Lemma 4.10 (79)–(81) collapsed into two lemmas
  (`hasSum_expSeries_polynomialMoment`, `expSeries_alternating_tail_bound`); the identification of
  the radial Mellin transform with the Fourier datum and the Fourier-pair proof (40) are generic in
  the profile (`criticalLogProfile_eq_fourierInv`, `X_fℝ_of_source`,
  `isRadial_of_source`), so `f₀` can reuse them. Mathlib: `sum_le_hasSum`,
  `Finset.abs_sum_le_sum_abs`, `SchwartzMap.ext`, `gcongr`. Not in Mathlib: exponential-series
  tail bounds in the regime `2y ≤ m + 1` (`Real.exp_bound` needs `|x| ≤ 1`).
- **B12 (UpperBound/SmallRadius1, SmallRadius2)**: 2,393 → 1,414 lines. Lemma 4.10's tail
  majorants are generic (`saddleSmallResidue_tail_le_majorant` with parameters, one
  `tendsto_pow_mul_exp_neg_mul_atTop`, `tendsto_log_pow_div_atTop`), the negative-contour gamma
  estimates were compressed with three exp/Gamma helpers; the artificial `let _sourceParameter`
  wrapper of `u_star` was removed (its `ε` argument is unused: `u_*` depends only on `d`).
  Mathlib: `Nat.le_ceil`, `Nat.ceil_lt_add_one`, `Real.log_sqrt`, `squeeze_zero'`,
  `Filter.Tendsto.atTop_mul_const`.
- **B13 (UpperBound/Schwartz, UpperBound/SaddleContour)**: 2,114 → 1,283 lines. Smoothness at
  the origin and rapid decay (Lemma 4.3) are proved once for an abstract Mellin datum
  (`saddleSquaredContour`, `saddleProfile_eq_squaredTaylor`, `saddleFunction_contDiff`,
  `saddleOuterSchwartz`), with one differentiation-under-the-integral lemma
  (`saddlePositiveContourMoment_hasDerivAt_of_bounds`) and a generic `Cⁿ`-by-induction helper;
  the contour identity (71) is generic in `P`. Mathlib: `hasDerivAt_ofReal_cpow_const`
  replaces a 37-line derivative computation. Observation: `D_u` is
  definitionally `upperFirstBranchSaddleDamping` (duplicate definition; to be merged).
- **B14 (UpperBound/GammaPhase)**: 1,595 → 849 lines. The Taylor estimate for `e^{ix}` is one
  lemma on `uIcc 0 x` (`norm_expI_sub_taylor_le`, via
  `intervalIntegral.norm_integral_le_abs_integral_norm`); the log-gamma integral representation
  (45) and its cubic remainder are `Gker`/`Lker`/`GkerN` with `exp_G_ℓη`; the centered phase
  (46) and its Gaussian approximation are `expL_eq`, `expL_stationary_eq`,
  `norm_expL_sub_gaussian_le`; the digamma recurrence lemmas are `digamma_add_one/_nat`.
  Mathlib: `Complex.norm_exp_I_mul_ofReal`, `tendsto_nhds_unique_of_eventuallyEq`,
  `linear_combination` with `Complex.I_sq`.
- **B15 (UpperBound/SaddleTails1, SaddleTails2)**: 2,232 → 1,254 lines. The Gaussian/exponential
  tail integrals of Lemma 4.8 are one lemma generic in the damping profile
  (`saddleGaussianTailWeight_tail_integral_le`), the normalized tail bound is generic in
  `(V, η, c, C)`, the central window (72) generic in `P` (`exists_uniform_central_window`), the
  positive-shell moments generic in the exponent; duplicated `√(ℓη)√(ηV)` and `rpow` limits
  factored. Mathlib: `integral_comp_abs`, `integral_exp_mul_Ioi`, `Integrable.mono'`,
  `max_le_add_of_nonneg`, `Tendsto.sqrt`.
- **B16 (UpperBound/SaddleTails3, SaddleTails4, Coverage)**: 2,259 → 1,198 lines. The full-line
  Gaussian error of Lemma 4.8 is one lemma `fullLine_error_lt_gaussian`; the tail integrals of the
  centered integrand are generic in `P` (`centered_tail_integral_le`,
  `gaussianIntegrand_tail_norm_eq`); the wrapper chain of Corollary 4.9's coverage argument
  (`v(u) → ∞`, continuity, intermediate values) collapsed into `eventually_logRadius_covers_Ici`.
  Mathlib: `integral_gaussian`, `integral_add_compl`, `setIntegral_mono_set`,
  `Tendsto.atTop_div_const`, `Real.exp_half`.
- **B17 (Asymptotics/Framework, LowerBound/CappedMajorant, LowerBound/PhragmenLindelof)**:
  1,061 → 645 lines. The abstract lower/upper-bound framework lost its two intermediate `Prop`s
  and four wrappers; the capped majorant `h_{λ,D}` and the outer function `W[b]` of Lemma 3.2
  are `h_ℓD`, `W_b` with short lemma names; the Phragmén–Lindelöf strip principle
  (`horizontalStrip_norm_extension_majorization`) was restructured along Mathlib's
  `PhragmenLindelof.horizontal_strip` (which cannot be used directly: it needs `DiffContOnCl`, but
  only the modulus of `e^{-W[b]} Z` extends continuously) and is ready for `ForMathlib`. Mathlib:
  `Convex.linear_preimage`, `Real.one_lt_cosh`, `Real.cosh_le_cosh`, `RCLike.re_to_complex`.
- **B18 (LowerBound/CappedMajorization)**: 1,420 → 755 lines. Lemma 3.2's capped majorization
  `|Z(s+iσλ)| ≤ exp ∫ P_σ h_{λ,D}` now rests on one dominated-convergence workhorse
  (`tendsto_setIntegral_P_σ_mul`, generic in kernel, set and filter) for the boundary behaviour of
  `Re W[b]`, a shared Riemann-sum estimate `abs_sum_log_sqrtFactor_le`, and the growth bound
  `exists_abs_W_b_re_le`; the strip-trace extension is `stripTraceExtension`/`W_b_reExtension`
  (all now stated for a general continuous boundary datum `b` of linear growth, 2026-09-16).
  Mathlib: `Complex.re_add_im`, `IsBigO.of_bound`, `integral_add_compl`, `Filter.Tendsto.congr'`.

  default heartbeat budget with no exceptions. The centered-maximum argument of Lemma 3.3 is one
  `even_antitone_poisson_convolution_max`; the Poisson products and clipping limits are generic in
  the boundary datum (`scaled_poisson_product_integrable`, `tendsto_integral_poisson_clip`); the
  analytic core of the `L¹` bound for `Z` is `integral_norm_le_of_quadratic_majorant`, generic in
  `Z`. Mathlib: `Real.log_two_gt_d9`, `integral_sub_left_eq_self`, `Measure.integral_comp_mul_left`.
- **B20 (Asymptotics/Stirling, Admissible/Nonempty, Asymptotics/Main, UpperBound/Signs,
  Asymptotics/Manuscript)**: 1,367 → 842 lines, default heartbeats. The Stirling input for
  `v_d^{1/d}√d → √(2πe)` now comes from `Stirling.tendsto_stirlingSeq_sqrt_pi` +
  `Stirling.log_stirlingSeq_formula` in 15 lines; the even/odd dimension split remains because
  Mathlib has no Stirling asymptotic for `Real.Gamma` (only Bohr–Mollerup and the Euler limit);
  the `o(1)` "manuscript" forms of Theorem 1.1 collapsed into one lemma per form. Mathlib:
  `Real.exp_half`, `Real.pow_rpow_inv_natCast`, `Real.isLittleO_log_id_atTop`,
  `Real.Gamma_nat_add_one_add_half`, `Real.sqrt_div`.
- **B21 (SpherePacking/Basic, Periodic1, Periodic2)**: 2,354 → 1,889 lines (this code, from the
  Sphere-Packing-Lean project, was already dense), default heartbeats. **Mathlib reuse**:
  `measure_ball_pos`, `measure_ball_lt_top`, `Measure.finite_const_le_meas_of_disjoint_iUnion`,
  `ZSpan.setFinite_inter`, `ZLattice.rank`, `Homeomorph.smulOfNeZero`, `Measure.addHaar_ball`
  replaced ~150 lines of hand-rolled arguments; the `ENat` infinite-sum API (no Mathlib
  counterpart) is kept as a documented Mathlib-candidate block; the comparator definitions
  (`SpherePacking`, `SpherePackingConstant`, …) keep their exact bodies.
- **B22 (SpherePacking/PoissonSummation, SpherePacking/CohnElkiesBound)**: 2,350 → 1,413 lines,
  default heartbeats. **Mathlib reuse**: `UnitAddTorus.integral_preimage`,
  `UnitAddTorus.mFourierCoeff_eq_integral`, `IsOpenQuotientMap.piMap`,
  `QuotientAddGroup.isOpenQuotientMap_mk`, `Summable.tsum_finsetSum`,
  `integral_eq_zero_iff_of_nonneg`, `Complex.exp_conj`, `Metric.finite_isBounded_inter_isClosed`
  replaced ~300 lines; `Real.fourier_comp_linearEquiv` (Fourier transform under a linear
  equivalence) is a clear Mathlib candidate; the summability of lattice translates is stated for
  an arbitrary discrete lattice. Contract gap found: `CohnElkiesBound` uses two `Periodic1`
  declarations missing from the export list (kept by that agent).
- **B23 (PackingBound, SpherePacking/Radialization, Numerics, Manuscript, FullAdmissible)**:
  1,807 → 1,080 lines, default heartbeats. **Decimal certificate removed** (user instruction): all
  13 declarations of `Numerics` (the 30/33/36/40-digit bounds on `π`, `log 2`, `log(4/π)` and the
  exponent `criticalBinaryExponent_mem_Ioo_d30`) are gone; the module remains as a docstring-only
  stub and the field `base_two_decimal_certificate` was dropped from the two manuscript-conclusion
  structures. The main theorem now states the exact exponent `-½ log₂(2π/e)`
  (`FullMain.exact_binary_exponent`), whose positivity is `criticalBinaryExponent_pos`.
  **Radialization**: the generic orthogonal-average and Fourier-orbit layers (14 declarations) were
  replaced by direct proofs from the definition of `radialSymmetrizationAverage` plus one Fubini
  swap; `radialIsometrySchwartzOrbit` is `compIsometry` with mathlib-style lemma names.
  **FullAdmissible**: the nine-lemma symmetrization chain is three lemmas, the theorem →
  10-fold conjunction → theorem round trip is one `sharpFullCohnElkiesManuscriptConclusions`,
  and the toReal/`ℝ≥0∞` LP bounds are one `sphere_packing_le_radial_linear_program`.
  The comparator bound `PackingBridge.sphere_packing_le_linear_program : SpherePackingConstant d ≤
  ENNReal.ofReal (fullLinearProgram d)` (`0 < d`) was added. Comparator definitions/statements
  verified byte-identical to the originals. Duplication left in place (needs `Basic.lean` and the
  comparator-frozen structure): `SpherePacking.Alternative.{Ambient, Schwartz, IsRealValued,
  IsRadial, quotient}` mirror `CohnElkies.{Euclidean, TestFunction, IsRealValued, IsRadial,
  quotient}`, and `PackingBounds.FullAdmissible` bundles `Alternative.IsUnrestrictedAdmissible`.
  Mathlib: `abs_le_one_iff_mul_self_le_one`, `integral_re`/`integral_im`, `Integrable.of_bound`,
  `Measure.haarMeasure_self`, `IsHaarMeasure`/`IsProbabilityMeasure` instance paths.

- **C2 (UpperBound/Envelope1–3, Residues, Schwartz, SaddleContour, GammaPhase, SaddleTails1,2,4,
  FourierPair, Signs; new SelfFourier)**: 7,457 → 7,085 lines plus 271 new; see §1.6 for the
  generic-`P` design. Left in place (now unused): `exists_±Polynomial_uniform_norm_ratio` in
  `ShellEstimates1`.

### Heartbeats

The original file sets `maxHeartbeats 800000` globally (and `1600000` for the numeric
certificates). Following the user's instruction the default budget is kept: the global options
are removed from every module and proofs are made to compile under the default; the only
exceptions are scoped `set_option maxHeartbeats N in` declarations, listed here:

Result of the pass (groups D0a–D0d, plus the golfing groups B19–B23 which removed the option
themselves): **no declaration needed a scoped exception**. In every module the global
`set_option maxHeartbeats 800000` (and the `1600000` of the numeric certificates) turned out to be
vestigial: deleting the line was enough, and the proofs compile under the default `200000` with
large margins (spot checks: all modules of D0c compile at `maxHeartbeats 50000`, i.e. a 4× margin,
also with the lakefile options `maxSynthPendingDepth = 3`, `relaxedAutoImplicit = false`
applied by `-D`; note that `lake env lean` ignores the lakefile's `[leanOptions]`, so the final
`lake build` is the authoritative check). Two golfs in B23 were reverted because they would have
exceeded the default budget (`Measurable.comp'` for `measurable_orthogonalAction_inv` times out
at `whnf`; `orthogonalMatrixOfIsometry_action` needs an intermediate `change`). The two
`set_option backward.*` lines are kept for now (to be tested separately).

Scoped exceptions: **none**.

## 4. Comparator

(Since 2026-12-16 the check is run by Lean's own `lake comparator`, see §14; the mentions of the
`Comparator` package, `landrun` and `lean4export` below describe the setup until then.)

Set up as in `openai/ten-proofs`: `lakefile.toml` requires `Comparator` (the tag matching the
toolchain, `v4.34.0` since 2026-09-18) and defines the library `ComparatorChallenges` with the single module
`ComparatorChallenges/CohnElkies.lean`, which imports only Mathlib and states (with `sorry`)
Theorem 1.1 in both forms (`PackingBounds.FullMain.exact_limit`, `exact_binary_exponent`), the
packing consequences (`PackingBounds.PackingBridge.sphere_packing_le_linear_program`, which was
missing from the original file and is now proved, and `sphere_packing_sharp_asymptotic_upper`)
and Theorem 1.2 (`CohnElkies.signUncertaintyConstant_div_sqrt_tendsto`, in `ℝ≥0∞`, for the `L¹`
class `SignEigenfunction`). The linear-program and packing definitions are those of OpenAI's
challenge `A_SpherePacking.lean` (its three redundant ad-hoc instances are dropped; the decimal
certificate and the bundled conclusions are not part of the challenge). Configuration:
`ComparatorChallenges/CohnElkies.json` (permitted axioms `propext`, `Quot.sound`,
`Classical.choice`; `enable_nanoda`); run `lake exe comparator ComparatorChallenges/CohnElkies.json`
with `landrun`, `lean4export` and `nanoda_bin` on `PATH`; the workflow
`.github/workflows/comparator.yml` builds those tools (landrun needs Linux) and runs the check in CI.
Locally (macOS) the check was run with the `fake-landrun.sh` shim shipped with the comparator:
after the semantic tasks, `lake exe comparator` on all five theorems reported
"Your solution is okay!" (statements identical, axioms `propext`/`Quot.sound`/`Classical.choice`
only, Lean kernel replay accepted; nanoda disabled locally, enabled in CI).

Two facts learned the hard way:
- `lean4export` must be built with the project's exact toolchain (`lake build
  @lean4export/lean4export` from the project root does this), since it loads the project's
  `.olean` files;
- the comparator compares the challenge and the solution constant by constant, including the
  auxiliary constants `foo._proof_n` into which Lean abstracts proof terms occurring in
  definitions (e.g. the `Nat.AtLeastTwo 2` instance behind a numeral `2`). Those auxiliaries are
  deduplicated only *within one file* and named after the first declaration that needs them, so a
  definition split over several modules elaborates to *different* constants than the same
  definition in the single-file challenge (`fullLinearProgram` referred to
  `PackingBounds.fullLinearProgram._proof_1` instead of `CohnElkies.unitBallVolume._proof_1`).
  Therefore all challenge definitions are kept as one verbatim, contiguous block at the top of
  `CohnElkies/Basic.lean` (`section ComparatorDefinitions`), which must never be edited.

## 5. Radial reduction: `𝒜_d` without radiality (2026-09-14, task R1)

The owner asked to drop the field `radial` from `Admissible` and to prove the reduction step of
report §2.1. Result:

- `CohnElkies.Admissible d` is now `abbrev Admissible (d) := PackingBounds.FullAdmissible d`, the
  class `𝒜_d` of equation (2) (no radiality); `quotient`, `quotientSet`, `LP` are `abbrev`s of the
  comparator's `fullQuotient`, `fullQuotientSet`, `fullLinearProgram`, so `LP_d` (equation (3)) is
  defined once. The radial class is `structure RadialAdmissible (d) extends toAdmissible :
  Admissible d where radial : IsRadial function` (`𝒜_d^rad`, §2.1).
- New module `CohnElkies/Admissible/Radialization.lean` (report §2.1): `Admissible.radialize :
  Admissible d → RadialAdmissible d` (rotational average over `O(d)`), `radialize_apply`,
  `radialize_apply_zero`, `fourier_radialize_apply_zero`, `quotient_radialize`,
  `normalizedCost_radialize`, `radialize_nonpos_of_le_norm` (nonpositivity outside a ball of any
  radius is preserved), `range_radialAdmissible_eq`, `quotientSet_eq_radial`, `LP_eq_radial`,
  `normalizedProgram_eq_radial`.
- Radiality is used only in `LowerBound/Balanced` (the anti-self-Fourier witness `𝓕h - h`), now
  stated for `RadialAdmissible`; `uniformAdmissibleLowerBound_of_signRadius` (Theorem 3.8 before
  Stirling) holds for every `f ∈ 𝒜_d` by radializing first. The saddle-source construction
  (`saddleSourceAdmissible`) and the bump autocorrelation (`autocorrelationAdmissible`) are
  `RadialAdmissible` and enter `𝒜_d` through `toAdmissible`. Everything downstream (sandwich
  framework, Stirling, Theorem 1.1 in all forms, `Δ_d ≤ LP_d`) is stated for `𝒜_d`/`LP_d` directly.
- The "full" layer disappeared: `FullAdmissible.lean` was deleted (its content is in
  `Admissible/Radialization`, `PackingBound`, `Manuscript`, `SpherePacking/Radialization`). The
  comparator theorem names and statements are unchanged (now in `PackingBound.lean`), and
  `PackingBounds.SharpFullCohnElkiesManuscriptConclusions` is kept (in `Manuscript.lean`).

Rename table (old → new; "deleted: …" means subsumed):

| old | new |
|---|---|
| `CohnElkies.Admissible` (structure, radial) | `CohnElkies.Admissible` (abbrev of `PackingBounds.FullAdmissible`; meaning: `𝒜_d`, no radiality) |
| `CohnElkies.Admissible.mk`/`.radial` | `CohnElkies.RadialAdmissible.mk`/`.radial` (parent projection `RadialAdmissible.toAdmissible`) |
| `CohnElkies.quotient`, `quotientSet`, `LP` (defs, radial program) | same names, `abbrev`s of `PackingBounds.fullQuotient`, `fullQuotientSet`, `fullLinearProgram` |
| `PackingBounds.FullAdmissible.radialization` | `CohnElkies.Admissible.radialize` |
| `PackingBounds.FullAdmissible.quotient_radialization` | `CohnElkies.Admissible.quotient_radialize` |
| `PackingBounds.fullQuotientSet_eq_radial` | `CohnElkies.quotientSet_eq_radial` |
| `PackingBounds.fullLinearProgram_eq_radial` | `CohnElkies.LP_eq_radial` |
| `PackingBounds.fullQuotientRootSet_eq_radial` | deleted: the two sets are definitionally equal |
| `PackingBounds.radialToFull` | deleted: subsumed by `CohnElkies.RadialAdmissible.toAdmissible` |
| `PackingBounds.fullQuotient_radialToFull` | deleted: `rfl` |
| `PackingBounds.fullQuotientSet_eq_radial_iff` | deleted: subsumed by `CohnElkies.range_radialAdmissible_eq` |
| `PackingBounds.RadialMain.exact_limit`, `exact_binary_exponent` | deleted: subsumed by `PackingBounds.FullMain.exact_limit`, `exact_binary_exponent` |
| `PackingBounds.PackingBridge.sphere_packing_le_radial_linear_program` | deleted: subsumed by `PackingBounds.PackingBridge.sphere_packing_le_linear_program` |
| `CohnElkies.SharpCohnElkiesManuscriptConclusions`, `sharpCohnElkiesManuscriptConclusions` | deleted: subsumed by `PackingBounds.SharpFullCohnElkiesManuscriptConclusions`, `sharpFullCohnElkiesManuscriptConclusions` |
| `CohnElkies.manuscriptQuotientRootSet_eq_literal` | `PackingBounds.manuscriptQuotientRootSet_eq_literal` |
| `SpherePacking.Alternative.radialSymmetrizationAverage_nonpos_of_one_le_norm` | `SpherePacking.Alternative.radialSymmetrizationAverage_nonpos_of_le_norm` (any radius) |
| `SpherePacking.Alternative.fourier_radialSymmetrization` | unchanged, moved to `SpherePacking/Radialization.lean` |
| `CohnElkies.autocorrelationAdmissible`, `saddleSourceAdmissible` | unchanged names, type `RadialAdmissible d` |
| `CohnElkies.balancingScale`, `balanced`, … , `normalizedCost_ge_of_no_antiSelfFourierWitness` (`LowerBound/Balanced`) | unchanged names, argument `f : RadialAdmissible d`, costs of `f.toAdmissible` |
| module `CohnElkies.FullAdmissible` | deleted |

### 5.1 One rotational average (2026-09-14, task R2)

The project had two copies of the report's rotational average: `radialSymmetrizationAverage` for
Schwartz functions (namespace `SpherePacking.Alternative`, inherited from the original file) and
`rotationalAverage` for integrable functions (added with the `L¹` theory). They are now one
definition in the new module `CohnElkies/Radialization.lean` (namespace `CohnElkies`, imports
`Basic` and `SchwartzTools`), which also holds the orthogonal group, its action and its Haar
probability measure:

```
def rotationalAverage (g : Euclidean d → E) (x : Euclidean d) : E :=
  ∫ U : OrthogonalGroup d, g (orthogonalAction U x) ∂radialOrthogonalHaar d
def rotationalAverageSchwartz (f : TestFunction d) : TestFunction d
@[simp] theorem rotationalAverageSchwartz_apply : rotationalAverageSchwartz f x = rotationalAverage f x
theorem fourier_rotationalAverageSchwartz : 𝓕 (rotationalAverageSchwartz f) = rotationalAverageSchwartz (𝓕 f)
```

Every general property (rotation invariance, radiality, value at the origin, real and imaginary
parts, sign preservation outside a ball of any radius, continuity, integrability, `‖ℛg‖₁ ≤ ‖g‖₁`,
commutation with `𝓕`) is stated once for `rotationalAverage`; the Schwartz lemmas are
specializations, and `Admissible.radialize` and `SignEigenfunction.radialize` are both built on it.
`CohnElkies/SpherePacking/Radialization.lean` is deleted and the namespace `SpherePacking.Alternative`
is gone; the three radialization modules went from 1,062 to 945 lines. Three lemmas gained a
`Continuous g` hypothesis, which the `ℂ`-valued statement genuinely needs (`integral_re` requires
integrability); the Schwartz call sites supply it.

**`g(Ux)` versus `g(U⁻¹x)`**: the module first used `g(U⁻¹x)`, because only *left* invariance of
the Haar measure is then needed for rotation invariance of the average (the substitution `U ↦ AU`
gives `(AU)⁻¹(Ax) = U⁻¹x`), and that is what Mathlib's `IsHaarMeasure` provides, whereas Mathlib
has `IsInvInvariant` only for commutative groups and no unimodularity API. On 2026-09-20 (§8) the
definition was changed to the report's `g(Ux)`, whose invariance is the substitution `U ↦ UA`,
i.e. the *right* invariance of the Haar measure; this is now proved for every Haar measure on a
compact group (`CohnElkiesForMathlib/MeasureTheory/Measure/Haar/Compact.lean`: right translation
is left translation followed by conjugation, a continuous automorphism, which preserves the Haar
measure by `MonoidHom.measurePreserving`).

## 6. Toolchain update to Lean/Mathlib `v4.34.0` (2026-09-18)

At the owner's request the project moved from Lean `v4.33.1` + Mathlib `v4.33.1` to Lean `v4.34.0`
+ Mathlib `v4.34.0` (`lean-toolchain`, `lakefile.toml`: `mathlib`, `Comparator` and
`VersoBlueprint` all at their `v4.34.0` tags; `lake update`, Mathlib cache fetched). The reference
copy of OpenAI's `SpherePacking.lean` (which builds only with `v4.33.1`) and its `SpherePacking`
library were removed from the repository; the file is `openai/ten-proofs` at commit `94bc0feb`.
The library needed very few changes:

- `CohnElkiesForMathlib`: `Finset.prod_le_prod` (ordered semiring version) is now
  `Finset.prod_le_prod₀`; `eLpNorm_le_of_ae_bound` takes an `AEStronglyMeasurable` argument, and
  `MemLp f p μ` is now *defined* as `eLpNorm f p μ < ∞` (with `eLpNorm f p μ = ∞` for
  non-measurable `f`), so `memLp_indicator_of_ae_norm_le` no longer builds a pair
  (`eLpNorm_indicator_le_of_ae_norm_le` gained the measurability hypothesis);
  `AddSubgroup.isClosed_of_discrete` → `isClosed_of_discreteTopology`; in
  `Topology/Algebra/InfiniteSum/ENat.lean` one higher-order unification needed the function made
  explicit.
- `CohnElkies`: no errors at all; deprecations `if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`
  (25 occurrences), `Isometry.antilipschitz` → `antilipschitzWith`, and `mul_le_one₀` (removed,
  replaced by `mul_le_of_le_one_left` + `trans`).
- Blueprint and comparator: unchanged sources; the `v4.34.0` tags build.

Full gate (`LEAN_NUM_THREADS=2 lake build`), blueprint library, site and comparator run as before.
## 7. The upper half-plane Poisson principle and the report's proof of Lemma 3.2 (2026-09-19)

The report proves the interior bound of Lemma 3.2 ("the strip Poisson principle [Ahl79]") by
mapping the strip conformally onto the upper half-plane and applying the Poisson principle to the
subharmonic function `log|Z|`, with the lower-boundary majorant `min{h_λ, D}` and the
upper-boundary majorant `0`. Until now the formalization proved the strip principle by a
Phragmén–Lindelöf argument inside the strip (§1.3, §1.6). At the owner's request ("formalize the
upper half plane Poisson principle and use it to give another proof of Lemma 3.2 … formalize *the*
proof of the report") the half-plane route is now formalized and is the proof on the main chain;
the Phragmén–Lindelöf proof is kept as an alternative in a leaf module. Branch `poisson-principle`.

**What Mathlib (v4.34.0) has and lacks.** Harmonic functions on inner product spaces
(`InnerProductSpace.HarmonicAt/HarmonicOnNhd/HarmonicContOnCl`, the mean value property
`HarmonicOnNhd.circleAverage_eq`, Liouville, harmonic conjugates on balls and on `ℂ`,
`AnalyticAt.harmonicAt_re/_im/_log_norm` away from zeros), the Poisson kernel and the Poisson/
Herglotz–Riesz formula for *discs* (`poissonKernel`, `herglotzRieszKernel`), Jensen's formula
(`AnalyticOnNhd.circleAverage_log_norm`, `MeromorphicOn.circleIntegrable_log_norm`), the maximum
modulus principle, the Phragmén–Lindelöf principles for strips, quadrants and half-planes (all
requiring `DiffContOnCl`), `UpperSemicontinuous.measurable`, `UpperHalfPlane.isOpen_upperHalfPlaneSet`.
Missing: subharmonic functions altogether, the Poisson kernel/integral of the half-plane, harmonic
measure, the Dirichlet problem, Fatou-type boundary theory. Two conventions shape the design:
`Real.log 0 = 0`, so the real-valued `log ‖f‖` is *not* subharmonic at the zeros of `f` and the
theory must be `EReal`-valued (`⊥ = −∞` at zeros); and circle integrals of `EReal`-valued
functions do not exist, so the sub-mean-value inequality is required for all truncations
`max u a`, `a : ℝ`, which are bounded and measurable on circles.

**New Mathlib-candidate modules** (`CohnElkiesForMathlib/Analysis/Complex/`, 1,240 lines, depending
only on Mathlib, standard axioms; the line counts are after the `/cleanup` pass and the
`Defs`/`Basic` split described at the end of this section):

- `Subharmonic/Defs.lean` (175 lines): `EReal.truncateToReal a x = (max x a).toReal` with its
  API; `SubharmonicOn u U` (`u : ℂ → EReal`: `UpperSemicontinuousOn`, `u ≠ ⊤`, and
  `∀ z ∈ U, ∀ᶠ r in 𝓝[>] 0, ∀ a, u z ≤ circleAverage (truncateToReal a ∘ u) z r`), the circle
  integrability of the truncations and `SubharmonicOn.mono`.
- `Subharmonic/Basic.lean` (297 lines): `HarmonicOnNhd.subharmonicOn`, `SubharmonicOn.add_harmonic/sub_harmonic/add_const/sub_const`,
  `AnalyticOnNhd.subharmonicOn_log_enorm` and `subharmonicOn_log_norm` (`log ‖f‖` with `⊥` at
  zeros, via Jensen's formula: the divisor term is nonnegative, and `log ‖f‖` and the truncation of
  `ENNReal.log ‖f‖ₑ` differ only on the discrete zero set); the upper semicontinuous
  regularization `x ↦ limsup u (𝓝[s] x)` (`upperSemicontinuous_limsup_nhdsWithin`,
  `UpperSemicontinuousOn.limsup_nhdsWithin_eq`); the strong maximum principle
  `SubharmonicOn.eqOn_const_of_isMaxOn` (an interior maximum forces `u = max` near the point: the
  sub-mean-value inequality for the truncations gives `u = max` a.e. on small circles, and the set
  `{u < max}` is open) and the weak one `SubharmonicOn.le_zero_of_limsup_frontier` on a bounded
  open preconnected set with boundary condition `limsup u (𝓝[Ω] ζ) ≤ 0` (the regularization
  attains its maximum on the compact closure).
- `PoissonHalfPlane.lean` (452 lines, namespace `Complex`): `poissonKernelHalfPlane z x =
  π⁻¹ Im z / ((x − Re z)² + (Im z)²)`, positivity, mass `1`, `P(z,x) ≤ C(A,η)/(1+x²)` for `z` in a
  compact part of `ℍ`, harmonicity in `z`; `poissonIntegralHalfPlane b z = ∫ P(z,x) b(x) dx` for
  `b(x)/(1+x²)` integrable, with `_const/_add/_mono` and the bounds `inf b ≤ P[b] ≤ sup b`; the Nevanlinna integral `π⁻¹ ∫ ((x − z)⁻¹ − x/(1+x²)) b(x) dx`,
  holomorphic on `ℍ` by differentiation under the integral sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`),
  whose imaginary part is `P[b]` (`harmonicOnNhd_poissonIntegralHalfPlane`); the boundary values
  `tendsto_poissonIntegralHalfPlane_of_continuousAt : P[b](z) → b(x₀)` as `z → x₀` within `ℍ` at
  continuity points; the monotone convergence `P[max b (−n)] → P[b]`.
- `Subharmonic/HalfPlane.lean` (316 lines): the auxiliary harmonic functions
  `logNormRatio x₀ z = log ‖(z − x₀)/(z − x₀ + 2i)‖ ≤ 0` (`→ −∞` at `x₀`) and
  `negLogNormAddI z = −log ‖z + i‖ ≤ −log(‖z‖ − 1)`; the **extended maximum principle**
  `SubharmonicOn.le_zero_of_halfPlane` (subharmonic on `ℍ`, bounded above, `limsup ≤ 0` at every
  real point outside a finite set `E` ⇒ `u ≤ 0`; proof: `u + ε h ≤ 0` on half-discs of radius `R`
  with `M − ε log(R − 2) ≤ 0`, then `ε → 0`); **Ahlfors's Poisson principle**
  `SubharmonicOn.le_poissonIntegralHalfPlane` (`limsup u ≤ b x` outside `E`, `b` continuous
  outside `E` with `b/(1+x²)` integrable ⇒ `u ≤ P[b]` on `ℍ`; proof: `u − P[bₙ]` for the
  truncations `bₙ = max b (−n)`, then `n → ∞`) and its form
  `AnalyticOnNhd.log_norm_le_poissonIntegralHalfPlane` for bounded analytic `f` (`‖f‖ ≤ exp P[b]`),
  with the helper `Filter.Tendsto.limsup_log_norm_le` converting a limit `f → f₀`, `‖f₀‖ ≤ e^c`
  into `limsup log ‖f‖ ≤ c`.

**The conformal transfer** (`CohnElkies/LowerBound/StripToHalfPlane.lean`, 328 lines):
`stripToHalfPlane ℓ t = exp(π(t + iℓ)/(2ℓ))` (`= stripConformalMap ℓ t 0`) and its inverse
`halfPlaneToStrip ℓ w = (2ℓ/π) log w − iℓ` (principal branch; analytic on `ℍ`, mapping `ℍ` into
the open strip, continuous up to `ℝ ∖ {0}` with `w → x > 0 ↦ (2ℓ/π) log x − iℓ` on the lower edge
and `w → x < 0 ↦ (2ℓ/π) log(−x) + iℓ` on the upper edge, by
`Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero`); the edge images `y − iℓ ↦
e^{πy/(2ℓ)}`, `y + iℓ ↦ −e^{πy/(2ℓ)}`, `s + iσℓ ↦ e^{πs/(2ℓ)} e^{iθ σ}`; the transported datum
`halfPlaneDatum ℓ b x = b((2ℓ/π) log x)` for `x > 0`, `0` for `x ≤ 0` (continuous off `0`;
`halfPlaneDatum ℓ b x / (1 + x²)` integrable for continuous `b` with `|b y| ≤ A(1+|y|)`, by
`x = e^u` and the weight bound `e^u/(1 + e^{2u}) ≤ e^{−|u|}`); and the **harmonic-measure
identity** `poissonIntegralHalfPlane_halfPlaneDatum : P[halfPlaneDatum ℓ b](Φ(s + iσℓ)) =
∫ P_σ(T) b(s − ℓT) dT` for every `b`, from the algebraic identity
`π⁻¹ ρ sin θ/((x − ρ cos θ)² + ρ² sin² θ) · (π/(2ℓ)) x = sin θ/(4ℓ((ρ/x + x/ρ)/2 − cos θ))` under
`x = e^{πy/(2ℓ)}` (`MeasureTheory.integral_comp_exp`) and `stripPoisson_integral_changeVariables`;
the masses `M_σ` of the lower edge and `(1+σ)/2` of the upper edge
(`poissonIntegralHalfPlane_halfPlaneDatum_one`, `poissonIntegralHalfPlane_indicator_Iic`).

**The report's proof of the strip principle** (`CohnElkies/LowerBound/CappedMajorization.lean`,
now 276 lines, imports `StripToHalfPlane`, `CappedMajorant` and `Subharmonic/HalfPlane`):
`norm_le_exp_integral_P_σ_of_strip` keeps its name and its statement for *bounded* `Z`
(`DiffContOnCl` on the strip, `‖Z‖ ≤ K`, continuous `b` with `|b y| ≤ A(1+|y|)`,
`‖Z(y − iℓ)‖ ≤ e^{b y}`, `‖Z(y + iℓ)‖ ≤ 1` ⇒ `‖Z(s + iσℓ)‖ ≤ exp ∫ P_σ(T) b(s − ℓT) dT`; the
unused `0 ≤ A` hypothesis was dropped) and is proved in 35 lines: `F = Z ∘ halfPlaneToStrip ℓ` is
analytic and bounded on `ℍ`, `F → Z(t)` at the real points `x ≠ 0` with `t` the corresponding
edge point, `Filter.Tendsto.limsup_log_norm_le` gives `limsup log ‖F‖ ≤ halfPlaneDatum ℓ b x`,
`AnalyticOnNhd.log_norm_le_poissonIntegralHalfPlane` with `E = {0}` gives `‖F‖ ≤ exp P[datum]`,
and at `w = Φ(s + iσℓ)` the inverse relation and the harmonic-measure identity finish. Lemma 3.2's
capped bound `norm_Z_g_le_exp_integral_of_cap` and `exists_capped_poisson_majorization` are its
instances as before (statements unchanged, so `CenteredMax.lean` and everything downstream are
untouched apart from `CenteredMax` now importing `LimitingDensity` directly). The
Phragmén–Lindelöf material (kernel first-moment bounds, `W_b`, its traces, the PL argument) moved
verbatim to the leaf module `CohnElkies/LowerBound/PhragmenLindelofMajorization.lean` (751 lines,
imported only by the root): `norm_le_exp_integral_P_σ_of_strip_of_isBigO` (the growth version,
formerly `norm_le_exp_integral_P_σ_of_strip`), `norm_le_exp_integral_P_σ_of_strip_phragmenLindelof`
(the bounded case, a second proof of the main theorem) and
`norm_Z_g_le_exp_integral_of_cap_phragmenLindelof`, `exists_capped_poisson_majorization_phragmenLindelof`
(Lemma 3.2 by Phragmén–Lindelöf). Blueprint: new group "Subharmonic functions and the Poisson
principle for the half-plane" in the preliminaries chapter (`def_subharmonic`,
`lemma_log_norm_subharmonic`, `lemma_subharmonic_maximum_principle`, `def_halfplane_poisson_kernel`,
`lemma_halfplane_poisson_harmonic`, `lemma_halfplane_extended_maximum_principle`,
`thm_halfplane_poisson_inequality`, `cor_halfplane_poisson_inequality_log`), the harmonic-measure
node `lemma_strip_harmonic_measure`, `lemma_strip_poisson_inequality` restated for bounded `Z` with
the report's proof, and in the Differences chapter the Phragmén–Lindelöf section rewritten as an
alternative proof (`lemma_strip_poisson_inequality_phragmen_lindelof`) plus a section on the Mathlib
gaps listed above.

**Incident (2026-09-19).** A `lake serve` process started by an old `lean-lsp-mcp` instance
*before* the toolchain bump (Lean `v4.33.1`) answered an agent's single `lean_diagnostic_messages`
request, ran `lake setup-file` with the wrong toolchain and rewrote 502 dependency `.olean`s
(Batteries, Aesop, Qq, ProofWidgets, parts of Mathlib) in `v4.33.1` format, breaking every compile
("incompatible header"). Repaired with the Mathlib cache (`lake exe cache get`, or
`lake env .lake/packages/mathlib/.lake/build/bin/cache unpack!`), which restores the dependency
oleans without a Lake build; the project's own `.lake/build` was not affected. Lessons: after a
toolchain change kill every language server (`pkill -f "lake serve"`, and the MCP servers that
own them) before any LSP request; the lean-lsp tools trigger `lake setup-file` builds of a file's
imports, which is also hazardous while other agents edit imported modules — with agents running,
verify only with `lake env lean`.

**`/cleanup` pass (2026-09-20, at the owner's request, to make the pull request easier to
review).** The five new/rewritten Lean files were audited declaration by declaration with the
mathlib-quality `/cleanup` procedure (audit report, `have` scan, simp squeezing, deep golf with
`lean_multi_attempt`, verification with `lean_diagnostic_messages` and a final lint run with
Mathlib's standard linter set), one worker agent per file, two files at a time (files in the
same import chain never concurrently; oleans of a round rebuilt with `lake build <module>` before
the next round), under the project's contract: no statement, name, visibility or declaration
order changed (checked by a script comparing every declaration header with `HEAD`), `fun x ↦`,
default heartbeats, docstrings kept. Result: 2,244 → 1,804 lines (−20 %):
`Subharmonic/Basic.lean` 518 → 432 (before the `Defs`/`Basic` split below), `PoissonHalfPlane.lean`
597 → 452 (9 unused lemmas
deleted: `poissonKernelHalfPlane_nonneg`, `poissonKernelHalfPlane_le`,
`harmonicOnNhd_poissonKernelHalfPlane`, `poissonIntegralHalfPlane_neg/_sub/_const_mul`,
`abs_poissonIntegralHalfPlane_le`, `continuousOn_poissonIntegralHalfPlane`,
`antitone_poissonIntegralHalfPlane_max`), `Subharmonic/HalfPlane.lean` 382 → 316,
`StripToHalfPlane.lean` 464 → 328 (13 unused lemmas deleted: the `stripToHalfPlane_re`/`norm`/
`ne_zero`/`hasDerivAt`/`differentiable`/`continuous` facts, `stripToHalfPlane_halfPlaneToStrip`,
`halfPlaneToStrip_analyticOnNhd`/`differentiableOn`, the edge images
`stripToHalfPlane_ofReal_sub_I_mul`/`_add_I_mul`, `halfPlaneDatum_exp`,
`poissonIntegralHalfPlane_halfPlaneDatum_of_mem_strip`), `CappedMajorization.lean` 283 → 276.
Typical simplifications: single-use `have`s inlined, tactic blocks turned into terms
(`(le_max_left x a).trans_eq (coe_truncateToReal hx).symm`, `toReal_le_toReal …`), `calc`
chains collapsed to `.trans`, `abs_le` case splits replaced by `abs_le_max_abs_abs`,
`Metric.eventually_closedBall_subset`/`eventually_nhds_nhdsWithin` instead of ε-extractions,
`Finset.sum_le_sum_of_subset_of_nonpos` instead of `add_sum_erase`, `normSq_pos` instead of a
`nlinarith` argument, majorants chosen so that their integrability is a term. Mathlib-naming
facts recorded on the way: `LE.le.not_lt`/`LT.lt.not_le` are now `LE.le.not_gt`/`LT.lt.not_ge`;
`Set.setOf_subset_setOf` is deprecated; `field_simp` discharges `(π : ℂ) ≠ 0` by itself.

**`Defs`/`Basic` split (2026-09-20, at the owner's request).** `Subharmonic/Basic.lean` was split
Mathlib-style (cf. `Mathlib/Analysis/Calculus/FDeriv/Defs.lean`, `Analysis/InnerProductSpace/Defs.lean`)
into `Subharmonic/Defs.lean` (175 lines: `EReal.truncateToReal` and its API, the structure
`SubharmonicOn`, the circle integrability of the truncations, `SubharmonicOn.mono` and the open-set
form of the sub-mean-value inequality — the definitions and the minimal API needed to state and
use them; imports only Mathlib) and `Subharmonic/Basic.lean` (297 lines: the theory — harmonic ⇒
subharmonic, `log ‖f‖`, the regularization and the maximum principles; imports `Defs`). The cut
is a single point of the old file; every declaration moved verbatim (byte-identical bodies,
checked with `diff`), and `HalfPlane.lean` and the `CohnElkies` modules are unchanged. The
directory `CohnElkiesForMathlib/Analysis/Complex/Subharmonic/` was kept: it mirrors Mathlib's
`Mathlib/Analysis/Complex/Harmonic/` (harmonic functions on `ℂ`), next to which
`PoissonHalfPlane.lean` mirrors `Mathlib/Analysis/Complex/Poisson.lean` (the disc kernel).

## 8. API changes at the owner's request (2026-09-20)

- **`Real.digamma` as the real part of `Complex.digamma`.** `Real.digamma x` is now defined as
  `(Complex.digamma x).re`, following Mathlib's convention for the real versions of complex
  functions (`Real.Gamma s = (Complex.Gamma s).re`), instead of `logDeriv Real.Gamma`. The former
  definition is the theorem `Real.digamma_eq_logDeriv_Gamma` (for every real `x`, both sides
  vanishing at the poles), and `Complex.digamma_ofReal : Complex.digamma x = Real.digamma x` says
  that `Complex.digamma` is real on the real axis; the bridge is
  `Complex.deriv_Gamma_ofReal : deriv Complex.Gamma x = deriv Real.Gamma x` away from the poles
  (uniqueness of the derivative of `y ↦ (Γ y : ℂ)`). The rest of the file
  (`Analysis/SpecialFunctions/Gamma/Digamma.lean`) and everything downstream is unchanged, as all
  uses go through `digamma_eq_deriv_log_comp_Gamma`; `Real.digamma_eq_complex_re` (now `rfl`) is
  gone.
- **The rotational average is `∫ g(Ux) dU`**, as in the report, instead of `∫ g(U⁻¹x) dU`; the
  right invariance of the Haar measure of the compact group `O(d)` that its rotation invariance
  needs is the new Mathlib-candidate module `MeasureTheory/Measure/Haar/Compact.lean` (§5.1).
  Renamed: `continuous_comp_orthogonalAction_inv` → `continuous_comp_orthogonalAction_prod`,
  `integrable_comp_orthogonalAction_inv` → `integrable_comp_orthogonalAction_haar`,
  `integrable_prod_comp_orthogonalAction_inv` → `integrable_prod_comp_orthogonalAction`;
  `Radialization.lean` lost 22 lines.
- **`Xline` removed.** `X_fℝ hd f t` is defined directly as `mellin (radialProfile hd f) (d/2 - I t)`
  (`Radial.lean`); the general-line version `Xline ℓ g t` and its lemma `mellinFrequency_eq_fourier`
  had no other use (`X_fℝ_eq_fourier` now calls Mathlib's `mellin_eq_fourier`).
- **Structure fields documented.** Every field of `PackingBounds.FullAdmissible`, `SpherePacking`,
  `PeriodicSpherePacking` and `CohnElkies.SignEigenfunction` carries a docstring, so that the
  Verso blueprint no longer warns (`'… is not documented'`) when it renders these structures.
- **`le_zero_of_halfPlane` docstrings.** The module and theorem docstrings of
  `Subharmonic/HalfPlane.lean` described the proof as "Phragmén–Lindelöf"; they now say what the
  proof does (auxiliary harmonic barriers + `SubharmonicOn.add_harmonic` + the weak maximum
  principle `SubharmonicOn.le_zero_of_limsup_frontier`), noting that the barrier device is the
  one of Phragmén–Lindelöf but that no Phragmén–Lindelöf theorem is invoked.
- **Blueprint: one Lean declaration per claim.** Nodes that stated several claims (or defined
  several objects) under a single `lean :=` link were split — 114 → 208 nodes — each claim now
  linked to its own declaration (several tightly related declarations may share a node through
  `(lean := "A, B")`). Examples: (13) is four lemmas (`integral_abs_logProfile`,
  `integral_logProfile`, `setIntegral_Iic_abs_logProfile`,
  `Z_g_shifted_eq_fourier`); (15)/(18) are `def_strip_poisson_kernel`
  (`P_σ`, `θ`), `lemma_strip_poisson_kernel_properties`, `def_strip_poisson_mass` (`M_σ`),
  `def_strip_poisson_majorant` (`H_σ`); Lemma 3.2 is holomorphy/boundedness, (16), (17) and the
  interior bound `norm_Z_g_le_exp_H_σ`; Lemmas 3.3–3.6, the harmonic-measure lemma, the
  rotational-average lemma, (7), (8), the Poisson kernel/integral, Lemmas 4.2–4.10, (38)–(49),
  Theorems 1.1/1.2 (equivalent forms), Proposition A.1 and the Cohn–Gonçalves lemmas were split
  likewise. Every `lean :=` name is checked by a `#check @Name` scratch file
  (`scratchpad/CheckNames.lean`, 382 names).
- **Blueprint: group titles.** The body of a `:::group` directive is rendered as the group's
  title, so the six groups now have two-to-four-word titles ("Radial reduction", "Radial Mellin
  transform", "Poisson principle", "Mellin-strip estimates", "Mellin ansatz", "Saddle geometry");
  their former descriptions are ordinary prose after the directive.
- **Blueprint: the upper-bound ansatz.** The "Outline of the construction" of the upper-bound
  chapter, previously a paraphrase of the report's §4.1, was rewritten (concisely) after the
  owner's blog digest: Mellin data `X_{f_j} = E_λ P_j(t/λ)` with the polynomials chosen for the
  Fourier symmetries, reality, the origin values and the signs of `P_j(iu)`; the contour shift and
  the definition of `v(u)` by `L_u'(0) = 0`; the damping `D_u` as an integral against
  `μ + λ w cosh`, hence the ideal density `w_*`, why it cannot be used, the truncation/taper `w_s`
  and the positive shell `w_B`; and the limiting radius `1/π` via Wallis.

## 9. Blueprint: a group for Appendix A (2026-09-21)

- The Appendix A chapter had no `:::group`, so its 21 nodes appeared one by one in the Group View
  of the dependency graph (the owner: "make a blueprint group for Proposition A.1
  (`A₊(d) < A₋(d)`)"). The seventh group `grp_appendix_a` ("Comparison of the constants"),
  declared at the top of the chapter, now contains the whole chapter — the owner's choice over a
  separate group for the Cohn–Gonçalves existence theorem, which the report only cites. The
  chapter text is split into two sections: "Proposition A.1: the tail-integration operator"
  ((87), the weighted integrability, (88), (89), `prop_a_1`, `prop_a_1_sign_radius`, and, moved up
  next to the proposition as in the report, `cor_a_plus_lt_a_minus` and
  `cor_sign_uncertainty_constant_lt_top`) and "Existence of extremizers" (the eleven
  Cohn–Gonçalves nodes). Statements, proofs and `lean` links are unchanged.

## 10. Minimal imports (2026-09-28)

- **No file imports all of Mathlib any more.** The 23 files that had `import Mathlib` (the 18
  `CohnElkiesForMathlib` modules, `CohnElkies/{Basic, Parameters, LowerBound/PoissonKernel}`, the
  comparator challenge and the single file) import only the Mathlib modules they use, and the 15
  downstream modules that relied on the full import through them import what they use themselves
  (69 imports in 37 modules; project imports unchanged). The project depends on 3135 of the 8530
  Mathlib modules (`CohnElkiesForMathlib` alone on 3049, `Topology/Sequences.lean` on 418).
- **Method.** `lake shake` only handles `module` files, so the imports were computed from what each
  file uses: a scratch linter recorded, while every file was elaborated, the syntax kinds (tactics,
  notation), the constants its identifiers resolve to (`simp` arguments, `rfl`-lemmas) and its
  attributes, and an olean scan listed the constants used by its declarations, separating
  instances. In import order, each module keeps its project imports and gets the Mathlib modules
  it needs that are not already imported through them, without those implied by others.
- **Instance-search artifacts dropped.** Instance search over all of Mathlib had taken odd paths:
  `NormedCommRing ℂ` through `CommCStarAlgebra`, flatness/torsion-freeness through étale and
  totally split algebras (`Trigonometric.lean`, `PhragmenLindelof.lean`), `IsOrderedRing ℝ`
  through `StarOrderedRing`, `IsDomain` through simple rings, `SupSet`/`OrderBot` through
  `CompletePartialOrder`, regularity axioms through completely regular spaces. Modules used only
  through such instances were not imported, and instance search then finds the usual instances.
  Instances that are the only source of a structure were kept: the Fourier transform on Schwartz
  maps (`SchwartzSpace.Fourier`, which fixes the meaning of `𝓕 f` in `FullAdmissible`), the order
  and topology of `ℕ∞` (and `Topology.Order.T5` for `T3Space ℕ∞` in `InfiniteSum/ENat.lean`), the
  separability of `Lp` (`EigenfunctionConcentration.lean`).
- **Each import is necessary**: every added import was checked by compiling its file without it
  (all 69 fail). This also removed lemmas that `simp`/`fun_prop` had merely picked up
  (`Real.ringHom_apply`, `Complex.ofReal_arctan`, `Measurable.abs`), and
  `Mathlib.Order.Interval.Basic`, which only matched the namespace of `open scoped Interval`.
  `UpperBound/Envelope.lean` no longer opens the unused scope `FourierTransform` (it would have
  needed `Analysis.Fourier.Notation` just for the namespace).
- **Comparator.** `ComparatorChallenges/CohnElkies.lean` and `CohnElkies/Basic.lean` import the
  same two modules (`Analysis.Distribution.SchwartzSpace.Fourier`,
  `Analysis.SpecialFunctions.Log.Base`), so the definitions block elaborates identically; all 81
  constants of the challenge coincide with the solution's, and a local run of
  `lake exe comparator` (without `landrun` and nanoda) accepts the solution.
- **Single file.** `scripts/assemble_single_file.py` now gives `SpherePackingRefactored.lean` the
  union of the modules' Mathlib imports, without those implied by others (32 imports; the import
  graph is read from the sources in `.lake/packages`).

## 11. Names in the report's notation (2026-10-13)

Owner's rule: the names of `CohnElkiesForMathlib` (meant for Mathlib) are unchanged; a
project-specific definition with a symbol in the report is named after that symbol, unless its
name is already self-explanatory (`radialProfile`, `sphereArea`, `rotationalAverage`,
`tailIntegral`, ...); the comparator block of `CohnElkies/Basic.lean` and the five comparator
theorems are untouched. Lean spelling as in §1.2 (`ℓ` for `λ`, `Plus`/`Minus`/`Zero` for `₊`/`₋`/`₀`,
an `ε` suffix for the parameters of (34), `star` for `∗`).

**Definitions (30).**

| Report | Old name | New name |
|---|---|---|
| X_{f_j}(t) = E_λ(t) P_j(t/λ) (38), any polynomial factor P | `spectrum` | `X_P` |
| Mellin transform M_{f_j}(z) of f_j (38) | `mellinData` | `M_P` |
| f_j(r) (38) | `mellinProfile` | `f_P` |
| x ↦ f_j(\|x\|) | `mellinProfileFun` | `f_PFun` |
| f_j ∈ 𝒮(ℝ^d) (Lemma 4.3) | `mellinProfileSchwartz` | `f_PSchwartz` |
| f₊, f₋, f₀ ∈ 𝒮(ℝ^d) | `plusSaddleSchwartz`, `minusSaddleSchwartz`, `zeroSaddleSchwartz` | `fPlusSchwartz`, `fMinusSchwartz`, `fZeroSchwartz` |
| g_{ε,d,+} = f₀, g_{ε,d,−} = f₊ − f₋ (proof of Theorem 1.2) | `zeroSaddleEigenfunction`, `minusSaddleEigenfunction` | `gPlus`, `gMinus` |
| the f₊ instances of the generic pole factor, residues (41) and remainder (78) | `plusSaddleRegularMellinFactor`, `plusSaddlePoleResidue`, `plusSaddleTaylorRemainder` | `regularMellinFactorPlus`, `poleResiduePlus`, `taylorRemainderPlus` |
| h_ε on the real axis | `realOscillatoryShellPhase` | `h_εℝ` (cf. `h_εI`) |
| H(u) = ∫ w(a) a sinh(ua) da (proof of Lemma 4.10) | `saddleSourceShellDerivative` | `H_ε` |
| C₀ = A + a₀⁻¹ (§4.2) | `upperShellShortCoefficient` | `C₀ε` |
| T₀ = (2(B + 1))⁻¹ (§4.3) | `secondBranchFreq` | `T₀ε` |
| κ = 1 + 2p/λ, p = N + 1/2 (proof of Lemma 4.10) | `saddleNegativeContourOrdinate` | `κ_ℓ` |
| D_u(T) (47), as a function of u | `saddleSourceContourDamping` | `D_u` |
| D_u(T) at u = 1 + δ, as a function of δ | `D_u` | `D_uδ` |
| V(u) (44) at u = 1 + δ, as a function of δ | `upperSaddleVariance` | `V_uδ` (`V_u` is the function of u) |
| v(u) (44) for real λ | `vℓ` | `v_ℓ` (as `m_ℓ`, `h_ℓ`, `μ_ℓ`, `N_ℓ`) |
| T_* = K/√(λV(u)) (proof of Lemma 4.8), K = (λ(1+u))^{1/12} resp. λ^{1/12} | `saddleSourceFirstBranchCentralRadius`, `saddleSourceSecondBranchCentralRadius` | `T_star₁`, `T_star₂` |
| κ_n, η_n (§2.1) | `gaussianKernel`, `gaussianCutoff` | `κ_n`, `η_n` |
| q_n, p_n (§2.1) | `approximant`, `projected` | `q_n`, `p_n` |
| (none) the conformal map z ↦ exp(π(z − y + iλ)/(2λ)) (proof of Lemma 3.2) | `E_ℓ` | `stripConformalMap` |
| (none) its derivative kernel | `stripRegularizedHolomorphicPoissonKernelDeriv` | `K'_ℓDeriv` |

`E_ℓ` was renamed because it read as the report's envelope `E_λ` (which is `E`); the report does
not name the conformal map. The damping `D_u` and the variance are now named as in the report in
the variable `u` (`D_u`, `V_u`), and their versions in `δ = u − 1` — the variable of the shell
quantities `D_s`, `D_B`, `V_s`, `V_B`, `M₃` on the second branch — carry a `δ` (`D_uδ`, `V_uδ`).

**Theorems (351).** Theorem names still contained the pre-refactoring names of definitions renamed
in §1.2 (e.g. `normalizedRadialMellinStrip_diffContOnCl`, `lowerGammaBoundaryLog_continuousOn`,
`saddleSourceRadius_pos`, `plusPolynomial_imaginary`) or the old names of the 30 definitions above;
each such component was replaced by the current definition name (`Z_g_diffContOnCl`,
`h_ℓ_continuousOn`, `R_ε_pos`, `PPlus_imaginary`, `M_P_eq`, `f_P_zero`, `κ_n_nonneg`, ...).
A few names that referred to removed definitions or to compound old names were chosen by hand
(`integrable_K'_ℓ_mul_h_ℓ`, `integrable_K'_ℓ_mul_h_ℓD`, `V_B_nonneg`, `D_B_local_variance_lower`,
`upperFirstBranch_D_u_lower_bound`, `logRadius_eq_digamma_add_H_ε`, `eventually_T_star₁_lt`,
`normalizedCost_ge_of_no_antiSelfFourierWitness`); `radialL1Mass_pos` became
`L1norm_pos_of_ne_zero` (`RadialEigenfunction.L1norm_pos` exists). `gaussianKernel_normalized_tail_le`
keeps its name: its Gaussian is the one of (71), not `κ_n`. No deprecated aliases were added (the
project has no downstream users). Statements are unchanged.

**Method.** The renaming was mechanical: identifier components were replaced in Lean code, in
`(lean := "...")` links and in backtick code spans of comments, docstrings and the blueprint, but
not in prose or in mathematics (the blueprint's `$`-math), where e.g. `D_u` and "spectrum" keep
their meaning.
Lines pushed over 100 characters were rewrapped.

**Docstrings corrected on the way.** `lowerPoissonEndpointExpectation` is `J_σ − 1`, not `J_σ`
(the endpoint phase is `−1 − ∫₀¹ f_T`), whence the limit `log(π/2) − 1`; `logRadius` is `v(u)` of
(44), not of (83); `upperShellMarginRatio` is `5000 ρ_ε`; `radialCriticalLogProfile` is the
reflection `u ↦ Φ_g(−u)` of the report's `Φ_g`, and the Gaussian pairing `Φ_f` of
`MellinFourier.lean` is not the report's `Φ_g`.

## 12. Toolchain update to Lean/Mathlib `v4.35.0` (2026-10-17)

At the owner's request the project moved from Lean/Mathlib `v4.34.0` to `v4.35.0`
(`lean-toolchain`; `lakefile.toml`: `mathlib` and `Comparator` at their `v4.35.0` tags,
`VersoBlueprint` at its `v4.35.0` branch, the release line started on `v4.35.0-rc4`, which pins
Verso at `v4.35.0-rc4`; `lake update`, which now fetches the Mathlib cache itself). The changes
needed:

- `CohnElkiesForMathlib`: Mathlib's indicator lemmas (`eLpNorm_indicator_eq_eLpNorm_restrict`,
  `memLp_indicator_const`, …) now take a `NullMeasurableSet` (pass `hs.nullMeasurableSet`);
  `Real.norm_fourier_le_integral_norm` is now in Mathlib (`Analysis/Fourier/FourierTransform.lean`)
  with the same statement, so the local copy in `EigenfunctionConcentration.lean` was removed (its
  call sites are unchanged).
- `CohnElkies`: `memLp_indicator_const` as above (`SignUncertainty/AppendixA.lean`); the
  unused-tactic linter now flags `<;>` (Mathlib #44387), so the trailing `<;> ring` of the three
  `*_imaginary` lemmas of `Parameters.lean`, which only ever saw one goal, became a plain `ring`.
  No deprecation warnings.
- New in this toolchain: Lake warns at each import of a Mathlib module that has moved to the
  module system ("consider adding `module` to the start of this file"). These warnings are
  cosmetic and were left alone.
- Blueprint and comparator: unchanged sources.

Full gate (`LEAN_NUM_THREADS=3 lake build`, 3542 jobs), blueprint library and site
(`scripts/ci-pages.sh`) pass; the comparator (run on macOS with Comparator's development
`fake-landrun.sh` in place of `landrun`, and `lean4export` rebuilt with the new toolchain)
accepts the five challenge statements with both the nanoda and the Lean kernel.

## 13. Toolchain update to Lean/Mathlib `v4.36.0`; the project becomes a set of modules (2026-12-03)

At the owner's request the project moved from Lean/Mathlib `v4.35.0` to `v4.36.0`
(`lean-toolchain`; `lakefile.toml`: `mathlib` at its `v4.36.0` tag, `VersoBlueprint` at its
`v4.36.0` branch, which now pins Verso at the final `v4.36.0`; `lake update`). `Comparator` stays
at `v4.35.0`: it has no `v4.36.0` tag yet (its `master` is still on `v4.35.0`), and it builds with
the new toolchain together with its `lean4export` pin.

- **Why the module system.** Mathlib `v4.36.0` moved `ℝ` into the module system
  (`Mathlib/Basic/Real/Basic.lean`; `Mathlib/Data/Real/Basic.lean` is now a deprecated stub). The
  operations of `ℝ` (`0`, `1`, `+`, `-`, `*`, `⁻¹`, `<`, `≤`, `max`, `min`) are no longer
  irreducible definitions but `@[no_expose] private def`s, whose bodies modules do not see but
  non-module files do. In the project, then made of non-module files, unification unfolded real
  arithmetic down to Cauchy sequences: most of the 22 errors in 8 modules (`whnf`/`isDefEq`
  heartbeat timeouts in `LowerBound/PoissonKernel.lean` and `UpperBound/Envelope.lean`, `fun_prop`
  and `positivity` failing on goals `{ cauchy := … }`; the others are the API changes below), and
  the same in the single file. Every Lean file of `CohnElkiesForMathlib/` and `CohnElkies/` (and
  the two root files) is therefore a module now: `module`, `public import`, and
  `@[expose] public section` after the module docstring, so that all declarations are public and
  all definition bodies exposed, as before.
- **Imports.** A module sees only what its imports re-export (`public import`), not what Mathlib
  modules import privately. 22 Mathlib imports were added to 16 modules, each for a lemma no
  longer reachable (e.g. `Calculus.ParametricIntegral` for
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `Complex.CauchyIntegral` for
  `DifferentiableOn.analyticAt`, `Analysis.Convolution` for the `Convolution` scope,
  `SpecialFunctions.SmoothTransition` for `expNegInvGlue`); no import was removed.
- **Mathlib and Lean changes.** `AnalyticOnNhd.circleAverage_log_norm` no longer takes `R ≠ 0`
  (`Subharmonic/Basic.lean`); `exists_taylor_mean_remainder_bound` no longer takes `a ≤ b`
  (`Radial.lean`, `UpperBound/SmallRadius.lean`, and `UpperBound/ShellEstimates.lean`, which now
  names `a`, `b`); deprecated names replaced: `integral_pos_of_integrable_nonneg_nonzero` →
  `…_ne_zero` (5 modules), the `enorm` lemmas → `eNorm` (`continuous_eNorm`, `eNorm_ne_top`,
  `Measurable.eNorm`, `Filter.Tendsto.eNorm`, `ofReal_integral_norm_eq_lintegral_eNorm`),
  `Measure.smul_apply` → `smul_apply`. The unused-tactic linter now flags `all_goals` in front of
  a single goal (after `convert! … using 1` or `field_simp`): 11 occurrences in 6 modules became
  the bare tactic. `boundaryShell` (`SpherePacking/PeriodicApproximation.lean`) is marked
  `noncomputable` (it depends on `Real.instDivInvMonoid`).
- **Proofs that relied on unfolding.** `norm_le_norm_add_two_mul_I`
  (`Subharmonic/HalfPlane.lean`) applied `Real.sqrt_le_sqrt` to `‖w‖ ≤ ‖w + 2i‖` by unfolding the
  norm through the now hidden `≤` of `ℝ`; it rewrites with `Complex.norm_def` first. Two terms
  whose set was fixed only late by unification state it (`MonotoneOn.mono` in
  `LowerBound/GammaBoundary.lean`, `measure_mono` in `SignUncertainty/AppendixA.lean`), and
  `SignUncertainty/MellinCancellation.lean` opens the scope `Pointwise` of the inversion `s⁻¹` of
  sets it uses.
- **Single file.** `scripts/assemble_single_file.py` makes `SpherePackingRefactored.lean` a module
  as well (the modules' headers are dropped, the whole file is one `@[expose] public section`) and
  prunes its imports along re-exports only (`public import`s of modules, all imports of non-module
  files): 38 imports (was 32).
- **Comparator.** The definitions block of `CohnElkies/Basic.lean` must elaborate exactly as in
  the challenge; elaborated in a module it no longer did (`Const does not match between challenge
  and target 'CohnElkies.SignEigenfunction.mk'`). The challenge
  `ComparatorChallenges/CohnElkies.lean` therefore has the same header (`module`, `public import`
  of the same two Mathlib modules, `@[expose] public section`); its definitions and statements are
  unchanged.
- **Unchanged.** The blueprint (Verso documents, not modules) and Comparator. VersoBlueprint
  `v4.36.0` warns in each chapter that the option `verso.blueprint.project` is not set, which
  becomes an error in `v4.37`; this was left for that update. The name
  `AnalyticOnNhd.subharmonicOn_log_enorm` was kept, although Mathlib now spells `eNorm` in names.

Full gate (`LEAN_NUM_THREADS=3 lake build`, 7113 jobs; no warnings besides the challenge's
`sorry`s), blueprint library and site (`scripts/ci-pages.sh`) pass; the comparator (run on macOS
with Comparator's development `fake-landrun.sh` in place of `landrun`) accepts the five challenge
statements with both the nanoda and the Lean kernel.

## 14. Toolchain update to Lean/Mathlib `v4.37.0`; duplicates of Mathlib removed (2026-12-16)

At the owner's request the project moved from Lean/Mathlib `v4.36.0` to `v4.37.0`
(`lean-toolchain`; `lakefile.toml`: `mathlib` at its `v4.37.0` tag, `VersoBlueprint` at its
`v4.37.0` branch; `lake update`). On 2026-12-20 it moved on to the patch release `v4.37.1`, which
the `v4.37.0` branch of VersoBlueprint now requires (`lean-toolchain`; `mathlib` at its `v4.37.1`
tag; `lake update mathlib VersoBlueprint`). Lean `v4.37.1` differs from `v4.37.0` only by an
OpenSSL update, and Mathlib's `v4.37.1` only by its `lean-toolchain`.

**Material now taken from Mathlib.** Every theorem of the project whose statement uses only Mathlib
notions (340 of 2094) was tested automatically: can it be closed by a single Mathlib lemma and its
own hypotheses? (One test timed out: `Real.inner_toLp_indicator_fourierChar_toLp`.) The definitions
were compared by hand. Much of what was found, such as the sums and `Function.IsRadial`, was already
in Mathlib `v4.36.0`. Replaced:

- *Hyperbolic cotangent.* Mathlib has `Real.coth` now (Mathlib #43902, #47095), with the name the
  project used, so the local definition had to go: the definition, `coth_eq_cosh_div_sinh`,
  `coth_eq_inv_tanh`, `coth_zero` and `coth_pos` (now `Real.coth_pos_of_pos`) were removed from
  `Analysis/Complex/Trigonometric.lean`, and `log_coth_nonneg` follows from `Real.coth_gt_one`. The
  derivative, the monotonicity and the bounds and integrability of `log ∘ coth` stay. Mathlib
  defines `Real.coth` as the real part of `Complex.coth`, so proofs rewrite with
  `Real.coth_eq_cosh_div_sinh` instead of unfolding.
- *`ℕ∞`-valued sums.* The general lemmas of `Mathlib/Topology/Algebra/InfiniteSum/Order.lean`
  (`CompleteLattice.hasSum`, `CompleteLattice.summable`, `tsum_eq_iSup_sum`,
  `tsum_comp_le_tsum_of_injective`, `tsum_le_tsum_comp_of_surjective`,
  `tsum_comp_eq_tsum_of_bijective`, `tsum_sigma'`, `tsum_iUnion_eq_tsum`) replace eight lemmas of
  `Topology/Algebra/InfiniteSum/ENat.lean`; the sums of constants and
  `Set.encard_disjoint_union_eq_tsum` stay.
- *Radial functions.* `CohnElkies.IsRadial` is Mathlib's `Function.IsRadial`
  (`Analysis/Normed/Group/RadialFunction.lean`), exported under its short name by
  `CohnElkies/Basic.lean`. The points are strict-implicit there: `hf x y hxy` became `hf hxy`. The
  lemmas used with dot notation are in Mathlib's namespace (`Function.IsRadial.fourier`, `.dilate`,
  `.neg_apply`, `.tailIntegral`). The comparator challenge does not mention radiality.
- *Smaller ones.* `orthogonal_isCompact` and the `CompactSpace` instance of `O(d)`
  (`Matrix.isCompact_unitary` and its instance); `translate` of a test function
  (`SchwartzMap.compSubConstCLM`); `integrableOn_exp_neg_mul_Ioi` (`exp_neg_integrableOn_Ioi`);
  `EuclideanSpace.euclidean_ball_volume_positive` (`Metric.measure_ball_pos`).

**Changes needed by the update.**

- `MemLp` is no longer defined by `eLpNorm … < ∞`: `memLp_indicator_of_ae_norm_le` goes through
  `memLp_indicator_iff_restrict`; `SchwartzMap.memLp` takes `p ≠ 0` (`SignUncertainty/AppendixA`).
- `ℝ≥0` is the structure `Nonneg ℝ`, no longer a subtype: `Continuous.nonnegMk` instead of
  `Continuous.subtype_mk` (`LowerBound/Balanced`).
- The weak topologies are characterized by `LinearMap.IsWeak`
  (`InnerProductSpace/WeakSequentialCompactness`).
- `Subharmonic/Basic` imports `IntervalIntegral.Periodic`, which Mathlib now imports privately.
- Deprecated names replaced: `exp_nat_mul` → `exp_natCast_mul`, `continuous_subtype_val` →
  `continuous_subtypeVal`, `Complex.mul_cpow_ofReal_nonneg` → `Complex.ofReal_mul_cpow`,
  `LinearEquiv.coe_coe` → `LinearEquiv.coe_toLinearMap`, `fourier_coe_apply` →
  `AddCircle.fourier_coe_apply`, `ContinuousMap.tsum_apply` → `tsum_apply`. A new style linter
  rejects `.1`/`.2` on subtypes: `.val`/`.property` (`SpherePacking/*`, `SignUncertainty/Basic`).
- The option `verso.blueprint.project`, mandatory since VersoBlueprint `v4.37.0`, is set in
  `lakefile.toml` (`"CohnElkies"`).

**Gates.** The full gate (`LEAN_NUM_THREADS=3 lake build`, 7195 jobs; no warnings besides the
challenge's `sorry`s) passes, on `v4.37.0` and again on `v4.37.1`.

- *Comparator.* The packages `Comparator` and `lean4export` are deprecated: they were merged into
  Lean in `v4.35.0`, and `lean4export` does not compile with `v4.37.0`. Both were removed from
  `lakefile.toml` and `lake-manifest.json`; the check is now `lake comparator --config
  ComparatorChallenges/CohnElkies.json`, with the same challenge, configuration and kernels (Lean
  and nanoda). The exporter and the kernels come with the toolchain, but its `bin` directory must be
  put on `PATH` for `nanoda_bin`. The sandbox is `bubblewrap` instead of `landrun`. The workflow no
  longer builds `landrun`, nanoda and the project beforehand: only Mathlib's cache is fetched, and
  the project is built inside the sandbox. Run on macOS with `--inadvisably-no-sandbox`, it accepts
  the five challenge statements with both kernels.
- *Blueprint.* On 2026-12-16 the `v4.37.0` branch of VersoBlueprint still pinned a revision of
  `lean-vir` whose runtime exists only for Lean `v4.37.0-rc2` (`LEAN_BUILD_MISMATCH`). Since
  2026-12-20 the branch requires Lean `v4.37.1` with the matching `lean-vir` release and the final
  `v4.37.0` releases of `verso`, `subverso` and `verso-slides`; with the toolchain at `v4.37.1` the
  site builds (`scripts/ci-pages.sh`), and `lake exe vbp query diagnostics` reports the 208 nodes
  complete, without failed selections or source diagnostics. `vbp build` no longer overwrites an
  output directory without its `.vbp-generated.json` marker: a site generated by an older
  VersoBlueprint must be moved aside (or `--output` given) before the first local rebuild.
