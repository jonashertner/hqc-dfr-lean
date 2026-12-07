# `hqc-dfr-lean`: Pure-Kernel Lean 4.36.0 Formalization of NIST Round-4 HQC Decryption Failure Rate

Machine-checked Lean 4.36.0 formalization of Decryption Failure Rate (DFR) bounds for all three official NIST Round-4 HQC parameter sets (`HQC-128`, `HQC-192`, and `HQC-256`), built with `warningAsError = true`, zero unfinished proofs, zero custom axioms, zero floating-point arithmetic, and pure-kernel reflection (strictly `{propext, Classical.choice, Quot.sound}`).

## Honest Scope Boundary (Three Explicitly Separated Layers)

This repository separates what is proved **unconditionally on the raw cyclic ring**, what is proved **unconditionally on the exact `S_n`-correlated model**, and the **single explicit hypothesis (`CSR`)** required to bridge them. It makes **no claim** of an unconditional raw-cyclic-ring DFR proof without `CSR`.

### Layer 1: 100% Unconditional Theorems on the Exact Raw Cyclic Ring `F_2[X]/(X^n - 1)`
Every theorem in Layer 1 holds for the exact unmodified NIST Round-4 HQC error distribution `e' = x * r_2 + y * r_1 + e` in `F_2[X]/(X^n - 1)` with zero model simplifications:
- **Parameter & Primality Validity (`HqcDfr/Params.lean`):** `hqc128_valid`, `hqc192_valid`, `hqc256_valid` (including Lucas primality certificates for `n in {17669, 35851, 57637}`, primitive root `2`, `delta = (n_1 - k)/2`, `delta + 1 <= k`, and odd `m in {3, 5}`).
- **Theorem 3.1 (`HqcDfr/CodeGeometry.lean`, `all_ones_elim_odd_m`):** Odd-`m` Parseval all-ones codeword elimination: for `RM(1, 7)^m` with odd `m`, `wt(z) >= 64 m` implies strictly `wt(z|_c) > 32 m` for some weight-`64 m` codeword `c`.
- **Theorem 3.2 (`HqcDfr/CodeGeometry.lean`, `dfr_le_worst_case`, `dfr_le_mds_unif_tie`):** Unconditional worst-case and MDS uniform-message tie-breaking reduction for arbitrarily correlated errors and any deterministic ML tie-breaker whenever `delta + 1 <= k`, yielding an exact factor of `1/2` per tied block across every `(delta + 1)`-subset.
- **Theorem 3.3 (`HqcDfr/RingBasic.lean`, `HqcDfr/RingMoments.lean`):** Exact rational marginal `Pr[e'_i = 1]` (`exact_marginal_hqc`), `AGL(1, F_n)` 2-transitivity (`agl_overlap_invariance`), exact cycle-run counting bijection (`cycle_run_card`), exact rational pairwise covariance (`exact_pairwise_cov`), and strict negative pairwise covariance `Cov(e'_i, e'_j) < 0` for all `i != j` on all three NIST parameter sets (`cov_neg_hqc128`, `cov_neg_hqc192`, `cov_neg_hqc256`).
- **Theorem 3.4 (`HqcDfr/RingBasic.lean`, `rn_without_to_iid`):** Exact Radon-Nikodym comparison from without-replacement `(r_1, r_2)` to i.i.d. uniform cyclic shifts, with certified overhead bounds `rn_hqc128_lt` (`< 137/100`, `+0.454` bits), `rn_hqc192_lt` (`< 144/100`, `+0.519` bits), and `rn_hqc256_lt` (`< 147/100`, `+0.552` bits).

### Layer 2: 100% Unconditional Pure-Kernel Certified Bounds on the Exact `S_n`-Correlated Model
Every theorem in Layer 2 holds unconditionally for the exact `S_n`-symmetric correlated-weight walk `Z_{S_n} = U_1 xor ... xor U_{2 omega_r} xor E` (`U_i ~ Unif(S_w)`, `E ~ Unif(S_{omega_e})` independent) with **zero coordinate-independence heuristic, zero Gaussian approximation, and zero floating point**:
- **Theorems 4.2 & 4.3 (`HqcDfr/HoeffdingEhrenfest.lean`):** Finite-Jensen without-replacement domination (`hypExp_convex_le_binomExp`) and the Hoeffding-Ehrenfest supermartingale step bound (`he_step_mgf_le`, `certifyHeTail_sound`) certified via outward-rounded dyadic interval arithmetic (`HqcDfr/Interval.lean`, `HqcDfr/DyadLog.lean`).
- **Theorems 4.4 & 4.5 (`HqcDfr/RobbinsTilt.lean`, `HqcDfr/BucketCert.lean`):** Saddlepoint-tilted `p_max` factorization (`psiBlockExp_le_saddlepoint_pmax`), Robbins' Stirling ratio bound (`robbins_binom_ratio_le`), exact weighted-Horner block polynomial evaluation, and dyadic Abel summation (`abelEvalDyad_sound`).

| Parameter Set | `S_n` Worst-Case Tie | `S_n` MDS Uniform-Msg | `+RN` Worst-Case Tie | `+RN` MDS Uniform-Msg | Target |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **HQC-128** (`n = 17669`) | `< 2^(-134)` (`hqc128_dfr_worst_lt_tight`) | `< 2^(-140)` (`hqc128_dfr_mds_lt_tight`) | `< 2^(-133)` (`hqc128_sn_dfr_worst_rn_lt_tight`) | `< 2^(-140)` (`hqc128_sn_dfr_mds_rn_lt_tight`) | `< 2^(-128)` |
| **HQC-192** (`n = 35851`) | `< 2^(-194)` (`hqc192_dfr_worst_lt_tight`) | `< 2^(-200)` (`hqc192_dfr_mds_lt_tight`) | `< 2^(-193)` (`hqc192_sn_dfr_worst_rn_lt_tight`) | `< 2^(-199)` (`hqc192_sn_dfr_mds_rn_lt_tight`) | `< 2^(-192)` |
| **HQC-256** (`n = 57637`) | `< 2^(-261)` (`hqc256_dfr_worst_lt_tight`) | `< 2^(-271)` (`hqc256_dfr_mds_lt_tight`) | `< 2^(-260)` (`hqc256_sn_dfr_worst_rn_lt_tight`) | `< 2^(-270)` (`hqc256_sn_dfr_mds_rn_lt_tight`) | `< 2^(-256)` |

### Layer 3: Isolated `CSR` Bridge & Machine-Checked Adversarial Counterexamples
In `HqcDfr/AdversarialAndBridge.lean`, the single remaining mathematical assumption separating Layer 2 from an unconditional raw-cyclic-ring DFR theorem is isolated explicitly as `SatisfiesCSR` (Cyclic-to-Symmetric Replacement: passing from i.i.d. uniform cyclic shifts of secret keys `(x, y)` to independent `S_n`-uniform weight-`w` vectors changes the failure expectation by at most a factor `C_CSR`).

- **Conditional Raw-Cyclic-Ring Bridge Theorems** (bound to NIST Round-4 HQC's explicit computable stride-128 block layout `rmBlockEquiv` / `hqcBlkCoord_stride128`):
  * **HQC-128:** `hqc128_cyclic_dfr_worst_of_csr` (`C_CSR <= 48`), `hqc128_cyclic_dfr_mds_of_csr` (`C_CSR <= 4300 > 2^12`) -> exact raw cyclic ring DFR `< 2^(-128)`.
  * **HQC-192:** `hqc192_cyclic_dfr_worst_of_csr` (`C_CSR <= 3`), `hqc192_cyclic_dfr_mds_of_csr` (`C_CSR <= 220 > 2^7.7`) -> exact raw cyclic ring DFR `< 2^(-192)`.
  * **HQC-256:** `hqc256_cyclic_dfr_worst_of_csr` (`C_CSR <= 26`), `hqc256_cyclic_dfr_mds_of_csr` (`C_CSR <= 25000 > 2^14.6`) -> exact raw cyclic ring DFR `< 2^(-256)`.
- **Machine-Checked Obstruction Counterexamples:**
  * `counterexample_c3_strong_rayleigh_n2`: At `n = 2`, `Cov((U + E)_0, (U + E)_1) = +1/4 > 0`, refuting universal Strong Rayleigh / Negative Association under mod-2 XOR.
  * `counterexample_c2_pos_cov_n11_eq` & `counterexample_c2_pos_cov_n11`: At `n = 11, w = 2, wr = 3, we = 2`, exact raw cyclic ring `Cov(e'_i, e'_j) = 2020919 / 49825153125 > 0` for all `i != j`, refuting universal negative pairwise correlation.
  * `counterexample_c4_global_good_key_hqc128_tight` & `counterexample_c4_global_good_key_hqc128`: At HQC-128 (`n = 17669, w = 66`), `Pr[lambda_128(x) >= 20] > 2^(-112) > 2^(-128)`, refuting global good-key conditioning exclusions of high-overlap keys below `2^(-128)`.

## Module Architecture

| Module | Role |
| :--- | :--- |
| `HqcDfr/Interval.lean` | Outward-rounded dyadic interval arithmetic (`DInt`) |
| `HqcDfr/DyadLog.lean` | Pure-kernel dyadic `exp` and `log` with cached `ln 2` |
| `HqcDfr/Params.lean` | NIST Round-4 parameters, Lucas primality, fast binomials |
| `HqcDfr/CodeGeometry.lean` | Layer 1 Theorems 3.1 & 3.2 (RM/RS geometry & MDS tie-breaking) |
| `HqcDfr/HoeffdingEhrenfest.lean` | Layer 2 Theorems 4.2 & 4.3 (`S_n`-walk & HE supermartingale) |
| `HqcDfr/RobbinsTilt.lean` | Layer 2 Theorems 4.4 & 4.5 (saddlepoint `p_max` & Robbins ratio) |
| `HqcDfr/BucketCert.lean` | Exact dyadic `DyadQ` arithmetic, weighted Horner, Abel summation |
| `HqcDfr/CertData128.lean` | Pure-kernel 23-bucket certificate for HQC-128 |
| `HqcDfr/CertData192.lean` | Pure-kernel 25-bucket certificate for HQC-192 |
| `HqcDfr/CertData256.lean` | Pure-kernel 26-bucket certificate for HQC-256 |
| `HqcDfr/RingBasic.lean` | Layer 1 exact cyclic ring, Krawtchouk parity, exact `p*`, Theorem 3.4 |
| `HqcDfr/RingMoments.lean` | Layer 1 Theorem 3.3 (`AGL(1, F_n)`, cycle-run bijection, `Cov < 0`) |
| `HqcDfr/AdversarialAndBridge.lean` | Layer 3 `+RN` bounds, `CSR` bridge theorems, counterexamples C2/C3/C4 |
| `HqcDfr/Main.lean` & `HqcDfr.lean` | Clean top-level exports for all headline theorems |

## Building & Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

Verify axioms of every headline theorem:

```bash
lake env lean --stdin <<'EOF'
module
public import HqcDfr
#print axioms HqcDfr.hqc128_dfr_lt_two_pow_neg128
#print axioms HqcDfr.hqc192_dfr_lt_two_pow_neg192
#print axioms HqcDfr.hqc256_dfr_lt_two_pow_neg256
#print axioms HqcDfr.cov_neg_hqc128
#print axioms HqcDfr.cov_neg_hqc192
#print axioms HqcDfr.cov_neg_hqc256
#print axioms HqcDfr.hqc128_cyclic_dfr_mds_of_csr
#print axioms HqcDfr.hqc192_cyclic_dfr_mds_of_csr
#print axioms HqcDfr.hqc256_cyclic_dfr_mds_of_csr
EOF
```

All headline theorems depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

## Companion Python Verifiers, Preprint & License

- **Independent Exact Python Verifiers (`scripts/`):**
  * `scripts/verify_params_and_exact_moments.py`: Exact rational check of NIST Round-4 HQC parameters, `Pr[e'_i = 1]`, and pairwise covariance `Cov(e'_i, e'_j) < 0`.
  * `scripts/verify_small_n_adversarial.py`: Exact small-`n` enumerations reproducing counterexamples C2 and C3.
  * `scripts/verify_dyadcert_hqc_dfr.py`: Independent exact-rational verifier of the Hoeffding-Ehrenfest, saddlepoint `p_max`, Robbins, and Abel-summation bucket certificates.
- **Preprint:** `paper/2026-12-07_paperF_hqc_dfr_lean.pdf` (LaTeX source: `paper/2026-12-07_paperF_hqc_dfr_lean.tex`).
- **License:** Released under the Apache 2.0 license (`LICENSE`).
