module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import HqcDfr.Interval
public import HqcDfr.DyadLog
public import HqcDfr.Params
public import HqcDfr.CodeGeometry
public import HqcDfr.HoeffdingEhrenfest
public import HqcDfr.RobbinsTilt
public import HqcDfr.BucketCert
public import HqcDfr.CertData128
public import HqcDfr.CertData192
public import HqcDfr.CertData256
public import HqcDfr.RingBasic
public import HqcDfr.RingMoments
public import HqcDfr.AdversarialAndBridge

/-!
# HqcDfr.Main: Top-Level Headline Theorems for NIST Round-4 HQC-128, HQC-192, and HQC-256

This module provides a single clean entry point exposing all machine-checked results across
the three explicitly separated layers of the formalization:

- **Layer 1 (100% Unconditional on the Exact Raw Cyclic Ring `F_2[X]/(X^n - 1)`):**
  * Official NIST Round-4 parameter validity & primality (`hqc128_valid`, `hqc192_valid`,
    `hqc256_valid`).
  * Theorem 3.1 (`all_ones_elim_odd_m`): Odd-`m` Parseval all-ones codeword elimination.
  * Theorem 3.2 (`dfr_le_worst_case`, `dfr_le_mds_unif_tie`): Unconditional worst-case and
    MDS uniform-message tie-breaking reduction for arbitrarily correlated errors.
  * Theorem 3.3 (`exact_marginal_hqc`, `agl_overlap_invariance`, `cycle_run_card`,
    `exact_pairwise_cov`, `cov_neg_hqc128`, `cov_neg_hqc192`, `cov_neg_hqc256`): Exact marginal
    and strict negative pairwise covariance on all three NIST Round-4 parameter sets.
  * Theorem 3.4 (`rn_without_to_iid`, `rn_hqc128_lt`, `rn_hqc192_lt`, `rn_hqc256_lt`): Exact
    Radon-Nikodym comparison from without-replacement `(r1, r2)` to i.i.d. uniform shifts.

- **Layer 2 (100% Unconditional Pure-Kernel Bounds on the Exact `S_n`-Correlated Model):**
  Zero coordinate-independence heuristic, zero Gaussian approximation, zero floating point,
  pure-kernel reflection only, strictly `{propext, Classical.choice, Quot.sound}`.
  * `hqc128_dfr_lt_two_pow_neg128` (`< 2^-134` worst-case, `< 2^-140` MDS uniform-message;
    with `+RN`: `< 2^-133` worst-case, `< 2^-140` MDS).
  * `hqc192_dfr_lt_two_pow_neg192` (`< 2^-194` worst-case, `< 2^-200` MDS uniform-message;
    with `+RN`: `< 2^-193` worst-case, `< 2^-199` MDS).
  * `hqc256_dfr_lt_two_pow_neg256` (`< 2^-261` worst-case, `< 2^-271` MDS uniform-message;
    with `+RN`: `< 2^-260` worst-case, `< 2^-270` MDS).

- **Layer 3 (Honest Scope Boundary: Conditional `CSR` Bridge & Adversarial Counterexamples):**
  * Conditional raw cyclic-ring DFR theorems (`hqc128_cyclic_dfr_*_of_csr`,
    `hqc192_cyclic_dfr_*_of_csr`, `hqc256_cyclic_dfr_*_of_csr`) under explicit `SatisfiesCSR`
    margins (`C_CSR <= 4300` for HQC-128, `<= 220` for HQC-192, `<= 25000` for HQC-256).
  * Machine-checked counterexamples `counterexample_c3_strong_rayleigh_n2`,
    `counterexample_c2_pos_cov_n11`, and `counterexample_c4_global_good_key_hqc128`.
-/

@[expose] public section

namespace HqcDfr

open scoped BigOperators

/-! ### Layer 2 Headline Certified Theorems (HQC-128, HQC-192, HQC-256) -/

/-- **Headline Pure-Kernel Theorem (HQC-128, Worst-Case Tie-Breaking, `< 2^-128`):**
For any deterministic tie-breaker `tieRank` and any fixed outer codeword `cw`, the exact
`S_n`-correlated HQC-128 decryption failure probability is strictly below `2^(-128)`. -/
theorem hqc128_dfr_lt_two_pow_neg128
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 46 → RMBlockMsg) :
    snWalkExp 17669 66 75 150
      (fun e => if outerDecodeFail (hqcBlkSlice (m := 3) (by decide)) 15 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-128 : ℤ) :=
  Cert128.hqc128_dfr_lt_two_pow_neg128 (by decide) tieRank cw

/-- **Tight Pure-Kernel Theorem (HQC-128, Worst-Case Tie-Breaking, `< 2^-134`):** -/
theorem hqc128_dfr_worst_lt_tight
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 46 → RMBlockMsg) :
    snWalkExp 17669 66 75 150
      (fun e => if outerDecodeFail (hqcBlkSlice (m := 3) (by decide)) 15 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-134 : ℤ) :=
  Cert128.hqc128_dfr_worst_lt_tight (by decide) tieRank cw

/-- **Tight Pure-Kernel Theorem (HQC-128, MDS Uniform-Message, `< 2^-140`):** -/
theorem hqc128_dfr_mds_lt_tight
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 16 → RMBlockMsg) → (Fin 46 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 16 → RMBlockMsg,
      snWalkExp 17669 66 75 150
        (fun e => if outerDecodeFail (hqcBlkSlice (m := 3) (by decide)) 15 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 16 < (2 : ℝ) ^ (-140 : ℤ) :=
  Cert128.hqc128_dfr_mds_lt_tight (by decide) hinj hmds

/-- **Headline Pure-Kernel Theorem (HQC-192, Worst-Case Tie-Breaking, `< 2^-192`):**
For any deterministic tie-breaker `tieRank` and any fixed outer codeword `cw`, the exact
`S_n`-correlated HQC-192 decryption failure probability is strictly below `2^(-192)`. -/
theorem hqc192_dfr_lt_two_pow_neg192
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 56 → RMBlockMsg) :
    snWalkExp 35851 100 114 228
      (fun e => if outerDecodeFail (hqcBlkSlice (m := 5) (by decide)) 16 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-192 : ℤ) :=
  Cert192.hqc192_dfr_lt_two_pow_neg192 (by decide) tieRank cw

/-- **Tight Pure-Kernel Theorem (HQC-192, Worst-Case Tie-Breaking, `< 2^-194`):** -/
theorem hqc192_dfr_worst_lt_tight
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 56 → RMBlockMsg) :
    snWalkExp 35851 100 114 228
      (fun e => if outerDecodeFail (hqcBlkSlice (m := 5) (by decide)) 16 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-194 : ℤ) :=
  Cert192.hqc192_dfr_worst_lt_tight (by decide) tieRank cw

/-- **Tight Pure-Kernel Theorem (HQC-192, MDS Uniform-Message, `< 2^-200`):** -/
theorem hqc192_dfr_mds_lt_tight
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 24 → RMBlockMsg) → (Fin 56 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 24 → RMBlockMsg,
      snWalkExp 35851 100 114 228
        (fun e => if outerDecodeFail (hqcBlkSlice (m := 5) (by decide)) 16 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 24 < (2 : ℝ) ^ (-200 : ℤ) :=
  Cert192.hqc192_dfr_mds_lt_tight (by decide) hinj hmds

/-- **Headline Pure-Kernel Theorem (HQC-256, Worst-Case Tie-Breaking, `< 2^-256`):**
For any deterministic tie-breaker `tieRank` and any fixed outer codeword `cw`, the exact
`S_n`-correlated HQC-256 decryption failure probability is strictly below `2^(-256)`. -/
theorem hqc256_dfr_lt_two_pow_neg256
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 90 → RMBlockMsg) :
    snWalkExp 57637 131 149 298
      (fun e => if outerDecodeFail (hqcBlkSlice (m := 5) (by decide)) 29 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-256 : ℤ) :=
  Cert256.hqc256_dfr_lt_two_pow_neg256 (by decide) tieRank cw

/-- **Tight Pure-Kernel Theorem (HQC-256, Worst-Case Tie-Breaking, `< 2^-261`):** -/
theorem hqc256_dfr_worst_lt_tight
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 90 → RMBlockMsg) :
    snWalkExp 57637 131 149 298
      (fun e => if outerDecodeFail (hqcBlkSlice (m := 5) (by decide)) 29 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-261 : ℤ) :=
  Cert256.hqc256_dfr_worst_lt_tight (by decide) tieRank cw

/-- **Tight Pure-Kernel Theorem (HQC-256, MDS Uniform-Message, `< 2^-271`):** -/
theorem hqc256_dfr_mds_lt_tight
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 32 → RMBlockMsg) → (Fin 90 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin 32 → RMBlockMsg,
      snWalkExp 57637 131 149 298
        (fun e => if outerDecodeFail (hqcBlkSlice (m := 5) (by decide)) 29 tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ 32 < (2 : ℝ) ^ (-271 : ℤ) :=
  Cert256.hqc256_dfr_mds_lt_tight (by decide) hinj hmds

end HqcDfr
