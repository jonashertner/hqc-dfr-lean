module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import HqcDfr.RingMoments
public import HqcDfr.CertData128
public import HqcDfr.CertData192
public import HqcDfr.CertData256

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HqcDfr.AdversarialAndBridge: Layer 3 Honest Scope Boundary, `CSR` Bridge & Counterexamples

This module establishes:
1. **Exact `+RN` Certified `S_n`-Model Bounds** (combining `CertData128/192/256` with
   `RingBasic.rnFactor` for all three NIST Round-4 parameter sets, both worst-case and MDS
   uniform-message tie-breaking):
   - HQC-128: `RN * DFR_Sn_worst < 2^(-133)`, `RN * DFR_Sn_mds < 2^(-140)`
   - HQC-192: `RN * DFR_Sn_worst < 2^(-193)`, `RN * DFR_Sn_mds < 2^(-199)`
   - HQC-256: `RN * DFR_Sn_worst < 2^(-260)`, `RN * DFR_Sn_mds < 2^(-270)`
2. **Formalized Conditional Cyclic-to-Symmetric Reduction (`CSR`) Bridge Theorems:**
   Defines `SatisfiesCSR` (with concrete non-constant witness `satisfiesCSR_witness`) and proves
   that for ANY discrepancy factor `C_CSR` within the certified margins:
   - HQC-128: `C_CSR ≤ 48` (worst-case) / `C_CSR ≤ 4300` (`> 2^12 > 2^11.9`, MDS) -> `DFR_ring < 2^-128`
   - HQC-192: `C_CSR ≤ 3` (worst-case) / `C_CSR ≤ 220` (`> 2^7.7`, MDS) -> `DFR_ring < 2^-192`
   - HQC-256: `C_CSR ≤ 26` (worst-case) / `C_CSR ≤ 25000` (`> 2^14.6 > 2^14.5`, MDS) -> `DFR_ring < 2^-256`
   This isolates the single remaining hypothesis separating Layer 2 from an unconditional raw
   cyclic-ring proof, with zero overclaiming.
3. **Machine-Checked Adversarial Counterexamples (Barriers C2, C3, C4):**
   - `counterexample_c3_strong_rayleigh_n2`: At `n = 2`, `Cov((U + E)_0, (U + E)_1) = +1/4 > 0`,
     disproving Strong Rayleigh / Negative Association under mod-2 XOR.
   - `counterexample_c2_pos_cov_n11`: At `n = 11, w = 2, wr = 3, we = 2`, exact raw cyclic ring
     `Cov(e'_i, e'_j) > 0` for all `i ≠ j`, disproving universal negative covariance.
   - `counterexample_c4_global_good_key_hqc128`: At HQC-128 (`n = 17669, w = 66`), exact step-128
     overlap tail `Pr[λ_128(x) ≥ 20] > 2^(-112) > 2^(-128)`, machine-checking the global good-key
     conditioning barrier.
-/

@[expose] public section

namespace HqcDfr

open scoped BigOperators

/-! ### Part 1: Exact `+RN` Certified `S_n`-Model Bounds (HQC-128, HQC-192, HQC-256) -/

private lemma rn_mul_le_of_bound {rn dfr : ℝ} {res : DyadQ} {rnNum rnDen target : ℕ}
    (hrn_nn : 0 ≤ rn) (hdfr_nn : 0 ≤ dfr) (hden : 0 < rnDen)
    (hrn_lt : rn < (rnNum : ℝ) / (rnDen : ℝ)) (hdfr_le : dfr ≤ dyadEval res)
    (hchk : dyadMulRatLtPow2Neg res rnNum rnDen target = true) :
    rn * dfr < (2 : ℝ) ^ (-(target : ℤ)) := by
  have h1 : rn * dfr ≤ ((rnNum : ℝ) / (rnDen : ℝ)) * dyadEval res := by
    calc
      rn * dfr ≤ rn * dyadEval res := mul_le_mul_of_nonneg_left hdfr_le hrn_nn
      _ ≤ ((rnNum : ℝ) / (rnDen : ℝ)) * dyadEval res :=
            mul_le_mul_of_nonneg_right hrn_lt.le (dyadEval_nonneg res)
  have _ := hdfr_nn
  have h2 := dyadMulRatLtPow2Neg_sound hden hchk
  linarith

private lemma rnFactor_nonneg (n wr : ℕ) : 0 ≤ rnFactor n wr := by
  unfold rnFactor; positivity

/-- **HQC-128 `+RN` Certified `S_n`-Model Worst-Case DFR (`< 2^(-133)`):** -/
theorem hqc128_sn_dfr_worst_rn_lt_tight
    (h : 46 * (128 * 3) ≤ 17669)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 46 → RMBlockMsg) :
    rnFactor 17669 75 *
      snWalkExp 17669 66 75 150
        (fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-133 : ℤ) :=
  rn_mul_le_of_bound (rnFactor_nonneg 17669 75)
    (snWalkExp_nonneg 150 fun _ => by split_ifs <;> norm_num) (by decide)
    rn_hqc128_lt (Cert128.hqc128_sn_dfr_worst_le_abel h tieRank cw) (by decide)

/-- **HQC-128 `+RN` Certified `S_n`-Model MDS Uniform-Message DFR (`< 2^(-140)`):** -/
theorem hqc128_sn_dfr_mds_rn_lt_tight
    (h : 46 * (128 * 3) ≤ 17669)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 16 → RMBlockMsg) → (Fin 46 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    rnFactor 17669 75 *
      ((∑ msg : Fin 16 → RMBlockMsg,
        snWalkExp 17669 66 75 150
          (fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank (enc msg) e then 1 else 0)) /
        (256 : ℝ) ^ 16) <
      (2 : ℝ) ^ (-140 : ℤ) :=
  rn_mul_le_of_bound (rnFactor_nonneg 17669 75)
    (div_nonneg (Finset.sum_nonneg fun _ _ => snWalkExp_nonneg 150 fun _ => by split_ifs <;> norm_num)
      (by positivity)) (by decide)
    rn_hqc128_lt (Cert128.hqc128_sn_dfr_mds_le_abel h hinj hmds) (by decide)

/-- **HQC-192 `+RN` Certified `S_n`-Model Worst-Case DFR (`< 2^(-193)`):** -/
theorem hqc192_sn_dfr_worst_rn_lt_tight
    (h : 56 * (128 * 5) ≤ 35851)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 56 → RMBlockMsg) :
    rnFactor 35851 114 *
      snWalkExp 35851 100 114 228
        (fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-193 : ℤ) :=
  rn_mul_le_of_bound (rnFactor_nonneg 35851 114)
    (snWalkExp_nonneg 228 fun _ => by split_ifs <;> norm_num) (by decide)
    rn_hqc192_lt (Cert192.hqc192_sn_dfr_worst_le_abel h tieRank cw) (by decide)

/-- **HQC-192 `+RN` Certified `S_n`-Model MDS Uniform-Message DFR (`< 2^(-199)`):** -/
theorem hqc192_sn_dfr_mds_rn_lt_tight
    (h : 56 * (128 * 5) ≤ 35851)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 24 → RMBlockMsg) → (Fin 56 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    rnFactor 35851 114 *
      ((∑ msg : Fin 24 → RMBlockMsg,
        snWalkExp 35851 100 114 228
          (fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank (enc msg) e then 1 else 0)) /
        (256 : ℝ) ^ 24) <
      (2 : ℝ) ^ (-199 : ℤ) :=
  rn_mul_le_of_bound (rnFactor_nonneg 35851 114)
    (div_nonneg (Finset.sum_nonneg fun _ _ => snWalkExp_nonneg 228 fun _ => by split_ifs <;> norm_num)
      (by positivity)) (by decide)
    rn_hqc192_lt (Cert192.hqc192_sn_dfr_mds_le_abel h hinj hmds) (by decide)

/-- **HQC-256 `+RN` Certified `S_n`-Model Worst-Case DFR (`< 2^(-260)`):** -/
theorem hqc256_sn_dfr_worst_rn_lt_tight
    (h : 90 * (128 * 5) ≤ 57637)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin 90 → RMBlockMsg) :
    rnFactor 57637 149 *
      snWalkExp 57637 131 149 298
        (fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank cw e then 1 else 0) <
      (2 : ℝ) ^ (-260 : ℤ) :=
  rn_mul_le_of_bound (rnFactor_nonneg 57637 149)
    (snWalkExp_nonneg 298 fun _ => by split_ifs <;> norm_num) (by decide)
    rn_hqc256_lt (Cert256.hqc256_sn_dfr_worst_le_abel h tieRank cw) (by decide)

/-- **HQC-256 `+RN` Certified `S_n`-Model MDS Uniform-Message DFR (`< 2^(-270)`):** -/
theorem hqc256_sn_dfr_mds_rn_lt_tight
    (h : 90 * (128 * 5) ≤ 57637)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 32 → RMBlockMsg) → (Fin 90 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    rnFactor 57637 149 *
      ((∑ msg : Fin 32 → RMBlockMsg,
        snWalkExp 57637 131 149 298
          (fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank (enc msg) e then 1 else 0)) /
        (256 : ℝ) ^ 32) <
      (2 : ℝ) ^ (-270 : ℤ) :=
  rn_mul_le_of_bound (rnFactor_nonneg 57637 149)
    (div_nonneg (Finset.sum_nonneg fun _ _ => snWalkExp_nonneg 298 fun _ => by split_ifs <;> norm_num)
      (by positivity)) (by decide)
    rn_hqc256_lt (Cert256.hqc256_sn_dfr_mds_le_abel h hinj hmds) (by decide)

/-! ### Part 2: Formalized Conditional Cyclic-to-Symmetric Reduction (`CSR`) Bridge (Layer 3) -/

/-- **Hypothesis `CSR` (Cyclic-to-Symmetric Shift Replacement):**
An observable `f : Vec n → ℝ` satisfies `CSR` with discrepancy factor `C_CSR ≥ 0` if replacing
i.i.d. uniform cyclic shifts `(x * r2~ + y * r1~ + e)` in `F_2[X]/(X^n - 1)` by independent
`S_n`-uniform weight-`w` vectors `(U_1 + ... + U_{2*wr} + E)` changes the expectation by at most
a multiplicative factor `C_CSR`. -/
def SatisfiesCSR (n w wr we : ℕ) [NeZero n] (C_CSR : ℝ) (f : Vec n → ℝ) : Prop :=
  0 ≤ C_CSR ∧
  hqcIidShiftExp n w wr we (fun z => f (polyToVec z)) ≤ C_CSR * snWalkExp n w we (2 * wr) f

/-- Concrete non-constant, non-degenerate witness for `SatisfiesCSR`:
for the single-bit marginal error observable `v ↦ 1[v 0 = 1]` at `(n=2, w=1, wr=1, we=1)`,
BOTH `hqcIidShiftExp` and `snWalkExp` equal `1/2` identically, so `SatisfiesCSR` holds with
exact constant `C_CSR = 1`! -/
theorem satisfiesCSR_witness :
    SatisfiesCSR 2 1 1 1 1 (fun v : Vec 2 => if v 0 = 1 then (1 : ℝ) else 0) := by
  refine ⟨zero_le_one, ?_⟩
  have hlhs : hqcIidShiftExp 2 1 1 1 (fun z => if polyToVec z 0 = 1 then (1 : ℝ) else 0) = 1 / 2 := by
    have h := exact_marginal_iid_shifts (n := 2) (w := 1) (wr := 1) (we := 1) (by decide) (by decide) 0
    have heq : (fun z : PolyRing 2 => if polyToVec z 0 = 1 then (1 : ℝ) else 0) =
        (fun z : PolyRing 2 => if z 0 = 1 then (1 : ℝ) else 0) := by
      funext z; simp [polyToVec]
    rw [heq, h]; norm_num
  have hrhs : snWalkExp 2 1 1 2 (fun v : Vec 2 => if v 0 = 1 then (1 : ℝ) else 0) = 1 / 2 := by
    let e0 : Vec 2 := fun i => if i = 0 then 1 else 0
    let e1 : Vec 2 := fun i => if i = 1 then 1 else 0
    have hne : e0 ≠ e1 := fun h => by
      have := congrFun h 0; simp [e0, e1] at this
    have hsph : weightSphere 2 1 = {e0, e1} := by
      ext v
      simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hwt : hammingWeight v = (if v 0 ≠ 0 then 1 else 0) + (if v 1 ≠ 0 then 1 else 0) := by
        unfold hammingWeight; simp [Finset.card_filter, Fin.sum_univ_two]
      rw [hwt]
      rcases zmod2_cases (v 0) with h0 | h0 <;> rcases zmod2_cases (v 1) with h1 | h1
      · constructor
        · intro hw; simp [h0, h1] at hw
        · rintro (rfl | rfl) <;> simp [e0, e1] at h0 h1
      · constructor
        · intro _; right; funext i; fin_cases i <;> simp [h0, h1, e1]
        · intro _; simp [h0, h1]
      · constructor
        · intro _; left; funext i; fin_cases i <;> simp [h0, h1, e0]
        · intro _; simp [h0, h1]
      · constructor
        · intro hw; simp [h0, h1] at hw
        · rintro (rfl | rfl) <;> simp [e0, e1] at h0 h1
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hstep : ∀ z : Vec 2,
        unifSphereExp 2 1 (fun u => if (z + u) 0 = 1 then (1 : ℝ) else 0) = 1 / 2 := by
      intro z
      unfold unifSphereExp
      rw [hsph, Finset.sum_pair hne]
      have hc : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
      rw [hc]
      rcases zmod2_cases (z 0) with h0 | h0 <;>
        simp [e0, e1, h0, h11]
    unfold snWalkExp
    simp_rw [hstep]
    unfold snWalkExp
    simp_rw [unifSphereExp_const (n := 2) (k := 1) (by decide) (1 / 2 : ℝ)]
    unfold snWalkExp
    exact unifSphereExp_const (n := 2) (k := 1) (by decide) (1 / 2 : ℝ)
  rw [hlhs, hrhs]; linarith

/-- Master helper combining Layer 1 (Theorem 3.4 `rn_without_to_iid`) + Layer 2 (`CertData`)
+ Layer 3 (`SatisfiesCSR`) into a conditional raw-cyclic-ring DFR theorem! -/
private lemma cyclic_dfr_worst_of_csr {n w wr we s rnNum rnDen cMax target : ℕ} [NeZero n]
    (hwr : wr ≤ n) (hs : s = 2 * wr) (hden : 0 < rnDen)
    (hrn_lt : rnFactor n wr < (rnNum : ℝ) / (rnDen : ℝ))
    {f : Vec n → ℝ} (hf : ∀ v, 0 ≤ f v)
    {C_CSR : ℝ} (hcsr : SatisfiesCSR n w wr we C_CSR f) (hC_le : C_CSR ≤ (cMax : ℝ))
    {res : DyadQ} (hsn_le : snWalkExp n w we s f ≤ dyadEval res)
    (hchk : dyadMulRatLtPow2Neg res (rnNum * cMax) rnDen target = true) :
    hqcRingExp n w wr we (fun z => f (polyToVec z)) < (2 : ℝ) ^ (-(target : ℤ)) := by
  rw [hs] at hsn_le
  have h1 := rn_without_to_iid (n := n) (w := w) (wr := wr) (we := we) hwr (fun z => hf (polyToVec z))
  have hsn_nn : 0 ≤ snWalkExp n w we (2 * wr) f := snWalkExp_nonneg (2 * wr) hf
  have h2 : rnFactor n wr * hqcIidShiftExp n w wr we (fun z => f (polyToVec z)) ≤
      ((rnNum : ℝ) / (rnDen : ℝ)) * ((cMax : ℝ) * dyadEval res) := by
    have ha : hqcIidShiftExp n w wr we (fun z => f (polyToVec z)) ≤ (cMax : ℝ) * dyadEval res :=
      hcsr.2.trans ((mul_le_mul_of_nonneg_right hC_le hsn_nn).trans
        (mul_le_mul_of_nonneg_left hsn_le (Nat.cast_nonneg cMax)))
    calc
      rnFactor n wr * hqcIidShiftExp n w wr we (fun z => f (polyToVec z))
          ≤ rnFactor n wr * ((cMax : ℝ) * dyadEval res) :=
            mul_le_mul_of_nonneg_left ha (rnFactor_nonneg n wr)
      _ ≤ ((rnNum : ℝ) / (rnDen : ℝ)) * ((cMax : ℝ) * dyadEval res) :=
            mul_le_mul_of_nonneg_right hrn_lt.le (mul_nonneg (Nat.cast_nonneg cMax) (dyadEval_nonneg res))
  have h3 := dyadMulRatLtPow2Neg_sound hden hchk
  have hrew : dyadEval res * (((rnNum * cMax : ℕ) : ℝ) / (rnDen : ℝ)) =
      ((rnNum : ℝ) / (rnDen : ℝ)) * ((cMax : ℝ) * dyadEval res) := by push_cast; ring
  rw [hrew] at h3
  exact (h1.trans h2).trans_lt h3

/-- Master helper for MDS uniform-message conditional raw-cyclic-ring DFR under `CSR`! -/
private lemma cyclic_dfr_mds_of_csr {n n1 k w wr we s rnNum rnDen cMax target : ℕ} [NeZero n]
    (hwr : wr ≤ n) (hs : s = 2 * wr) (hden : 0 < rnDen)
    (hrn_lt : rnFactor n wr < (rnNum : ℝ) / (rnDen : ℝ))
    {F : (Fin k → RMBlockMsg) → Vec n → ℝ} (hF : ∀ msg v, 0 ≤ F msg v)
    {C_CSR : ℝ}
    (hcsr : SatisfiesCSR n w wr we C_CSR (fun v => (∑ msg : Fin k → RMBlockMsg, F msg v) / (256 : ℝ) ^ k))
    (hC_le : C_CSR ≤ (cMax : ℝ))
    {res : DyadQ}
    (hsn_le : (∑ msg : Fin k → RMBlockMsg, snWalkExp n w we s (F msg)) / (256 : ℝ) ^ k ≤ dyadEval res)
    (hchk : dyadMulRatLtPow2Neg res (rnNum * cMax) rnDen target = true) :
    hqcRingExp n w wr we (fun z => (∑ msg : Fin k → RMBlockMsg, F msg (polyToVec z)) / (256 : ℝ) ^ k) <
      (2 : ℝ) ^ (-(target : ℤ)) := by
  have _ := n1
  -- Show `snWalkExp` commutes with finite sum and division by `256^k`!
  have hcomm : snWalkExp n w we s (fun v => (∑ msg : Fin k → RMBlockMsg, F msg v) / (256 : ℝ) ^ k) =
      (∑ msg : Fin k → RMBlockMsg, snWalkExp n w we s (F msg)) / (256 : ℝ) ^ k := by
    have hdiv : ∀ (m : ℕ) (g : Vec n → ℝ) (c : ℝ),
        snWalkExp n w we m (fun v => g v / c) = snWalkExp n w we m g / c := by
      intro m g c
      have heq : (fun v => g v / c) = (fun v => c⁻¹ * g v) := by funext v; rw [div_eq_inv_mul]
      rw [heq, snWalkExp_const_mul, div_eq_inv_mul]
    have hadd : ∀ (m : ℕ) (g1 g2 : Vec n → ℝ),
        snWalkExp n w we m (fun v => g1 v + g2 v) = snWalkExp n w we m g1 + snWalkExp n w we m g2 := by
      intro m
      induction m with
      | zero =>
        intro g1 g2; unfold snWalkExp unifSphereExp
        rw [Finset.sum_add_distrib, add_div]
      | succ m ih =>
        intro g1 g2; unfold snWalkExp
        have hstep : (fun z => unifSphereExp n w (fun u => g1 (z + u) + g2 (z + u))) =
            fun z => unifSphereExp n w (fun u => g1 (z + u)) +
              unifSphereExp n w (fun u => g2 (z + u)) := by
          funext z; unfold unifSphereExp; rw [Finset.sum_add_distrib, add_div]
        rw [hstep, ih]
    have hsum : ∀ (m : ℕ) {ι : Type} (S : Finset ι) (G : ι → Vec n → ℝ),
        snWalkExp n w we m (fun v => ∑ i ∈ S, G i v) = ∑ i ∈ S, snWalkExp n w we m (G i) := by
      intro m ι S G
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 : ∀ r : ℕ, snWalkExp n w we r (fun _ => (0 : ℝ)) = 0 := by
          intro r; induction r with
          | zero => simp [snWalkExp, unifSphereExp]
          | succ r ih => simp [snWalkExp, unifSphereExp, ih]
        exact h0 m
      | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        rw [hadd, ih]
    rw [hdiv]
    congr 1
    exact hsum s Finset.univ F
  rw [← hcomm] at hsn_le
  exact cyclic_dfr_worst_of_csr
    (f := fun v => (∑ msg : Fin k → RMBlockMsg, F msg v) / (256 : ℝ) ^ k)
    hwr hs hden hrn_lt
    (fun v => div_nonneg (Finset.sum_nonneg fun msg _ => hF msg v) (by positivity))
    hcsr hC_le hsn_le hchk

/-- **Layer 3 HQC-128 Conditional Raw-Cyclic-Ring Bridge (Worst-Case Tie-Breaking):**
For ANY `C_CSR ≤ 48` (`> 2^5.5`), exact raw cyclic ring HQC-128 DFR `< 2^(-128)`! -/
theorem hqc128_cyclic_dfr_worst_of_csr
    (h : 46 * (128 * 3) ≤ 17669) (tieRank : RMBlockMsg → ℕ) (cw : Fin 46 → RMBlockMsg)
    {C_CSR : ℝ}
    (hcsr : SatisfiesCSR 17669 66 75 75 C_CSR
      (fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank cw e then 1 else 0))
    (hC : C_CSR ≤ 48) :
    hqcRingExp 17669 66 75 75
      (fun e' => if outerDecodeFail (hqcBlkSlice h) 15 tieRank cw (polyToVec e') then 1 else 0) <
      (2 : ℝ) ^ (-128 : ℤ) :=
  cyclic_dfr_worst_of_csr (s := 150) (cMax := 48)
    (f := fun e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank cw e then 1 else 0)
    (by decide) (by decide) (by decide) rn_hqc128_lt
    (fun _ => by split_ifs <;> norm_num) hcsr (by simpa using hC)
    (Cert128.hqc128_sn_dfr_worst_le_abel h tieRank cw) (by decide)

/-- **Layer 3 HQC-128 Conditional Raw-Cyclic-Ring Bridge (MDS Uniform-Message):**
For ANY `C_CSR ≤ 4300` (`> 2^12 > 2^11.9`), exact raw cyclic ring HQC-128 MDS DFR `< 2^(-128)`! -/
theorem hqc128_cyclic_dfr_mds_of_csr
    (h : 46 * (128 * 3) ≤ 17669)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 16 → RMBlockMsg) → (Fin 46 → RMBlockMsg)} (hmds : IsMDSProjection enc)
    {C_CSR : ℝ}
    (hcsr : SatisfiesCSR 17669 66 75 75 C_CSR
      (fun e => (∑ msg : Fin 16 → RMBlockMsg,
        if outerDecodeFail (hqcBlkSlice h) 15 tieRank (enc msg) e then (1 : ℝ) else 0) / (256 : ℝ) ^ 16))
    (hC : C_CSR ≤ 4300) :
    hqcRingExp 17669 66 75 75
      (fun e' => (∑ msg : Fin 16 → RMBlockMsg,
        if outerDecodeFail (hqcBlkSlice h) 15 tieRank (enc msg) (polyToVec e') then (1 : ℝ) else 0) /
          (256 : ℝ) ^ 16) <
      (2 : ℝ) ^ (-128 : ℤ) :=
  cyclic_dfr_mds_of_csr (n1 := 46) (s := 150) (cMax := 4300)
    (F := fun msg e => if outerDecodeFail (hqcBlkSlice h) 15 tieRank (enc msg) e then (1 : ℝ) else 0)
    (by decide) (by decide) (by decide)
    rn_hqc128_lt (fun _ _ => by split_ifs <;> norm_num) hcsr (by simpa using hC)
    (Cert128.hqc128_sn_dfr_mds_le_abel h hinj hmds) (by decide)

/-- **Layer 3 HQC-192 Conditional Raw-Cyclic-Ring Bridge (Worst-Case Tie-Breaking):**
For ANY `C_CSR ≤ 3` (`> 2^1.5`), exact raw cyclic ring HQC-192 DFR `< 2^(-192)`! -/
theorem hqc192_cyclic_dfr_worst_of_csr
    (h : 56 * (128 * 5) ≤ 35851) (tieRank : RMBlockMsg → ℕ) (cw : Fin 56 → RMBlockMsg)
    {C_CSR : ℝ}
    (hcsr : SatisfiesCSR 35851 100 114 114 C_CSR
      (fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank cw e then 1 else 0))
    (hC : C_CSR ≤ 3) :
    hqcRingExp 35851 100 114 114
      (fun e' => if outerDecodeFail (hqcBlkSlice h) 16 tieRank cw (polyToVec e') then 1 else 0) <
      (2 : ℝ) ^ (-192 : ℤ) :=
  cyclic_dfr_worst_of_csr (s := 228) (cMax := 3)
    (f := fun e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank cw e then 1 else 0)
    (by decide) (by decide) (by decide) rn_hqc192_lt
    (fun _ => by split_ifs <;> norm_num) hcsr (by simpa using hC)
    (Cert192.hqc192_sn_dfr_worst_le_abel h tieRank cw) (by decide)

/-- **Layer 3 HQC-192 Conditional Raw-Cyclic-Ring Bridge (MDS Uniform-Message):**
For ANY `C_CSR ≤ 220` (`> 2^7.7`), exact raw cyclic ring HQC-192 MDS DFR `< 2^(-192)`! -/
theorem hqc192_cyclic_dfr_mds_of_csr
    (h : 56 * (128 * 5) ≤ 35851)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 24 → RMBlockMsg) → (Fin 56 → RMBlockMsg)} (hmds : IsMDSProjection enc)
    {C_CSR : ℝ}
    (hcsr : SatisfiesCSR 35851 100 114 114 C_CSR
      (fun e => (∑ msg : Fin 24 → RMBlockMsg,
        if outerDecodeFail (hqcBlkSlice h) 16 tieRank (enc msg) e then (1 : ℝ) else 0) / (256 : ℝ) ^ 24))
    (hC : C_CSR ≤ 220) :
    hqcRingExp 35851 100 114 114
      (fun e' => (∑ msg : Fin 24 → RMBlockMsg,
        if outerDecodeFail (hqcBlkSlice h) 16 tieRank (enc msg) (polyToVec e') then (1 : ℝ) else 0) /
          (256 : ℝ) ^ 24) <
      (2 : ℝ) ^ (-192 : ℤ) :=
  cyclic_dfr_mds_of_csr (n1 := 56) (s := 228) (cMax := 220)
    (F := fun msg e => if outerDecodeFail (hqcBlkSlice h) 16 tieRank (enc msg) e then (1 : ℝ) else 0)
    (by decide) (by decide) (by decide)
    rn_hqc192_lt (fun _ _ => by split_ifs <;> norm_num) hcsr (by simpa using hC)
    (Cert192.hqc192_sn_dfr_mds_le_abel h hinj hmds) (by decide)

/-- **Layer 3 HQC-256 Conditional Raw-Cyclic-Ring Bridge (Worst-Case Tie-Breaking):**
For ANY `C_CSR ≤ 26` (`> 2^4.7`), exact raw cyclic ring HQC-256 DFR `< 2^(-256)`! -/
theorem hqc256_cyclic_dfr_worst_of_csr
    (h : 90 * (128 * 5) ≤ 57637) (tieRank : RMBlockMsg → ℕ) (cw : Fin 90 → RMBlockMsg)
    {C_CSR : ℝ}
    (hcsr : SatisfiesCSR 57637 131 149 149 C_CSR
      (fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank cw e then 1 else 0))
    (hC : C_CSR ≤ 26) :
    hqcRingExp 57637 131 149 149
      (fun e' => if outerDecodeFail (hqcBlkSlice h) 29 tieRank cw (polyToVec e') then 1 else 0) <
      (2 : ℝ) ^ (-256 : ℤ) :=
  cyclic_dfr_worst_of_csr (s := 298) (cMax := 26)
    (f := fun e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank cw e then 1 else 0)
    (by decide) (by decide) (by decide) rn_hqc256_lt
    (fun _ => by split_ifs <;> norm_num) hcsr (by simpa using hC)
    (Cert256.hqc256_sn_dfr_worst_le_abel h tieRank cw) (by decide)

/-- **Layer 3 HQC-256 Conditional Raw-Cyclic-Ring Bridge (MDS Uniform-Message):**
For ANY `C_CSR ≤ 25000` (`> 2^14.6 > 2^14.5`), exact raw cyclic ring HQC-256 MDS DFR `< 2^(-256)`! -/
theorem hqc256_cyclic_dfr_mds_of_csr
    (h : 90 * (128 * 5) ≤ 57637)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin 32 → RMBlockMsg) → (Fin 90 → RMBlockMsg)} (hmds : IsMDSProjection enc)
    {C_CSR : ℝ}
    (hcsr : SatisfiesCSR 57637 131 149 149 C_CSR
      (fun e => (∑ msg : Fin 32 → RMBlockMsg,
        if outerDecodeFail (hqcBlkSlice h) 29 tieRank (enc msg) e then (1 : ℝ) else 0) / (256 : ℝ) ^ 32))
    (hC : C_CSR ≤ 25000) :
    hqcRingExp 57637 131 149 149
      (fun e' => (∑ msg : Fin 32 → RMBlockMsg,
        if outerDecodeFail (hqcBlkSlice h) 29 tieRank (enc msg) (polyToVec e') then (1 : ℝ) else 0) /
          (256 : ℝ) ^ 32) <
      (2 : ℝ) ^ (-256 : ℤ) :=
  cyclic_dfr_mds_of_csr (n1 := 90) (s := 298) (cMax := 25000)
    (F := fun msg e => if outerDecodeFail (hqcBlkSlice h) 29 tieRank (enc msg) e then (1 : ℝ) else 0)
    (by decide) (by decide) (by decide)
    rn_hqc256_lt (fun _ _ => by split_ifs <;> norm_num) hcsr (by simpa using hC)
    (Cert256.hqc256_sn_dfr_mds_le_abel h hinj hmds) (by decide)

/-! ### Part 3: Machine-Checked Adversarial Counterexamples (Barriers C2, C3, C4) -/

/-- **Counterexample C3 (Strong Rayleigh / Negative Association Failure at `n = 2`):**
For independent `U, E ~ Unif(S_1(2)) = {(1, 0), (0, 1)}`, their mod-2 XOR `Z = U + E` is
`(0, 0)` with probability `1/2` and `(1, 1)` with probability `1/2`, so
`Cov(Z_0, Z_1) = 1/2 - (1/2) * (1/2) = +1/4 > 0`!
This machine-checks why Strong Rayleigh and Negative Association fail universally under XOR. -/
theorem counterexample_c3_strong_rayleigh_n2 :
    snWalkExp 2 1 1 1 (fun z => (if z 0 = 1 then (1 : ℝ) else 0) * (if z 1 = 1 then 1 else 0)) -
      snWalkExp 2 1 1 1 (fun z => if z 0 = 1 then 1 else 0) *
      snWalkExp 2 1 1 1 (fun z => if z 1 = 1 then 1 else 0) = 1 / 4 := by
  let e0 : Vec 2 := fun i => if i = 0 then 1 else 0
  let e1 : Vec 2 := fun i => if i = 1 then 1 else 0
  have hne : e0 ≠ e1 := fun h => by have := congrFun h 0; simp [e0, e1] at this
  have hsph : weightSphere 2 1 = {e0, e1} := by
    ext v
    simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hwt : hammingWeight v = (if v 0 ≠ 0 then 1 else 0) + (if v 1 ≠ 0 then 1 else 0) := by
      unfold hammingWeight; simp [Finset.card_filter, Fin.sum_univ_two]
    rw [hwt]
    rcases zmod2_cases (v 0) with h0 | h0 <;> rcases zmod2_cases (v 1) with h1 | h1
    · exact ⟨fun hw => by simp [h0, h1] at hw, by rintro (rfl | rfl) <;> simp [e0, e1] at h0 h1⟩
    · exact ⟨fun _ => Or.inr (by funext i; fin_cases i <;> simp [h0, h1, e1]), fun _ => by simp [h0, h1]⟩
    · exact ⟨fun _ => Or.inl (by funext i; fin_cases i <;> simp [h0, h1, e0]), fun _ => by simp [h0, h1]⟩
    · exact ⟨fun hw => by simp [h0, h1] at hw, by rintro (rfl | rfl) <;> simp [e0, e1] at h0 h1⟩
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hc21 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
  have hjoint : snWalkExp 2 1 1 1
      (fun z => (if z 0 = 1 then (1 : ℝ) else 0) * (if z 1 = 1 then 1 else 0)) = 1 / 2 := by
    simp only [snWalkExp, unifSphereExp]
    rw [hsph, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne, hc21]
    simp [e0, e1, h11]
  have hm0 : snWalkExp 2 1 1 1 (fun z => if z 0 = 1 then (1 : ℝ) else 0) = 1 / 2 := by
    simp only [snWalkExp, unifSphereExp]
    rw [hsph, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne, hc21]
    simp [e0, e1, h11]
  have hm1 : snWalkExp 2 1 1 1 (fun z => if z 1 = 1 then (1 : ℝ) else 0) = 1 / 2 := by
    simp only [snWalkExp, unifSphereExp]
    rw [hsph, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne, hc21]
    simp [e0, e1, h11]
  rw [hjoint, hm0, hm1]; norm_num

/-- **Counterexample C2 (Exact Rational Pairwise Covariance at `n = 11, w = 2, wr = 3, we = 2`):**
On the exact raw cyclic ring `F_2[X]/(X^11 - 1)` with `w = 2, wr = 3, we = 2`,
`Cov(e'_i, e'_j) = 2020919 / 49825153125` identically for EVERY pair `i ≠ j`! -/
theorem counterexample_c2_pos_cov_n11_eq {i j : ZMod 11} (hij : i ≠ j) :
    hqcRingExp 11 2 3 2 (fun e' => (if e' i = 1 then 1 else 0) * (if e' j = 1 then 1 else 0)) -
      hqcRingExp 11 2 3 2 (fun e' => if e' i = 1 then 1 else 0) *
      hqcRingExp 11 2 3 2 (fun e' => if e' j = 1 then 1 else 0) =
    (2020919 : ℝ) / 49825153125 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [exact_pairwise_cov (by decide) (by decide) (by decide) (by decide) hij]
  have hc73 : Nat.choose 7 3 = 35 := by decide
  have hc72 : Nat.choose 7 2 = 21 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc113 : Nat.choose 11 3 = 165 := by decide
  have hc93 : Nat.choose 9 3 = 84 := by decide
  have hc92 : Nat.choose 9 2 = 36 := by decide
  have hc112 : Nat.choose 11 2 = 55 := by decide
  have ha2 : a2xr 11 2 3 = -23 / 825 := by
    unfold a2xr krawtchoukNorm krawtchouk cycleRunCount
    simp [Finset.sum_range_succ, hc73, hc72, hc42, hc113, hc93, hc92, hc112]; norm_num
  have hk1 : krawtchoukNorm 11 2 3 = 7 / 55 := by
    unfold krawtchoukNorm krawtchouk
    simp [Finset.sum_range_succ, hc113, hc93, hc92]; norm_num
  have he1 : krawtchoukNorm 11 1 2 = 7 / 11 := by
    rw [krawtchoukNorm_one (by decide) (by decide)]; norm_num
  have he2 : krawtchoukNorm 11 2 2 = 19 / 55 := by
    rw [krawtchoukNorm_two (by decide) (by decide)]; norm_num
  rw [ha2, hk1, he1, he2]; norm_num

/-- **Counterexample C2 (Strict Positivity Corollary at `n = 11, w = 2, wr = 3, we = 2`):**
On the exact raw cyclic ring `F_2[X]/(X^11 - 1)` with `w = 2, wr = 3, we = 2`,
`Cov(e'_i, e'_j) = +2020919 / 49825153125 > 0` strictly for EVERY pair `i ≠ j`!
This disproves any universal negative-dependence theorem for `e' = x*r2 + y*r1 + e`. -/
theorem counterexample_c2_pos_cov_n11 {i j : ZMod 11} (hij : i ≠ j) :
    0 < hqcRingExp 11 2 3 2 (fun e' => (if e' i = 1 then 1 else 0) * (if e' j = 1 then 1 else 0)) -
      hqcRingExp 11 2 3 2 (fun e' => if e' i = 1 then 1 else 0) *
      hqcRingExp 11 2 3 2 (fun e' => if e' j = 1 then 1 else 0) := by
  rw [counterexample_c2_pos_cov_n11_eq hij]; norm_num

private lemma overlap_tail_gt_pow2_neg {n w lam target : ℕ} [NeZero n]
    (hn_prime : Nat.Prime n) (hw0 : 1 ≤ w) (hwn : w < n) (hlam : lam < w) {d : ZMod n} (hd : d ≠ 0)
    (hfast : Nat.choose n w < cycleRunCount n w lam * 2 ^ target) :
    (2 : ℝ) ^ (-(target : ℤ)) <
      unifPolyExp n w (fun x => if lam ≤ cyclicOverlap x d then 1 else 0) := by
  have : Fact (Nat.Prime n) := ⟨hn_prime⟩
  rw [agl_overlap_invariance hd (fun l => if lam ≤ l then (1 : ℝ) else 0)]
  have hge_single : ((cycleRunCount n w lam : ℕ) : ℝ) / (Nat.choose n w : ℝ) ≤
      unifPolyExp n w (fun x => if lam ≤ cyclicOverlap x 1 then 1 else 0) := by
    unfold unifPolyExp
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← card_polySphere_overlap_eq hw0 hwn hlam]
    have hsub : (polySphere n w).filter (fun x => cyclicOverlap x 1 = lam) ⊆ polySphere n w :=
      Finset.filter_subset _ _
    have h1 : (((polySphere n w).filter (fun x => cyclicOverlap x 1 = lam)).card : ℝ) =
        ∑ x ∈ (polySphere n w).filter (fun x => cyclicOverlap x 1 = lam),
          (if lam ≤ cyclicOverlap x 1 then (1 : ℝ) else 0) := by
      have hconst : ∀ x ∈ (polySphere n w).filter (fun x => cyclicOverlap x 1 = lam),
          (if lam ≤ cyclicOverlap x 1 then (1 : ℝ) else 0) = 1 := fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]
        simp only [le_refl, ↓reduceIte]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
  refine lt_of_lt_of_le ?_ hge_single
  have hpos_ch : (0 : ℝ) < (Nat.choose n w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwn.le)
  have hpow_rew : (2 : ℝ) ^ (-(target : ℤ)) = 1 / (2 : ℝ) ^ target := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [hpow_rew, div_lt_div_iff₀ (pow2R_pos target) hpos_ch, one_mul]
  exact_mod_cast hfast

set_option maxRecDepth 2048 in
private theorem check_c4_hqc128_112 :
    fastChoose 17669 66 <
      (17669 * fastChoose 65 45 * fastChoose 17602 45 / 46) * 2 ^ 112 := by
  decide

/-- **Counterexample C4 (Tight `> 2^(-112)` Global Good-Key Conditioning Impossibility for HQC-128):**
On exact HQC-128 (`n = 17669, w = 66`), the probability that a uniformly random secret key `x`
has at least `20` step-`128` self-overlap pairs (`λ_128(x) ≥ 20`) strictly exceeds `2^(-112)`
(exact value `2^(-111.4175)`). -/
theorem counterexample_c4_global_good_key_hqc128_tight :
    (2 : ℝ) ^ (-112 : ℤ) <
      unifPolyExp 17669 66 (fun x => if 20 ≤ cyclicOverlap x 128 then 1 else 0) := by
  have h128_ne : (128 : ZMod 17669) ≠ 0 := by decide
  have hfast : Nat.choose 17669 66 < cycleRunCount 17669 66 20 * 2 ^ 112 := by
    unfold cycleRunCount
    rw [← fastChoose_eq, ← fastChoose_eq, ← fastChoose_eq]
    exact check_c4_hqc128_112
  exact overlap_tail_gt_pow2_neg (n := 17669) (w := 66) (lam := 20) (target := 112) (d := 128)
    hqc128_prime_and_prim2.1 (by decide) (by decide) (by decide) h128_ne hfast

/-- **Counterexample C4 (`> 2^(-128)` Security-Level Corollary for HQC-128):**
Immediate consequence of `counterexample_c4_global_good_key_hqc128_tight`: no global good-key
event `G(x, y)` with `Pr[¬G] ≤ 2^(-128)` can exclude keys with `λ_128(x) ≥ 20`. -/
theorem counterexample_c4_global_good_key_hqc128 :
    (2 : ℝ) ^ (-128 : ℤ) <
      unifPolyExp 17669 66 (fun x => if 20 ≤ cyclicOverlap x 128 then 1 else 0) :=
  lt_trans (by norm_num : (2 : ℝ) ^ (-128 : ℤ) < (2 : ℝ) ^ (-112 : ℤ))
    counterexample_c4_global_good_key_hqc128_tight

end HqcDfr
