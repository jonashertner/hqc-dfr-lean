module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import HqcDfr.RobbinsTilt
public import HqcDfr.Params

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HqcDfr.BucketCert: Pure-Kernel `Psi` Certifier, `DyadQ` & Step 4.4 Bucketed Abel Summation

Connects Theorems 4.2, 4.3, 4.4, and 4.5 into a complete pure-kernel DFR certification engine:
1. Exact nonnegative dyadic rationals `DyadQ := ℕ × ℕ` (`num / 2^shift`) with exact
   `dyadLe`, `dyadAdd`, `dyadSub`, `dyadMul`, `dyadLtPow2Neg`.
2. Linear-time exact `fBlk` coefficient builder `buildFBlkCoeffs` (using incremental binomial
   recurrence, zero list lookups inside the inner loop) and weighted homogeneous Horner
   evaluator `homogEval` for `binomExp (128 * m) q (fBlk m τ)`.
3. Pure-kernel `certifyPsi` + `certifyPsi_sound` combining Theorems 4.4 & 4.5 with `dLogNat`
   and `dExpUpperDyad`.
4. Step 4.4 bucketed Abel summation `sum_weight_psi_le_abel` and pure-kernel certifier
   `abelSumDyad` + master `S_n`-DFR certification theorems (worst-case & MDS uniform-message,
   with and without exact Radon-Nikodym rational overhead `rnNum / rnDen`).
-/

@[expose] public section

namespace HqcDfr

open scoped BigOperators

/-! ### Part 1: Exact Nonnegative Dyadic Rationals `DyadQ` -/

/-- Exact nonnegative dyadic rational `(num, shift)` denoting `num / 2^shift`. -/
abbrev DyadQ := ℕ × ℕ

/-- Real value of a `DyadQ`. -/
noncomputable def dyadEval (d : DyadQ) : ℝ :=
  (d.1 : ℝ) / (2 : ℝ) ^ d.2

lemma dyadEval_nonneg (d : DyadQ) : 0 ≤ dyadEval d :=
  div_nonneg (Nat.cast_nonneg _) (pow2R_pos d.2).le

def dyadZero : DyadQ := (0, 0)
def dyadOne : DyadQ := (1, 0)

@[simp] lemma dyadEval_zero : dyadEval dyadZero = 0 := by simp [dyadEval, dyadZero]
@[simp] lemma dyadEval_one : dyadEval dyadOne = 1 := by simp [dyadEval, dyadOne]

/-- Exact decidable order `a ≤ b` on `DyadQ`. -/
def dyadLe (a b : DyadQ) : Bool :=
  if a.2 ≤ b.2 then
    decide (a.1 * 2 ^ (b.2 - a.2) ≤ b.1)
  else
    decide (a.1 ≤ b.1 * 2 ^ (a.2 - b.2))

lemma dyadLe_sound {a b : DyadQ} (h : dyadLe a b = true) : dyadEval a ≤ dyadEval b := by
  unfold dyadLe at h
  unfold dyadEval
  split_ifs at h with hsh
  · have hnat : a.1 * 2 ^ (b.2 - a.2) ≤ b.1 := of_decide_eq_true h
    have hR : (a.1 : ℝ) * (2 : ℝ) ^ (b.2 - a.2) ≤ (b.1 : ℝ) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ b.2 = (2 : ℝ) ^ a.2 * (2 : ℝ) ^ (b.2 - a.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    rw [div_le_div_iff₀ (pow2R_pos a.2) (pow2R_pos b.2), hpow]
    nlinarith [pow2R_pos a.2]
  · have hsh' : b.2 ≤ a.2 := Nat.le_of_not_ge hsh
    have hnat : a.1 ≤ b.1 * 2 ^ (a.2 - b.2) := of_decide_eq_true h
    have hR : (a.1 : ℝ) ≤ (b.1 : ℝ) * (2 : ℝ) ^ (a.2 - b.2) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ a.2 = (2 : ℝ) ^ b.2 * (2 : ℝ) ^ (a.2 - b.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    rw [div_le_div_iff₀ (pow2R_pos a.2) (pow2R_pos b.2), hpow]
    nlinarith [pow2R_pos b.2]

/-- Exact decidable strict inequality `d < 2^(-target)`. -/
def dyadLtPow2Neg (d : DyadQ) (target : ℕ) : Bool :=
  if target ≤ d.2 then
    decide (d.1 < 2 ^ (d.2 - target))
  else
    decide (d.1 * 2 ^ (target - d.2) < 1)

lemma dyadLtPow2Neg_sound {d : DyadQ} {target : ℕ} (h : dyadLtPow2Neg d target = true) :
    dyadEval d < (2 : ℝ) ^ (-(target : ℤ)) := by
  unfold dyadLtPow2Neg at h
  unfold dyadEval
  rw [zpow_neg, zpow_natCast, ← one_div]
  split_ifs at h with hsh
  · have hnat : d.1 < 2 ^ (d.2 - target) := of_decide_eq_true h
    have hR : (d.1 : ℝ) < (2 : ℝ) ^ (d.2 - target) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ d.2 = (2 : ℝ) ^ target * (2 : ℝ) ^ (d.2 - target) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    rw [div_lt_div_iff₀ (pow2R_pos d.2) (pow2R_pos target), hpow]
    nlinarith [pow2R_pos target]
  · have hsh' : d.2 ≤ target := Nat.le_of_not_ge hsh
    have hnat : d.1 * 2 ^ (target - d.2) < 1 := of_decide_eq_true h
    have hR : (d.1 : ℝ) * (2 : ℝ) ^ (target - d.2) < 1 := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ target = (2 : ℝ) ^ d.2 * (2 : ℝ) ^ (target - d.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    rw [div_lt_div_iff₀ (pow2R_pos d.2) (pow2R_pos target), hpow]
    nlinarith [pow2R_pos d.2]

/-- Exact decidable strict inequality `d * (num / den) < 2^(-target)` for positive rational `num / den`. -/
def dyadMulRatLtPow2Neg (d : DyadQ) (num den target : ℕ) : Bool :=
  if target ≤ d.2 then
    decide (d.1 * num < den * 2 ^ (d.2 - target))
  else
    decide (d.1 * num * 2 ^ (target - d.2) < den)

lemma dyadMulRatLtPow2Neg_sound {d : DyadQ} {num den target : ℕ} (hden : 0 < den)
    (h : dyadMulRatLtPow2Neg d num den target = true) :
    dyadEval d * ((num : ℝ) / (den : ℝ)) < (2 : ℝ) ^ (-(target : ℤ)) := by
  unfold dyadMulRatLtPow2Neg at h
  unfold dyadEval
  rw [zpow_neg, zpow_natCast, ← one_div, div_mul_div_comm]
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  split_ifs at h with hsh
  · have hnat : d.1 * num < den * 2 ^ (d.2 - target) := of_decide_eq_true h
    have hR : (d.1 : ℝ) * (num : ℝ) < (den : ℝ) * (2 : ℝ) ^ (d.2 - target) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ d.2 = (2 : ℝ) ^ target * (2 : ℝ) ^ (d.2 - target) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    rw [div_lt_div_iff₀ (mul_pos (pow2R_pos d.2) hdenR) (pow2R_pos target), hpow]
    nlinarith [pow2R_pos target]
  · have hsh' : d.2 ≤ target := Nat.le_of_not_ge hsh
    have hnat : d.1 * num * 2 ^ (target - d.2) < den := of_decide_eq_true h
    have hR : (d.1 : ℝ) * (num : ℝ) * (2 : ℝ) ^ (target - d.2) < (den : ℝ) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ target = (2 : ℝ) ^ d.2 * (2 : ℝ) ^ (target - d.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    rw [div_lt_div_iff₀ (mul_pos (pow2R_pos d.2) hdenR) (pow2R_pos target), hpow]
    nlinarith [pow2R_pos d.2]

/-- Exact addition of `DyadQ`. -/
def dyadAdd (a b : DyadQ) : DyadQ :=
  if a.2 ≤ b.2 then
    (a.1 * 2 ^ (b.2 - a.2) + b.1, b.2)
  else
    (a.1 + b.1 * 2 ^ (a.2 - b.2), a.2)

lemma dyadEval_add (a b : DyadQ) : dyadEval (dyadAdd a b) = dyadEval a + dyadEval b := by
  unfold dyadAdd dyadEval
  split_ifs with hsh
  · have hpow : (2 : ℝ) ^ b.2 = (2 : ℝ) ^ a.2 * (2 : ℝ) ^ (b.2 - a.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    push_cast
    rw [add_div, hpow, mul_div_mul_right _ _ (pow2R_pos (b.2 - a.2)).ne']
  · have hsh' : b.2 ≤ a.2 := Nat.le_of_not_ge hsh
    have hpow : (2 : ℝ) ^ a.2 = (2 : ℝ) ^ b.2 * (2 : ℝ) ^ (a.2 - b.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    push_cast
    rw [add_div, hpow, mul_div_mul_right _ _ (pow2R_pos (a.2 - b.2)).ne']

/-- Exact subtraction `b - a` on `DyadQ` (valid when `dyadLe a b = true`). -/
def dyadSub (b a : DyadQ) : DyadQ :=
  if a.2 ≤ b.2 then
    (b.1 - a.1 * 2 ^ (b.2 - a.2), b.2)
  else
    (b.1 * 2 ^ (a.2 - b.2) - a.1, a.2)

lemma dyadEval_sub {a b : DyadQ} (h : dyadLe a b = true) :
    dyadEval (dyadSub b a) = dyadEval b - dyadEval a := by
  unfold dyadLe at h
  unfold dyadSub dyadEval
  split_ifs at h ⊢ with hsh
  · have hnat : a.1 * 2 ^ (b.2 - a.2) ≤ b.1 := of_decide_eq_true h
    have hpow : (2 : ℝ) ^ b.2 = (2 : ℝ) ^ a.2 * (2 : ℝ) ^ (b.2 - a.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    rw [Nat.cast_sub hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_div, hpow,
      mul_div_mul_right _ _ (pow2R_pos (b.2 - a.2)).ne']
  · have hsh' : b.2 ≤ a.2 := Nat.le_of_not_ge hsh
    have hnat : a.1 ≤ b.1 * 2 ^ (a.2 - b.2) := of_decide_eq_true h
    have hpow : (2 : ℝ) ^ a.2 = (2 : ℝ) ^ b.2 * (2 : ℝ) ^ (a.2 - b.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    rw [Nat.cast_sub hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_div, hpow,
      mul_div_mul_right _ _ (pow2R_pos (a.2 - b.2)).ne']

/-- Exact multiplication of `DyadQ`. -/
def dyadMul (a b : DyadQ) : DyadQ :=
  (a.1 * b.1, a.2 + b.2)

lemma dyadEval_mul (a b : DyadQ) : dyadEval (dyadMul a b) = dyadEval a * dyadEval b := by
  unfold dyadMul dyadEval
  push_cast
  rw [pow_add, div_mul_div_comm]

/-- Outward-rounded shift normalization keeping `DyadQ` numerator compact (`<= 2^(keepBits + 1)`). -/
def dyadRoundUp (keepBits : ℕ) (d : DyadQ) : DyadQ :=
  let bl := Nat.log2 d.1
  if keepBits < bl ∧ keepBits < d.2 then
    let drop := Min.min (bl - keepBits) d.2
    let step := 2 ^ drop
    ((d.1 + step - 1) / step, d.2 - drop)
  else
    d

lemma dyadRoundUp_sound (keepBits : ℕ) (d : DyadQ) :
    dyadEval d ≤ dyadEval (dyadRoundUp keepBits d) := by
  unfold dyadRoundUp
  dsimp only
  split_ifs with h
  · unfold dyadEval
    set drop := Min.min (Nat.log2 d.1 - keepBits) d.2
    have hdrop : drop ≤ d.2 := min_le_right _ _
    have hstep_pos : 0 < 2 ^ drop := by positivity
    have hceil : d.1 ≤ ((d.1 + 2 ^ drop - 1) / 2 ^ drop) * 2 ^ drop := by
      have hdm : ((d.1 + 2 ^ drop - 1) / 2 ^ drop) * 2 ^ drop +
          (d.1 + 2 ^ drop - 1) % 2 ^ drop = d.1 + 2 ^ drop - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hmod := Nat.mod_lt (d.1 + 2 ^ drop - 1) hstep_pos
      omega
    have hceilR : (d.1 : ℝ) ≤ (((d.1 + 2 ^ drop - 1) / 2 ^ drop : ℕ) : ℝ) * (2 : ℝ) ^ drop := by
      exact_mod_cast hceil
    have hpow : (2 : ℝ) ^ d.2 = (2 : ℝ) ^ (d.2 - drop) * (2 : ℝ) ^ drop := by
      rw [← pow_add, Nat.sub_add_cancel hdrop]
    rw [div_le_div_iff₀ (pow2R_pos d.2) (pow2R_pos (d.2 - drop)), hpow]
    nlinarith [pow2R_pos (d.2 - drop)]
  · exact le_rfl

/-! ### Part 2: Incremental `fBlk` Coefficients & Weighted Homogeneous Horner Evaluator -/

/-- Valid precomputed `fBlk` upper-bound table for `b = 32*m .. 128*m` (length `96*m + 1`).
Entry `k` upper-bounds `2 * C(128*m, 32*m + k) * fBlk m (tauNum / 2) (32*m + k)`. -/
def FBlkCoeffsValid (m tauNum : ℕ) (coeffs : List ℕ) : Prop :=
  coeffs.length = 96 * m + 1 ∧
  ∀ k ≤ 96 * m,
    2 * (Nat.choose (128 * m) (32 * m + k) : ℝ) *
      fBlk m ((tauNum : ℝ) / 2) (32 * m + k) ≤ (coeffs.getD k 0 : ℝ)

/-- Inner hypergeometric tail sum `∑_{i=0}^{steps-1} 2 * C(h, j + i) * C(h, r - i)` via exact
incremental binomial recurrences (zero list traversals!). -/
def hypTailRecAux (h : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => acc
  | steps + 1, j, r, c1, c2, acc =>
    let acc' := acc + 2 * c1 * c2
    let c1' := c1 * (h - j) / (j + 1)
    let c2' := if r = 0 then 0 else c2 * r / (h - r + 1)
    hypTailRecAux h steps (j + 1) (r - 1) c1' c2' acc'

private lemma hypTailRecAux_eq (h : ℕ) :
    ∀ (steps j r acc : ℕ), r ≤ h → steps ≤ r + 1 →
      hypTailRecAux h steps j r (Nat.choose h j) (Nat.choose h r) acc =
        acc + ∑ i ∈ Finset.range steps, 2 * Nat.choose h (j + i) * Nat.choose h (r - i)
  | 0, _, _, acc, _, _ => by simp [hypTailRecAux]
  | steps + 1, j, r, acc, hrh, hsteps => by
    unfold hypTailRecAux
    have hc1 : Nat.choose h j * (h - j) / (j + 1) = Nat.choose h (j + 1) := by
      have hmul := Nat.choose_succ_right_eq h j
      have h1 : Nat.choose h j * (h - j) = Nat.choose h (j + 1) * (j + 1) := by
        simpa [Nat.mul_comm] using hmul.symm
      rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos j)]
    cases r with
    | zero =>
      have hst0 : steps = 0 := by omega
      subst hst0
      simp [hypTailRecAux]
    | succ r' =>
      have hc2 : (if r' + 1 = 0 then 0 else Nat.choose h (r' + 1) * (r' + 1) / (h - (r' + 1) + 1)) =
          Nat.choose h r' := by
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hmul := Nat.choose_succ_right_eq h r'
        have hsub : h - (r' + 1) + 1 = h - r' := by omega
        have hpos : 0 < h - r' := by omega
        rw [hsub, hmul, Nat.mul_div_cancel _ hpos]
      rw [hc1, hc2]
      have hsub1 : r' + 1 - 1 = r' := by omega
      rw [hsub1, hypTailRecAux_eq h steps (j + 1) r' _ (by omega) (by omega)]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.sub_zero]
      have hshift :
          ∑ x ∈ Finset.range steps, 2 * Nat.choose h (j + 1 + x) * Nat.choose h (r' - x) =
          ∑ x ∈ Finset.range steps, 2 * Nat.choose h (j + (x + 1)) * Nat.choose h (r' + 1 - (x + 1)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : j + 1 + x = j + (x + 1) := by omega
        have h2 : r' - x = r' + 1 - (x + 1) := by omega
        rw [h1, h2]
      rw [hshift]
      ring

/-- Compute exact/upper-bound coefficient `>= 2 * C(128*m, b) * fBlk m (tauNum / 2) b` for `32*m <= b <= 128*m`. -/
def fBlkCoeffAt (m tauNum bSat : ℕ) (rowH rowN : List ℕ) (b : ℕ) : ℕ :=
  let cN := 2 * rowN.getD b 0
  if bSat ≤ b || 96 * m < b then cN
  else
    let h := 64 * m
    let thr := 32 * m
    let hi := Min.min b h
    let c1_0 := rowH.getD thr 0
    let c2_0 := rowH.getD (b - thr) 0
    let tieTerm := tauNum * c1_0 * c2_0
    let strictSum :=
      if thr < hi then
        let c1_1 := c1_0 * (h - thr) / (thr + 1)
        let r0 := b - thr
        let c2_1 := c2_0 * r0 / (h - r0 + 1)
        hypTailRecAux h (hi - thr) (thr + 1) (r0 - 1) c1_1 c2_1 0
      else 0
    Min.min cN (254 * (tieTerm + strictSum))

/-- Build the full coefficient list of length `96 * m + 1` for `b = 32*m .. 128*m`. -/
def buildFBlkCoeffs (m tauNum bSat : ℕ) : List ℕ :=
  let rowH := fastChooseRow (64 * m)
  let rowN := fastChooseRow (128 * m)
  (List.range (96 * m + 1)).map (fun k => fBlkCoeffAt m tauNum bSat rowH rowN (32 * m + k))

/-- Soundness of `buildFBlkCoeffs`: unconditional for EVERY `m, tauNum, bSat`! -/
theorem buildFBlkCoeffs_valid (m tauNum bSat : ℕ) :
    FBlkCoeffsValid m tauNum (buildFBlkCoeffs m tauNum bSat) := by
  refine ⟨by simp [buildFBlkCoeffs], ?_⟩
  intro k hk
  set b := 32 * m + k
  have hb_ge : 32 * m ≤ b := by omega
  have hb_le : b ≤ 128 * m := by omega
  have hget : (buildFBlkCoeffs m tauNum bSat).getD k 0 =
      fBlkCoeffAt m tauNum bSat (fastChooseRow (64 * m)) (fastChooseRow (128 * m)) b := by
    unfold buildFBlkCoeffs
    have hlt : k < (List.range (96 * m + 1)).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  rw [hget]
  unfold fBlkCoeffAt
  have hcN : (fastChooseRow (128 * m)).getD b 0 = Nat.choose (128 * m) b := fastChooseRow_getD (128 * m) b
  dsimp only
  rw [hcN]
  by_cases hcut : (decide (bSat ≤ b) || decide (96 * m < b)) = true
  · simp only [hcut, ↓reduceIte]
    -- Saturated / trivial upper bound `fBlk <= 1`
    push_cast
    have h1 := fBlk_le_one m ((tauNum : ℝ) / 2) b
    have hc_nn : (0 : ℝ) ≤ 2 * (Nat.choose (128 * m) b : ℝ) := by positivity
    nlinarith
  · have hcutF : (decide (bSat ≤ b) || decide (96 * m < b)) = false := by
      cases hb : (decide (bSat ≤ b) || decide (96 * m < b)) <;> simp_all
    simp only [hcutF, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hcut
    obtain ⟨_, hb96⟩ := hcut
    set h := 64 * m
    set thr := 32 * m
    set hi := Min.min b h
    have hc1_0 : (fastChooseRow h).getD thr 0 = Nat.choose h thr := fastChooseRow_getD h thr
    have hc2_0 : (fastChooseRow h).getD (b - thr) 0 = Nat.choose h (b - thr) :=
      fastChooseRow_getD h (b - thr)
    rw [hc1_0, hc2_0]
    have hbr_le : b - thr ≤ h := by omega
    have hthr_le_hi : thr ≤ hi := le_min hb_ge (by omega)
    -- Show `2 * C(128*m, b) * fBlk m (tauNum / 2) b = min (2 * C(128*m, b)) (254 * (tieTerm + strictSum))`
    have hch_pos : (0 : ℝ) < (Nat.choose (128 * m) b : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hb_le)
    have hmin_eq : 2 * (Nat.choose (128 * m) b : ℝ) * fBlk m ((tauNum : ℝ) / 2) b =
        Min.min (2 * (Nat.choose (128 * m) b : ℝ))
          (254 * (2 * ∑ j ∈ Finset.range (b + 1),
            (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
              ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0)))) := by
      unfold fBlk hypExp
      have h2c : (0 : ℝ) ≤ 2 * (Nat.choose (128 * m) b : ℝ) := by positivity
      rw [mul_min_of_nonneg _ _ h2c, mul_one]
      congr 1
      have hnb : 128 * m - 64 * m = h := by omega
      rw [hnb]
      have hsum_cast :
          (∑ x ∈ Finset.range (b + 1),
            ((Nat.choose (64 * m) x * Nat.choose h (b - x) : ℕ) : ℝ) *
              ((if 32 * m < x then (1 : ℝ) else 0) + (if x = 32 * m then (tauNum : ℝ) / 2 else 0))) =
          ∑ x ∈ Finset.range (b + 1),
            (Nat.choose h x * Nat.choose h (b - x) : ℝ) *
              ((if thr < x then (1 : ℝ) else 0) + (if x = thr then (tauNum : ℝ) / 2 else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Nat.cast_mul, h, thr]
      rw [hsum_cast]
      field_simp [hch_pos.ne']
    -- Now evaluate `2 * ∑ j ∈ range (b+1), ...` as a natural number!
    have hsum_eq :
        2 * (∑ j ∈ Finset.range (b + 1),
          (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
            ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0))) =
        ((tauNum * Nat.choose h thr * Nat.choose h (b - thr) +
          if thr < hi then
            hypTailRecAux h (hi - thr) (thr + 1) (b - thr - 1)
              (Nat.choose h thr * (h - thr) / (thr + 1))
              (Nat.choose h (b - thr) * (b - thr) / (h - (b - thr) + 1)) 0
          else 0 : ℕ) : ℝ) := by
      -- First rewrite LHS sum over `j ∈ range (b+1)` to `j = thr` plus `j ∈ Ico (thr+1) (hi+1)`
      have hterm_zero : ∀ j ∈ Finset.range (b + 1), j > hi →
          (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
            ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0)) = 0 := by
        intro j hj hgt
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjh : h < j := by omega
        rw [Nat.choose_eq_zero_of_lt hjh]; simp
      have hsub_hi : Finset.range (hi + 1) ⊆ Finset.range (b + 1) :=
        Finset.range_mono (by omega)
      have htrunc :
          (∑ j ∈ Finset.range (b + 1),
            (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
              ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0))) =
          ∑ j ∈ Finset.range (hi + 1),
            (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
              ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0)) := by
        symm
        refine Finset.sum_subset hsub_hi fun j hj hnot => ?_
        have hgt : j > hi := by
          simp only [Finset.mem_range, not_lt] at hnot; omega
        exact hterm_zero j hj hgt
      rw [htrunc, Finset.mul_sum]
      -- Split `range (hi + 1)` into `{j < thr}`, `{thr}`, and `{thr < j ≤ hi}`
      have hmem_thr : thr ∈ Finset.range (hi + 1) := Finset.mem_range.mpr (by omega)
      have hsplit1 : Finset.range (hi + 1) =
          Finset.range thr ∪ ({thr} ∪ Finset.Ico (thr + 1) (hi + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
      have hdisj1 : Disjoint (Finset.range thr) ({thr} ∪ Finset.Ico (thr + 1) (hi + 1)) := by
        rw [Finset.disjoint_left]; intro j hj
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hj ⊢; omega
      have hdisj2 : Disjoint ({thr} : Finset ℕ) (Finset.Ico (thr + 1) (hi + 1)) := by
        rw [Finset.disjoint_left]; intro j hj
        simp only [Finset.mem_singleton, Finset.mem_Ico] at hj ⊢; omega
      rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      have hlow0 : (∑ j ∈ Finset.range thr, 2 * ((Nat.choose h j * Nat.choose h (b - j) : ℝ) *
          ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0)))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : j < thr := Finset.mem_range.mp hj
        have h1 : ¬ thr < j := by omega
        have h2 : j ≠ thr := by omega
        simp [h1, h2]
      rw [hlow0, zero_add, Finset.sum_singleton]
      have htie_simp : 2 * ((Nat.choose h thr * Nat.choose h (b - thr) : ℝ) *
          ((if thr < thr then (1 : ℝ) else 0) + (if thr = thr then (tauNum : ℝ) / 2 else 0))) =
          ((tauNum * Nat.choose h thr * Nat.choose h (b - thr) : ℕ) : ℝ) := by
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        push_cast; ring
      rw [htie_simp]
      push_cast
      congr 1
      by_cases hlt : thr < hi
      · simp only [hlt, ↓reduceIte]
        have hc1_1 : Nat.choose h thr * (h - thr) / (thr + 1) = Nat.choose h (thr + 1) := by
          have hmul := Nat.choose_succ_right_eq h thr
          have h1 : Nat.choose h thr * (h - thr) = Nat.choose h (thr + 1) * (thr + 1) := by
            simpa [Nat.mul_comm] using hmul.symm
          rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos thr)]
        have hr0_pos : 0 < b - thr := by omega
        have hc2_1 : Nat.choose h (b - thr) * (b - thr) / (h - (b - thr) + 1) =
            Nat.choose h (b - thr - 1) := by
          have hmul := Nat.choose_succ_right_eq h (b - thr - 1)
          have hadd : b - thr - 1 + 1 = b - thr := by omega
          have hsub : h - (b - thr) + 1 = h - (b - thr - 1) := by omega
          have hpos : 0 < h - (b - thr - 1) := by omega
          rw [hadd] at hmul
          rw [hsub, hmul, Nat.mul_div_cancel _ hpos]
        rw [hc1_1, hc2_1, hypTailRecAux_eq h (hi - thr) (thr + 1) (b - thr - 1) 0 (by omega) (by omega),
          zero_add]
        push_cast
        refine Finset.sum_bij (fun j _ => j - (thr + 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi_mem
          refine ⟨thr + 1 + i, ?_, by omega⟩
          simp only [Finset.mem_range, Finset.mem_Ico] at hi_mem ⊢; omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          have h1 : thr < j := by omega
          have h2 : j ≠ thr := by omega
          have h3 : thr + 1 + (j - (thr + 1)) = j := by omega
          have h4 : b - thr - 1 - (j - (thr + 1)) = b - j := by omega
          rw [h3, h4]
          simp only [h1, ↓reduceIte, h2, add_zero, mul_one]
          ring
      · simp only [hlt, ↓reduceIte]
        have hempty : Finset.Ico (thr + 1) (hi + 1) = ∅ := by
          ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty]
    rw [hmin_eq, hsum_eq]
    have hcast_min : ((Min.min (2 * Nat.choose (128 * m) b)
        (254 * (tauNum * Nat.choose h thr * Nat.choose h (b - thr) +
          if thr < hi then
            hypTailRecAux h (hi - thr) (thr + 1) (b - thr - 1)
              (Nat.choose h thr * (h - thr) / (thr + 1))
              (Nat.choose h (b - thr) * (b - thr) / (h - (b - thr) + 1)) 0
          else 0)) : ℕ) : ℝ) =
        Min.min (2 * (Nat.choose (128 * m) b : ℝ))
          (254 * ((tauNum * Nat.choose h thr * Nat.choose h (b - thr) +
            if thr < hi then
              hypTailRecAux h (hi - thr) (thr + 1) (b - thr - 1)
                (Nat.choose h thr * (h - thr) / (thr + 1))
                (Nat.choose h (b - thr) * (b - thr) / (h - (b - thr) + 1)) 0
            else 0 : ℕ) : ℝ)) := by
      rw [Nat.cast_min]; push_cast; rfl
    rw [hcast_min]

/-- Weighted homogeneous Horner evaluator: computes `∑ k, cs[k] * qn^k * rn^(cs.length - 1 - k)`. -/
def homogEvalAux (qn rn : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: cs, qPow, acc => homogEvalAux qn rn cs (qPow * qn) (acc * rn + c * qPow)

def homogEval (qn rn : ℕ) (cs : List ℕ) : ℕ :=
  homogEvalAux qn rn cs 1 0

private lemma homogEvalAux_eq (qn rn : ℕ) :
    ∀ (cs : List ℕ) (qPow acc : ℕ),
      homogEvalAux qn rn cs qPow acc =
        acc * rn ^ cs.length +
          qPow * ∑ k ∈ Finset.range cs.length, cs.getD k 0 * qn ^ k * rn ^ (cs.length - 1 - k)
  | [], _, acc => by simp [homogEvalAux]
  | c :: rest, qPow, acc => by
    unfold homogEvalAux
    rw [homogEvalAux_eq qn rn rest (qPow * qn) (acc * rn + c * qPow)]
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, Nat.sub_zero,
      Nat.add_sub_cancel]
    have hshift :
        ∑ x ∈ Finset.range rest.length,
          rest.getD x 0 * qn ^ (x + 1) * rn ^ (rest.length - (x + 1)) =
        qn * ∑ x ∈ Finset.range rest.length,
          rest.getD x 0 * qn ^ x * rn ^ (rest.length - 1 - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsub : rest.length - (x + 1) = rest.length - 1 - x := by omega
      rw [hsub, pow_succ]
      ring
    rw [hshift, pow_succ]
    ring

lemma homogEval_eq (qn rn : ℕ) (cs : List ℕ) :
    homogEval qn rn cs =
      ∑ k ∈ Finset.range cs.length, cs.getD k 0 * qn ^ k * rn ^ (cs.length - 1 - k) := by
  simpa [homogEval] using homogEvalAux_eq qn rn cs 1 0

lemma fBlk_eq_zero_of_lt {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {b : ℕ} (hb : b < 32 * m) :
    fBlk m τ b = 0 := by
  have _ := hτ
  unfold fBlk hypExp
  have hsum : (∑ j ∈ Finset.range (b + 1),
      ((Nat.choose (64 * m) j * Nat.choose (128 * m - 64 * m) (b - j) : ℕ) : ℝ) *
        ((if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ¬ 32 * m < j := by omega
    have h2 : j ≠ 32 * m := by omega
    simp [h1, h2]
  dsimp only
  rw [hsum, zero_div, mul_zero, min_eq_right zero_le_one]

/-- Exact upper bound on `binomExp (128 * m) (qn / 2^qBits) (fBlk m (tauNum / 2))` via `homogEval`. -/
theorem binomExp_fBlk_le_homogEval {m tauNum qBits qn : ℕ} {coeffs : List ℕ}
    (hvalid : FBlkCoeffsValid m tauNum coeffs) (hqn : qn < 2 ^ qBits) :
    binomExp (128 * m) ((qn : ℝ) / (2 : ℝ) ^ qBits) (fBlk m ((tauNum : ℝ) / 2)) ≤
      (qn : ℝ) ^ (32 * m) * (homogEval qn (2 ^ qBits - qn) coeffs : ℝ) /
        (2 * ((2 : ℝ) ^ qBits) ^ (128 * m)) := by
  set qd := 2 ^ qBits
  set rn := qd - qn
  set q : ℝ := (qn : ℝ) / (2 : ℝ) ^ qBits
  have hqdR : (qd : ℝ) = (2 : ℝ) ^ qBits := by dsimp only [qd]; push_cast; rfl
  have hqd_pos : (0 : ℝ) < (qd : ℝ) := by positivity
  have h1q : 1 - q = (rn : ℝ) / (qd : ℝ) := by
    dsimp only [q, rn]
    rw [← hqdR, Nat.cast_sub hqn.le]
    field_simp [hqd_pos.ne']
  have hlen : coeffs.length = 96 * m + 1 := hvalid.1
  have hrhs_eq :
      (qn : ℝ) ^ (32 * m) * (homogEval qn rn coeffs : ℝ) / (2 * ((2 : ℝ) ^ qBits) ^ (128 * m)) =
      ∑ k ∈ Finset.range (96 * m + 1),
        ((coeffs.getD k 0 : ℝ) / 2) * q ^ (32 * m + k) * (1 - q) ^ (128 * m - (32 * m + k)) := by
    rw [homogEval_eq, hlen]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 96 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub2 : 128 * m - (32 * m + k) = 96 * m - k := by omega
    have hpow_qd : ((2 : ℝ) ^ qBits) ^ (128 * m) = (qd : ℝ) ^ (32 * m + k) * (qd : ℝ) ^ (96 * m - k) := by
      rw [← hqdR, ← pow_add, show 32 * m + k + (96 * m - k) = 128 * m by omega]
    rw [hsub2, h1q, div_pow, pow_add, hpow_qd]
    rw [← hqdR, div_pow]
    have hne1 : (qd : ℝ) ^ (32 * m + k) ≠ 0 := (pow_pos hqd_pos _).ne'
    have hne2 : (qd : ℝ) ^ (96 * m - k) ≠ 0 := (pow_pos hqd_pos _).ne'
    field_simp [hne1, hne2]
  rw [hrhs_eq]
  unfold binomExp
  -- Split `range (128 * m + 1)` into `range (32 * m)` (zero terms) and `Ico (32 * m) (128 * m + 1)`
  have hsplit : Finset.range (128 * m + 1) =
      Finset.range (32 * m) ∪ Finset.Ico (32 * m) (128 * m + 1) := by
    ext b; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (32 * m)) (Finset.Ico (32 * m) (128 * m + 1)) := by
    rw [Finset.disjoint_left]; intro b hb
    simp only [Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow0 : (∑ b ∈ Finset.range (32 * m),
      binomPMF (128 * m) q b * fBlk m ((tauNum : ℝ) / 2) b) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [fBlk_eq_zero_of_lt (by positivity) (Finset.mem_range.mp hb), mul_zero]
  rw [hlow0, zero_add]
  have hbij : (∑ b ∈ Finset.Ico (32 * m) (128 * m + 1),
      binomPMF (128 * m) q b * fBlk m ((tauNum : ℝ) / 2) b) =
      ∑ k ∈ Finset.range (96 * m + 1),
        binomPMF (128 * m) q (32 * m + k) * fBlk m ((tauNum : ℝ) / 2) (32 * m + k) := by
    refine Finset.sum_bij (fun b _ => b - 32 * m) ?_ ?_ ?_ ?_
    · intro b hb; simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega
    · intro b₁ hb₁ b₂ hb₂ heq; simp only [Finset.mem_Ico] at hb₁ hb₂; omega
    · intro k hk
      refine ⟨32 * m + k, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      rw [show 32 * m + (b - 32 * m) = b by omega]
  rw [hbij]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ 96 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcf := hvalid.2 k hk_le
  unfold binomPMF
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have h1q_nn : 0 ≤ 1 - q := by rw [h1q]; positivity
  have hfac : (Nat.choose (128 * m) (32 * m + k) : ℝ) * fBlk m ((tauNum : ℝ) / 2) (32 * m + k) ≤
      (coeffs.getD k 0 : ℝ) / 2 := by linarith
  have hpow_nn : 0 ≤ q ^ (32 * m + k) * (1 - q) ^ (128 * m - (32 * m + k)) :=
    mul_nonneg (pow_nonneg hq_nn _) (pow_nonneg h1q_nn _)
  calc
    (Nat.choose (128 * m) (32 * m + k) : ℝ) * q ^ (32 * m + k) *
        (1 - q) ^ (128 * m - (32 * m + k)) * fBlk m ((tauNum : ℝ) / 2) (32 * m + k)
        = ((Nat.choose (128 * m) (32 * m + k) : ℝ) * fBlk m ((tauNum : ℝ) / 2) (32 * m + k)) *
            (q ^ (32 * m + k) * (1 - q) ^ (128 * m - (32 * m + k))) := by ring
    _ ≤ ((coeffs.getD k 0 : ℝ) / 2) * (q ^ (32 * m + k) * (1 - q) ^ (128 * m - (32 * m + k))) :=
          mul_le_mul_of_nonneg_right hfac hpow_nn
    _ = ((coeffs.getD k 0 : ℝ) / 2) * q ^ (32 * m + k) * (1 - q) ^ (128 * m - (32 * m + k)) := by ring

/-! ### Part 3: Pure-Kernel `certifyPsi` Combining Theorems 4.4 & 4.5 -/

/-- Upper bound for `c * x` given `I.mem x`. -/
def upperMulZ (c : ℤ) (I : DInt) : ℤ :=
  if 0 ≤ c then c * I.hi else c * I.lo

lemma upperMulZ_sound {c : ℤ} {I : DInt} {x : ℝ} (hI : I.mem x) :
    (c : ℝ) * x ≤ (upperMulZ c I : ℝ) / (2 : ℝ) ^ I.prec := by
  unfold upperMulZ
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have h1 := mul_le_mul_of_nonneg_left hI.2 hcR
    rw [Int.cast_mul, mul_div_assoc]
    exact h1
  · have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    have h1 := mul_le_mul_of_nonpos_left hI.1 hcR
    rw [Int.cast_mul, mul_div_assoc]
    exact h1

/-- Pure-kernel dyadic `Psi` certifier: returns `some logHi` (`logHi <= 0`) such that
`psiBound n n1 m t ht (tauNum / 2) T <= Real.exp (logHi / 2^prec)`. -/
def certifyPsi (prec n n1 m t : ℕ) (coeffs : List ℕ) (T qBits qn rStar : ℕ) : Option ℤ :=
  let Nb := 128 * m
  let qd := 2 ^ qBits
  if n ≤ t * Nb || T == 0 || n ≤ T || qn == 0 || qd ≤ qn || n1 < t then none
  else
    let Nout := n - t * Nb
    let rn := qd - qn
    if rStar == 0 || Nout ≤ rStar ||
       (Nout - rStar + 1) * qn < rStar * rn ||
       (rStar + 1) * rn < (Nout - rStar) * qn then none
    else
      let E := homogEval qn rn coeffs
      if E == 0 then none
      else
        let cN1 := fastChoose n1 t
        let lC := dLogNat prec cN1
        let lNout := dLogNat prec Nout
        let lR := dLogNat prec rStar
        let lNR := dLogNat prec (Nout - rStar)
        let lN := dLogNat prec n
        let lT := dLogNat prec T
        let lNT := dLogNat prec (n - T)
        let lQn := dLogNat prec qn
        let lRn := dLogNat prec rn
        let lE := dLogNat prec E
        let l2 := dLn2 prec
        let halfNum := lNout.hi - lR.lo - lNR.lo - lN.lo + lT.hi + lNT.hi
        let stirlHalf := cdiv halfNum 2
        let p2 := pow2Z prec
        let robRem := cdiv p2 (12 * (Nout : ℤ)) + cdiv p2 (12 * (T : ℤ)) +
          cdiv p2 (12 * ((n - T : ℕ) : ℤ))
        let klMain := (T : ℤ) * lT.hi + ((n - T : ℕ) : ℤ) * lNT.hi - (n : ℤ) * lN.lo
        let qnTerm := upperMulZ ((t * 32 * m : ℤ) - (T : ℤ)) lQn
        let rnTerm := -(((n - T : ℕ) : ℤ) * lRn.lo)
        let l2Term := upperMulZ ((Nout * qBits : ℤ) - (t : ℤ)) l2
        let eTerm := (t : ℤ) * lE.hi
        let raw := lC.hi + stirlHalf + robRem + klMain + qnTerm + rnTerm + l2Term + eTerm
        some (Min.min 0 raw)

/-- **Master Soundness Theorem for Pure-Kernel `Psi` Certification (Theorems 4.4 + 4.5):** -/
theorem certifyPsi_sound {prec n n1 m t tauNum T qBits qn rStar : ℕ}
    {ht : t * (128 * m) ≤ n} {coeffs : List ℕ} {logHi : ℤ}
    (hvalid : FBlkCoeffsValid m tauNum coeffs)
    (hcert : certifyPsi prec n n1 m t coeffs T qBits qn rStar = some logHi) :
    logHi ≤ 0 ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) T ≤ Real.exp ((logHi : ℝ) / (2 : ℝ) ^ prec) := by
  unfold certifyPsi at hcert
  dsimp only at hcert
  split_ifs at hcert with hbad1 hbad2 hbad3
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le, not_lt] at hbad1 hbad2 hbad3
  obtain ⟨⟨⟨⟨⟨ht_lt, hT0⟩, hTn⟩, hqn0⟩, hqn_lt⟩, ht_n1⟩ := hbad1
  obtain ⟨⟨⟨hr0, hr_lt⟩, hmodeL⟩, hmodeR⟩ := hbad2
  have hT_pos : 0 < T := Nat.pos_of_ne_zero hT0
  have hqn_pos : 0 < qn := Nat.pos_of_ne_zero hqn0
  have hr_pos : 0 < rStar := Nat.pos_of_ne_zero hr0
  have hE_pos : 0 < homogEval qn (2 ^ qBits - qn) coeffs := Nat.pos_of_ne_zero hbad3
  simp only [Option.some.injEq] at hcert
  subst hcert
  refine ⟨min_le_left 0 _, ?_⟩
  set Nb := 128 * m
  set Nout := n - t * Nb
  set qd := 2 ^ qBits
  set rn := qd - qn
  set E := homogEval qn rn coeffs
  set S : ℝ := (2 : ℝ) ^ prec
  have hS : 0 < S := pow2R_pos prec
  set cN1 := fastChoose n1 t
  set lC := dLogNat prec cN1
  set lNout := dLogNat prec Nout
  set lR := dLogNat prec rStar
  set lNR := dLogNat prec (Nout - rStar)
  set lN := dLogNat prec n
  set lT := dLogNat prec T
  set lNT := dLogNat prec (n - T)
  set lQn := dLogNat prec qn
  set lRn := dLogNat prec rn
  set lE := dLogNat prec E
  set l2 := dLn2 prec
  set halfNum := lNout.hi - lR.lo - lNR.lo - lN.lo + lT.hi + lNT.hi
  set stirlHalf := cdiv halfNum 2
  set p2 := pow2Z prec
  set robRem := cdiv p2 (12 * (Nout : ℤ)) + cdiv p2 (12 * (T : ℤ)) +
    cdiv p2 (12 * ((n - T : ℕ) : ℤ))
  set klMain := (T : ℤ) * lT.hi + ((n - T : ℕ) : ℤ) * lNT.hi - (n : ℤ) * lN.lo
  set qnTerm := upperMulZ ((t * 32 * m : ℤ) - (T : ℤ)) lQn
  set rnTerm := -(((n - T : ℕ) : ℤ) * lRn.lo)
  set l2Term := upperMulZ ((Nout * qBits : ℤ) - (t : ℤ)) l2
  set eTerm := (t : ℤ) * lE.hi
  set raw := lC.hi + stirlHalf + robRem + klMain + qnTerm + rnTerm + l2Term + eTerm
  by_cases hraw : 0 ≤ raw
  · rw [min_eq_left hraw]
    simp only [Int.cast_zero, zero_div, Real.exp_zero]
    exact min_le_left 1 _
  · have hraw_lt : raw ≤ 0 := by omega
    rw [min_eq_right hraw_lt]
    -- Apply Theorem 4.4 and Theorem 4.5!
    set q : ℝ := (qn : ℝ) / (qd : ℝ)
    have hqd_pos : (0 : ℝ) < (qd : ℝ) := by positivity
    have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hqn_pos) hqd_pos
    have hq1 : q < 1 := (div_lt_one hqd_pos).mpr (by exact_mod_cast hqn_lt)
    have h1q : 1 - q = (rn : ℝ) / (qd : ℝ) := by
      dsimp only [q, rn]
      rw [Nat.cast_sub hqn_lt.le]
      field_simp [hqd_pos.ne']
    have h1q_pos : 0 < 1 - q := by linarith
    have hmode : ∀ r ≤ Nout, binomPMF Nout q r ≤ binomPMF Nout q rStar := by
      refine binom_mode_max hq0 hq1 hr_lt.le ?_ ?_
      · rw [h1q]
        dsimp only [q]
        rw [← mul_div_assoc, ← mul_div_assoc, ge_iff_le, div_le_div_iff_of_pos_right hqd_pos]
        exact_mod_cast hmodeL
      · rw [h1q]
        dsimp only [q]
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hqd_pos]
        exact_mod_cast hmodeR
    have ht44 := psiBlockExp_le_saddlepoint_pmax ht (by positivity : (0 : ℝ) ≤ (tauNum : ℝ) / 2)
      hTn.le hq0 hq1 hmode
    have hq_eq : q = (qn : ℝ) / (2 : ℝ) ^ qBits := by
      dsimp only [q, qd]; push_cast; rfl
    have heb : binomExp Nb q (fBlk m ((tauNum : ℝ) / 2)) ≤
        (qn : ℝ) ^ (32 * m) * (E : ℝ) / (2 * ((2 : ℝ) ^ qBits) ^ Nb) := by
      rw [hq_eq]
      exact binomExp_fBlk_le_homogEval hvalid hqn_lt
    set ebUp : ℝ := (qn : ℝ) ^ (32 * m) * (E : ℝ) / (2 * ((2 : ℝ) ^ qBits) ^ Nb)
    have hebUp_pos : 0 < ebUp := by
      dsimp only [ebUp]
      have h1 : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr hqn_pos
      have h2 : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE_pos
      positivity
    have heb_nn : 0 ≤ binomExp Nb q (fBlk m ((tauNum : ℝ) / 2)) := by
      unfold binomExp binomPMF
      refine Finset.sum_nonneg fun b _ => mul_nonneg ?_ (fBlk_nonneg (by positivity) b)
      positivity
    have hch_pos : (0 : ℝ) < (Nat.choose n1 t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht_n1)
    have hpmf1_pos : 0 < binomPMF Nout q rStar := by
      unfold binomPMF; have := Nat.choose_pos hr_lt.le; positivity
    have hpmf2_pos : 0 < binomPMF n q T := by
      unfold binomPMF; have := Nat.choose_pos hTn.le; positivity
    have hprod_pos : 0 < (Nat.choose n1 t : ℝ) * (binomPMF Nout q rStar / binomPMF n q T) * ebUp ^ t :=
      mul_pos (mul_pos hch_pos (div_pos hpmf1_pos hpmf2_pos)) (pow_pos hebUp_pos t)
    have hpsi_le : psiBound n n1 m t ht ((tauNum : ℝ) / 2) T ≤
        (Nat.choose n1 t : ℝ) * (binomPMF Nout q rStar / binomPMF n q T) * ebUp ^ t := by
      refine (min_le_right 1 _).trans ?_
      have hpow_le : (binomExp Nb q (fBlk m ((tauNum : ℝ) / 2))) ^ t ≤ ebUp ^ t :=
        pow_le_pow_left₀ heb_nn heb t
      have hmul1 : (binomPMF Nout q rStar / binomPMF n q T) *
          (binomExp Nb q (fBlk m ((tauNum : ℝ) / 2))) ^ t ≤
          (binomPMF Nout q rStar / binomPMF n q T) * ebUp ^ t :=
        mul_le_mul_of_nonneg_left hpow_le (div_pos hpmf1_pos hpmf2_pos).le
      have h2 := mul_le_mul_of_nonneg_left (ht44.trans hmul1) hch_pos.le
      linarith
    refine hpsi_le.trans ?_
    rw [← Real.exp_log hprod_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (mul_pos hch_pos (div_pos hpmf1_pos hpmf2_pos)).ne' (pow_pos hebUp_pos t).ne',
      Real.log_mul hch_pos.ne' (div_pos hpmf1_pos hpmf2_pos).ne', Real.log_pow]
    -- Apply Theorem 4.5 (`robbins_binom_ratio_le`)!
    have ht45 := robbins_binom_ratio_le hr_pos hr_lt hT_pos hTn hq0 hq1
    -- Expand `log ebUp` and the KL terms in `ht45`
    have hNout_pos : 0 < Nout := by omega
    have hNR_pos : 0 < Nout - rStar := by omega
    have hn_pos : 0 < n := by omega
    have hNT_pos : 0 < n - T := by omega
    have hrn_pos : 0 < rn := by omega
    have hlog_qd : Real.log (qd : ℝ) = (qBits : ℝ) * Real.log 2 := by
      have : (qd : ℝ) = (2 : ℝ) ^ qBits := by dsimp only [qd]; push_cast; rfl
      rw [this, Real.log_pow]
    have hlog_q : Real.log q = Real.log (qn : ℝ) - (qBits : ℝ) * Real.log 2 := by
      dsimp only [q]
      rw [Real.log_div (Nat.cast_pos.mpr hqn_pos).ne' hqd_pos.ne', hlog_qd]
    have hlog_1q : Real.log (1 - q) = Real.log (rn : ℝ) - (qBits : ℝ) * Real.log 2 := by
      rw [h1q, Real.log_div (Nat.cast_pos.mpr hrn_pos).ne' hqd_pos.ne', hlog_qd]
    have hlog_ebUp : Real.log ebUp =
        ((32 * m : ℕ) : ℝ) * Real.log (qn : ℝ) + Real.log (E : ℝ) -
          (1 + (Nb : ℝ) * (qBits : ℝ)) * Real.log 2 := by
      dsimp only [ebUp]
      have h1 : (0 : ℝ) < (qn : ℝ) ^ (32 * m) := pow_pos (Nat.cast_pos.mpr hqn_pos) _
      have h2 : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE_pos
      have h3 : (0 : ℝ) < ((2 : ℝ) ^ qBits) ^ Nb := pow_pos (pow2R_pos qBits) Nb
      rw [Real.log_div (mul_pos h1 h2).ne' (mul_pos (by norm_num : (0 : ℝ) < 2) h3).ne',
        Real.log_mul h1.ne' h2.ne', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h3.ne',
        Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    have hkl_exp :
        (T : ℝ) * Real.log ((T : ℝ) / ((n : ℝ) * q)) +
        ((n - T : ℕ) : ℝ) * Real.log (((n - T : ℕ) : ℝ) / ((n : ℝ) * (1 - q))) =
        (T : ℝ) * Real.log (T : ℝ) + ((n - T : ℕ) : ℝ) * Real.log ((n - T : ℕ) : ℝ) -
          (n : ℝ) * Real.log (n : ℝ) - (T : ℝ) * Real.log (qn : ℝ) -
          ((n - T : ℕ) : ℝ) * Real.log (rn : ℝ) + (n : ℝ) * (qBits : ℝ) * Real.log 2 := by
      have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hNTR : (0 : ℝ) < ((n - T : ℕ) : ℝ) := Nat.cast_pos.mpr hNT_pos
      rw [Real.log_div hTR.ne' (mul_pos hnR hq0).ne', Real.log_mul hnR.ne' hq0.ne',
        Real.log_div hNTR.ne' (mul_pos hnR h1q_pos).ne', Real.log_mul hnR.ne' h1q_pos.ne',
        hlog_q, hlog_1q]
      have hsumT : (T : ℝ) + ((n - T : ℕ) : ℝ) = (n : ℝ) := by
        rw [Nat.cast_sub hTn.le]; ring
      have h1 : (T : ℝ) * Real.log (n : ℝ) + ((n - T : ℕ) : ℝ) * Real.log (n : ℝ) =
          (n : ℝ) * Real.log (n : ℝ) := by rw [← add_mul, hsumT]
      have h2 : (T : ℝ) * ((qBits : ℝ) * Real.log 2) + ((n - T : ℕ) : ℝ) * ((qBits : ℝ) * Real.log 2) =
          (n : ℝ) * (qBits : ℝ) * Real.log 2 := by rw [← add_mul, hsumT]; ring
      linarith
    -- Now collect interval bounds for every single term!
    have hC_mem : lC.mem (Real.log (Nat.choose n1 t : ℝ)) := by
      have h := dLogNat_mem prec (Nat.choose_pos ht_n1)
      simpa [lC, cN1, fastChoose_eq] using h
    have hNout_mem := dLogNat_mem prec hNout_pos
    have hR_mem := dLogNat_mem prec hr_pos
    have hNR_mem := dLogNat_mem prec hNR_pos
    have hN_mem := dLogNat_mem prec hn_pos
    have hT_mem := dLogNat_mem prec hT_pos
    have hNT_mem := dLogNat_mem prec hNT_pos
    have hQn_mem := dLogNat_mem prec hqn_pos
    have hRn_mem := dLogNat_mem prec hrn_pos
    have hE_mem := dLogNat_mem prec hE_pos
    have h2_mem := dLn2_mem prec
    have hbC : Real.log (Nat.choose n1 t : ℝ) ≤ (lC.hi : ℝ) / S := by
      simpa [DInt.mem, lC] using hC_mem.2
    have hbHalf : (Real.log (Nout : ℝ) - Real.log (rStar : ℝ) - Real.log ((Nout - rStar : ℕ) : ℝ) -
        Real.log (n : ℝ) + Real.log (T : ℝ) + Real.log ((n - T : ℕ) : ℝ)) / 2 ≤
        (stirlHalf : ℝ) / S := by
      have h1 : Real.log (Nout : ℝ) ≤ (lNout.hi : ℝ) / S := by simpa [DInt.mem, lNout] using hNout_mem.2
      have h2 : (lR.lo : ℝ) / S ≤ Real.log (rStar : ℝ) := by simpa [DInt.mem, lR] using hR_mem.1
      have h3 : (lNR.lo : ℝ) / S ≤ Real.log ((Nout - rStar : ℕ) : ℝ) := by simpa [DInt.mem, lNR] using hNR_mem.1
      have h4 : (lN.lo : ℝ) / S ≤ Real.log (n : ℝ) := by simpa [DInt.mem, lN] using hN_mem.1
      have h5 : Real.log (T : ℝ) ≤ (lT.hi : ℝ) / S := by simpa [DInt.mem, lT] using hT_mem.2
      have h6 : Real.log ((n - T : ℕ) : ℝ) ≤ (lNT.hi : ℝ) / S := by simpa [DInt.mem, lNT] using hNT_mem.2
      have hcd := real_le_cdiv (a := halfNum) (by norm_num : (0 : ℤ) < 2)
      have hnum : (halfNum : ℝ) / S = (lNout.hi : ℝ) / S - (lR.lo : ℝ) / S - (lNR.lo : ℝ) / S -
          (lN.lo : ℝ) / S + (lT.hi : ℝ) / S + (lNT.hi : ℝ) / S := by
        dsimp only [halfNum]; push_cast; ring
      have hdiv2 : ((halfNum : ℝ) / 2) / S ≤ (stirlHalf : ℝ) / S := by
        have hcd' : (halfNum : ℝ) / (2 : ℝ) ≤ (stirlHalf : ℝ) := by simpa [stirlHalf] using hcd
        exact div_le_div_of_nonneg_right hcd' hS.le
      have hrew : (halfNum : ℝ) / S / 2 = (halfNum : ℝ) / 2 / S := by ring
      linarith
    have hbRob : 1 / (12 * (Nout : ℝ)) + 1 / (12 * (T : ℝ)) + 1 / (12 * ((n - T : ℕ) : ℝ)) ≤
        (robRem : ℝ) / S := by
      have hrob1 : ∀ (k : ℕ), 0 < k →
          1 / (12 * (k : ℝ)) ≤ ((cdiv p2 (12 * (k : ℤ)) : ℤ) : ℝ) / S := by
        intro k hk
        have hdZ : (0 : ℤ) < 12 * (k : ℤ) := by positivity
        have hcd := real_le_cdiv (a := p2) hdZ
        have heq : 1 / (12 * (k : ℝ)) = ((p2 : ℝ) / ((12 * (k : ℤ) : ℤ) : ℝ)) / S := by
          dsimp only [p2, S]; rw [pow2Z_eq_pow]; push_cast
          have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
          field_simp [hS.ne', hkR]
        rw [heq]
        exact div_le_div_of_nonneg_right hcd hS.le
      have hr1 := hrob1 Nout hNout_pos
      have hr2 := hrob1 T hT_pos
      have hr3 := hrob1 (n - T) hNT_pos
      have hsumR : (robRem : ℝ) / S =
          ((cdiv p2 (12 * (Nout : ℤ)) : ℤ) : ℝ) / S +
          ((cdiv p2 (12 * (T : ℤ)) : ℤ) : ℝ) / S +
          ((cdiv p2 (12 * ((n - T : ℕ) : ℤ)) : ℤ) : ℝ) / S := by
        dsimp only [robRem]; push_cast; ring
      linarith
    have hbKl : (T : ℝ) * Real.log (T : ℝ) + ((n - T : ℕ) : ℝ) * Real.log ((n - T : ℕ) : ℝ) -
        (n : ℝ) * Real.log (n : ℝ) ≤ (klMain : ℝ) / S := by
      have h1 : Real.log (T : ℝ) ≤ (lT.hi : ℝ) / S := by simpa [DInt.mem, lT] using hT_mem.2
      have h2 : Real.log ((n - T : ℕ) : ℝ) ≤ (lNT.hi : ℝ) / S := by simpa [DInt.mem, lNT] using hNT_mem.2
      have h3 : (lN.lo : ℝ) / S ≤ Real.log (n : ℝ) := by simpa [DInt.mem, lN] using hN_mem.1
      have hm1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T)
      have hm2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (n - T))
      have hm3 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
      have hrew : (klMain : ℝ) / S =
          (T : ℝ) * ((lT.hi : ℝ) / S) + ((n - T : ℕ) : ℝ) * ((lNT.hi : ℝ) / S) -
          (n : ℝ) * ((lN.lo : ℝ) / S) := by dsimp only [klMain]; push_cast; ring
      linarith
    have hbQn : ((((t * 32 * m : ℤ) - (T : ℤ) : ℤ) : ℝ)) * Real.log (qn : ℝ) ≤ (qnTerm : ℝ) / S := by
      simpa [qnTerm, lQn] using upperMulZ_sound (c := (t * 32 * m : ℤ) - (T : ℤ)) hQn_mem
    have hbRn : -(((n - T : ℕ) : ℝ) * Real.log (rn : ℝ)) ≤ (rnTerm : ℝ) / S := by
      have h1 : (lRn.lo : ℝ) / S ≤ Real.log (rn : ℝ) := by simpa [DInt.mem, lRn] using hRn_mem.1
      have hm1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n - T))
      have hrew : (rnTerm : ℝ) / S = -(((n - T : ℕ) : ℝ) * ((lRn.lo : ℝ) / S)) := by
        dsimp only [rnTerm]; push_cast; ring
      linarith
    have hbL2 : ((((Nout * qBits : ℤ) - (t : ℤ) : ℤ) : ℝ)) * Real.log 2 ≤ (l2Term : ℝ) / S := by
      simpa [l2Term, l2] using upperMulZ_sound (c := (Nout * qBits : ℤ) - (t : ℤ)) h2_mem
    have hbE : (t : ℝ) * Real.log (E : ℝ) ≤ (eTerm : ℝ) / S := by
      have h1 : Real.log (E : ℝ) ≤ (lE.hi : ℝ) / S := by simpa [DInt.mem, lE] using hE_mem.2
      have hm1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg t)
      have hrew : (eTerm : ℝ) / S = (t : ℝ) * ((lE.hi : ℝ) / S) := by
        dsimp only [eTerm]; push_cast; ring
      linarith
    have hraw_eq : (raw : ℝ) / S =
        (lC.hi : ℝ) / S + (stirlHalf : ℝ) / S + (robRem : ℝ) / S + (klMain : ℝ) / S +
        (qnTerm : ℝ) / S + (rnTerm : ℝ) / S + (l2Term : ℝ) / S + (eTerm : ℝ) / S := by
      dsimp only [raw]; push_cast; ring
    have hNout_cast : (Nout : ℝ) = (n : ℝ) - (t : ℝ) * (Nb : ℝ) := by
      dsimp only [Nout]; rw [Nat.cast_sub ht_lt.le, Nat.cast_mul]
    have hcoeff_qn : ((((t * 32 * m : ℤ) - (T : ℤ) : ℤ) : ℝ)) =
        (t : ℝ) * ((32 * m : ℕ) : ℝ) - (T : ℝ) := by push_cast; ring
    have hcoeff_l2 : ((((Nout * qBits : ℤ) - (t : ℤ) : ℤ) : ℝ)) =
        (n : ℝ) * (qBits : ℝ) - (t : ℝ) * (1 + (Nb : ℝ) * (qBits : ℝ)) := by
      push_cast; rw [hNout_cast]; ring
    rw [hcoeff_qn] at hbQn
    rw [hcoeff_l2] at hbL2
    rw [hlog_ebUp, hraw_eq]
    linarith [ht45, hkl_exp]

/-! ### Part 4: Step 4.4 Bucketed Abel Summation & Master Pure-Kernel Certification -/

/-- Exact tail probability decomposition for `snWalkTailProb`. -/
lemma snWalkTailProb_eq_sum_weightProb {n w we s a : ℕ} :
    snWalkTailProb n w we s a =
      ∑ T ∈ Finset.Ico a (n + 1), snWalkWeightProb n w we s T := by
  unfold snWalkTailProb
  rw [snWalkExp_eq_weight_decomp]
  have hterm : ∀ T ∈ Finset.range (n + 1),
      snWalkWeightProb n w we s T *
        unifSphereExp n T (fun z => if a ≤ hammingWeight z then (1 : ℝ) else 0) =
      if a ≤ T then snWalkWeightProb n w we s T else 0 := by
    intro T hT
    have hTle : T ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
    have hunif : unifSphereExp n T (fun z => if a ≤ hammingWeight z then (1 : ℝ) else 0) =
        if a ≤ T then 1 else 0 := by
      unfold unifSphereExp
      have hconst : ∀ z ∈ weightSphere n T,
          (if a ≤ hammingWeight z then (1 : ℝ) else 0) = if a ≤ T then 1 else 0 := fun z hz => by
        rw [(Finset.mem_filter.mp hz).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, weightSphere_card, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (Nat.choose n T : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hTle)
      exact mul_div_cancel_left₀ _ hpos.ne'
    rw [hunif]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- Real-valued Abel summation accumulator over a bucket list. -/
noncomputable def abelEvalReal (prev p : ℝ) : List (ℕ × ℝ × ℝ) → ℝ
  | [] => (1 - prev) * p
  | (_, pNext, psiCur) :: rest => (psiCur - prev) * p + abelEvalReal psiCur pNext rest

/-- **Step 4.4 Recursive Bucketed Abel Summation Lemma:**
Given breakpoints `aCur ≤ a_1 ≤ ... ≤ a_M ≤ n + 1`, nonnegative weights `wProb`,
monotone upper bounds `psiPrev ≤ psi_0 ≤ ... ≤ psi_{M-1} ≤ 1` with `psi T ≤ psi_k` on `[a_k, a_{k+1})`,
and tail upper bounds `p_k ≥ ∑_{T ≥ a_k} wProb T`:
```
∑_{T ∈ Ico aCur (n+1)} wProb T * (psi T - psiPrev) ≤ abelEvalReal psiPrev pCur bs
```
Notice EVERY difference `psi_k - psi_{k-1} ≥ 0`, so we ONLY need upper bounds on `tailProb`! -/
theorem sum_ico_abel_le {n : ℕ} {wProb psi : ℕ → ℝ}
    (hw : ∀ T, 0 ≤ wProb T) (hpsi1 : ∀ T ≤ n, psi T ≤ 1) :
    ∀ (bs : List (ℕ × ℝ × ℝ)) (aCur : ℕ) (pCur psiPrev : ℝ),
      aCur ≤ n + 1 →
      (∑ T ∈ Finset.Ico aCur (n + 1), wProb T) ≤ pCur →
      psiPrev ≤ 1 →
      (∀ (aNext : ℕ) (pNext psiCur : ℝ) (rest : List (ℕ × ℝ × ℝ)),
        bs = (aNext, pNext, psiCur) :: rest →
          aCur ≤ aNext ∧ aNext ≤ n + 1 ∧ psiPrev ≤ psiCur ∧ psiCur ≤ 1 ∧
          (∀ T, aCur ≤ T → T < aNext → psi T ≤ psiCur) ∧
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T) ≤ pNext) →
      (∀ i (hi : i + 1 < bs.length),
        let b1 := bs[i]'(by omega)
        let b2 := bs[i + 1]'hi
        b1.1 ≤ b2.1 ∧ b2.1 ≤ n + 1 ∧ b1.2.2 ≤ b2.2.2 ∧ b2.2.2 ≤ 1 ∧
        (∀ T, b1.1 ≤ T → T < b2.1 → psi T ≤ b2.2.2) ∧
        (∑ T ∈ Finset.Ico b2.1 (n + 1), wProb T) ≤ b2.2.1) →
      ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (psi T - psiPrev) ≤
        abelEvalReal psiPrev pCur bs
  | [], aCur, pCur, psiPrev, _, hpCur, hprev1, _, _ => by
    unfold abelEvalReal
    calc
      ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (psi T - psiPrev)
          ≤ ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (1 - psiPrev) := by
            refine Finset.sum_le_sum fun T hT =>
              mul_le_mul_of_nonneg_left (by linarith [hpsi1 T (by have := (Finset.mem_Ico.mp hT).2; omega)]) (hw T)
      _ = (1 - psiPrev) * ∑ T ∈ Finset.Ico aCur (n + 1), wProb T := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ (1 - psiPrev) * pCur := mul_le_mul_of_nonneg_left hpCur (by linarith)
  | (aNext, pNext, psiCur) :: rest, aCur, pCur, psiPrev, _, hpCur, _, hhead, hchain => by
    obtain ⟨hca, han, hpc, hc1, hpsi_seg, hpNext⟩ := hhead aNext pNext psiCur rest rfl
    have hsplit : Finset.Ico aCur (n + 1) =
        Finset.Ico aCur aNext ∪ Finset.Ico aNext (n + 1) := by
      ext T; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico aCur aNext) (Finset.Ico aNext (n + 1)) := by
      rw [Finset.disjoint_left]; intro T hT
      simp only [Finset.mem_Ico] at hT ⊢; omega
    have hstep1 :
        ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (psi T - psiPrev) ≤
          (psiCur - psiPrev) * pCur +
            ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - psiCur) := by
      rw [hsplit, Finset.sum_union hdisj]
      have hleft : ∑ T ∈ Finset.Ico aCur aNext, wProb T * (psi T - psiPrev) ≤
          ∑ T ∈ Finset.Ico aCur aNext, wProb T * (psiCur - psiPrev) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTi := Finset.mem_Ico.mp hT
        exact mul_le_mul_of_nonneg_left (by linarith [hpsi_seg T hTi.1 hTi.2]) (hw T)
      have hright : ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - psiPrev) =
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psiCur - psiPrev)) +
          ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - psiCur) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => by ring
      have hcomb :
          (∑ T ∈ Finset.Ico aCur aNext, wProb T * (psiCur - psiPrev)) +
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psiCur - psiPrev)) =
          (psiCur - psiPrev) * ∑ T ∈ Finset.Ico aCur (n + 1), wProb T := by
        rw [← Finset.sum_union hdisj, ← hsplit, ← Finset.sum_mul, mul_comm]
      have htail_le : (psiCur - psiPrev) * (∑ T ∈ Finset.Ico aCur (n + 1), wProb T) ≤
          (psiCur - psiPrev) * pCur :=
        mul_le_mul_of_nonneg_left hpCur (by linarith)
      linarith
    have hih := sum_ico_abel_le hw hpsi1 rest aNext pNext psiCur han hpNext hc1
      (by
        intro a2 p2 psi2 rest2 hrest
        subst hrest
        exact hchain 0 (by simp))
      (by
        intro i hi
        exact hchain (i + 1) (by simp only [List.length_cons]; omega))
    unfold abelEvalReal
    linarith

/-- A single bucket certification specification:
- `aNext`: upper threshold of this bucket (`[aCur, aNext)`), so `psi` is certified at `aNext - 1`,
  and the Hoeffding-Ehrenfest tail is certified at `aNext`!
- `thS, usRev`: Hoeffding-Ehrenfest certificate parameters for `Pr[wt(Z) >= aNext]`.
- `qBits, qn, rStar`: Robbins-tilt saddlepoint parameters for `psiBound ... (aNext - 1)`. -/
structure BucketSpec where
  aNext : ℕ
  thS : ℤ
  usRev : List ℤ
  qBits : ℕ
  qn : ℕ
  rStar : ℕ

/-- Pure-kernel certified bucket result: `(aNext, pNextDyad, psiCurDyad)`. -/
def certOneBucket (prec n n1 m t w we steps : ℕ) (coeffs : List ℕ) (b : BucketSpec) :
    Option (ℕ × DyadQ × DyadQ) :=
  if b.aNext == 0 || n < b.aNext || b.usRev.length != steps then none
  else
    match certifyHeTail prec n w we b.aNext b.thS b.usRev,
          certifyPsi prec n n1 m t coeffs (b.aNext - 1) b.qBits b.qn b.rStar with
    | some heLog, some psiLog =>
      some (b.aNext, dyadRoundUp 80 (dExpUpperDyad prec heLog),
        dyadRoundUp 80 (dExpUpperDyad prec psiLog))
    | _, _ => none

/-- Pure-kernel Abel accumulator over a list of certified buckets.
Checks `aCur ≤ aNext ≤ n`, `psiPrev ≤ psiCur ≤ 1`, and returns the exact `DyadQ` upper bound! -/
def abelEvalDyad (n : ℕ) : ℕ → DyadQ → DyadQ → List (ℕ × DyadQ × DyadQ) → Option DyadQ
  | _, pCur, psiPrev, [] =>
    if dyadLe psiPrev dyadOne then
      some (dyadMul (dyadSub dyadOne psiPrev) pCur)
    else none
  | aCur, pCur, psiPrev, (aNext, pNext, psiCur) :: rest =>
    if aCur ≤ aNext && aNext ≤ n + 1 && dyadLe psiPrev psiCur && dyadLe psiCur dyadOne then
      match abelEvalDyad n aNext pNext psiCur rest with
      | none => none
      | some tailAcc =>
        some (dyadAdd (dyadMul (dyadSub psiCur psiPrev) pCur) tailAcc)
    else none

/-- Soundness of `abelEvalDyad`: connects `DyadQ` Abel sum directly to `sum_ico_abel_le`! -/
theorem abelEvalDyad_sound {n : ℕ} {wProb psi : ℕ → ℝ}
    (hw : ∀ T, 0 ≤ wProb T) (hpsi_mono : ∀ {T₁ T₂ : ℕ}, T₁ ≤ T₂ → T₂ ≤ n → psi T₁ ≤ psi T₂)
    (hpsi1 : ∀ T ≤ n, psi T ≤ 1) :
    ∀ (cbs : List (ℕ × DyadQ × DyadQ)) (aCur : ℕ) (pCur psiPrev res : DyadQ),
      aCur ≤ n + 1 →
      (∑ T ∈ Finset.Ico aCur (n + 1), wProb T) ≤ dyadEval pCur →
      (∀ c ∈ cbs, 0 < c.1 ∧ c.1 ≤ n + 1 ∧
        (∑ T ∈ Finset.Ico c.1 (n + 1), wProb T) ≤ dyadEval c.2.1 ∧
        psi (c.1 - 1) ≤ dyadEval c.2.2) →
      abelEvalDyad n aCur pCur psiPrev cbs = some res →
      ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (psi T - dyadEval psiPrev) ≤ dyadEval res
  | [], aCur, pCur, psiPrev, res, _, hpCur, _, heval => by
    unfold abelEvalDyad at heval
    split_ifs at heval with hle
    simp only [Option.some.injEq] at heval
    subst heval
    have hprev1 : dyadEval psiPrev ≤ 1 := by simpa using dyadLe_sound hle
    have h1 := sum_ico_abel_le hw hpsi1 [] aCur (dyadEval pCur) (dyadEval psiPrev) (by omega)
      hpCur hprev1 (by intro _ _ _ _ hc; cases hc) (by intro _ hi; simp at hi)
    unfold abelEvalReal at h1
    rw [dyadEval_mul, dyadEval_sub hle, dyadEval_one]
    exact h1
  | (aNext, pNext, psiCur) :: rest, aCur, pCur, psiPrev, res, _, hpCur, hcerts, heval => by
    unfold abelEvalDyad at heval
    split_ifs at heval with hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hca, han⟩, hpc⟩, hc1⟩ := hchk
    cases hrec : abelEvalDyad n aNext pNext psiCur rest with
    | none => simp [hrec] at heval
    | some tailAcc =>
      simp only [hrec, Option.some.injEq] at heval
      subst heval
      obtain ⟨haNext_pos, _, hpNext, hpsi_top⟩ := hcerts (aNext, pNext, psiCur) (by simp)
      have hih := abelEvalDyad_sound hw hpsi_mono hpsi1 rest aNext pNext psiCur tailAcc han hpNext
        (fun c hc => hcerts c (List.mem_cons_of_mem _ hc)) hrec
      have hsplit : Finset.Ico aCur (n + 1) =
          Finset.Ico aCur aNext ∪ Finset.Ico aNext (n + 1) := by
        ext T; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico aCur aNext) (Finset.Ico aNext (n + 1)) := by
        rw [Finset.disjoint_left]; intro T hT
        simp only [Finset.mem_Ico] at hT ⊢; omega
      have hleft : ∑ T ∈ Finset.Ico aCur aNext, wProb T * (psi T - dyadEval psiPrev) ≤
          ∑ T ∈ Finset.Ico aCur aNext, wProb T * (dyadEval psiCur - dyadEval psiPrev) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTi := Finset.mem_Ico.mp hT
        have hle1 : psi T ≤ psi (aNext - 1) := hpsi_mono (by omega) (by omega)
        exact mul_le_mul_of_nonneg_left (by linarith [hle1.trans hpsi_top]) (hw T)
      have hright : ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - dyadEval psiPrev) =
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (dyadEval psiCur - dyadEval psiPrev)) +
          ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - dyadEval psiCur) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => by ring
      have hcomb :
          (∑ T ∈ Finset.Ico aCur aNext, wProb T * (dyadEval psiCur - dyadEval psiPrev)) +
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (dyadEval psiCur - dyadEval psiPrev)) =
          (dyadEval psiCur - dyadEval psiPrev) * ∑ T ∈ Finset.Ico aCur (n + 1), wProb T := by
        rw [← Finset.sum_union hdisj, ← hsplit, ← Finset.sum_mul, mul_comm]
      have hdiff_nn : 0 ≤ dyadEval psiCur - dyadEval psiPrev := sub_nonneg.mpr (dyadLe_sound hpc)
      have htail_le : (dyadEval psiCur - dyadEval psiPrev) * (∑ T ∈ Finset.Ico aCur (n + 1), wProb T) ≤
          (dyadEval psiCur - dyadEval psiPrev) * dyadEval pCur :=
        mul_le_mul_of_nonneg_left hpCur hdiff_nn
      rw [dyadEval_add, dyadEval_mul, dyadEval_sub hpc, hsplit, Finset.sum_union hdisj]
      linarith

/-- Soundness of `certOneBucket`: converts a single certified bucket into the exact hypothesis
required by `abelEvalDyad_sound`! -/
theorem certOneBucket_sound {prec n n1 m t w we steps tauNum : ℕ}
    {ht : t * (128 * m) ≤ n} {coeffs : List ℕ} {b : BucketSpec} {c : ℕ × DyadQ × DyadQ}
    (hvalid : FBlkCoeffsValid m tauNum coeffs)
    (hcert : certOneBucket prec n n1 m t w we steps coeffs b = some c) :
    0 < c.1 ∧ c.1 ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico c.1 (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval c.2.1 ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) (c.1 - 1) ≤ dyadEval c.2.2 := by
  unfold certOneBucket at hcert
  split_ifs at hcert with hbad
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, not_or, not_lt,
    not_ne_iff] at hbad
  obtain ⟨⟨ha0, han⟩, hlen⟩ := hbad
  cases hhe : certifyHeTail prec n w we b.aNext b.thS b.usRev with
  | none => simp [hhe] at hcert
  | some heLog =>
    cases hpsi : certifyPsi prec n n1 m t coeffs (b.aNext - 1) b.qBits b.qn b.rStar with
    | none => simp [hhe, hpsi] at hcert
    | some psiLog =>
      simp only [hhe, hpsi, Option.some.injEq] at hcert
      subst hcert
      obtain ⟨hhe0, hhe_bd⟩ := certifyHeTail_sound hhe
      obtain ⟨hpsi0, hpsi_bd⟩ := certifyPsi_sound (ht := ht) hvalid hpsi
      rw [hlen] at hhe_bd
      refine ⟨Nat.pos_of_ne_zero ha0, by omega, ?_, ?_⟩
      · rw [← snWalkTailProb_eq_sum_weightProb]
        exact hhe_bd.trans ((dExpUpperDyad_sound prec heLog hhe0).trans (dyadRoundUp_sound 80 _))
      · exact hpsi_bd.trans ((dExpUpperDyad_sound prec psiLog hpsi0).trans (dyadRoundUp_sound 80 _))

/-- Sum of `snWalkWeightProb` over all `T ∈ range (n + 1)` equals `1`. -/
lemma sum_snWalkWeightProb_eq_one {n w we s : ℕ} (hw : w ≤ n) (hwe : we ≤ n) :
    (∑ T ∈ Finset.Ico 0 (n + 1), snWalkWeightProb n w we s T) = 1 := by
  rw [← snWalkTailProb_eq_sum_weightProb]
  unfold snWalkTailProb
  have h1 : (fun z : Vec n => if 0 ≤ hammingWeight z then (1 : ℝ) else 0) = fun _ => 1 := by
    funext _; simp
  rw [h1]
  induction s with
  | zero => exact unifSphereExp_const hwe 1
  | succ s ih =>
    unfold snWalkExp
    simp_rw [unifSphereExp_const hw 1]
    exact ih

/-- **Master `S_n`-DFR Bucket Certification Theorem (Worst-Case Tie-Breaking):**
Given pre-certified buckets `cbs` (each proved individually via `certOneBucket_sound`!),
a single `abelEvalDyad` check certifies the exact `S_n`-model worst-case DFR! -/
theorem sn_dfr_worst_le_of_buckets {n n1 m delta w we steps : ℕ}
    (hm : Odd m) (hw : w ≤ n) (hwe : we ≤ n)
    (h : n1 * (128 * m) ≤ n) (ht : (delta + 1) * (128 * m) ≤ n)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg)
    {cbs : List (ℕ × DyadQ × DyadQ)} {res : DyadQ}
    (hcerts : ∀ c ∈ cbs, 0 < c.1 ∧ c.1 ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico c.1 (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval c.2.1 ∧
      psiBound n n1 m (delta + 1) ht 1 (c.1 - 1) ≤ dyadEval c.2.2)
    (heval : abelEvalDyad n 0 dyadOne dyadZero cbs = some res) :
    snWalkExp n w we steps
      (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank cw e then 1 else 0) ≤
      dyadEval res := by
  refine (snWalk_dfr_worst_le_sum_psi hm h ht tieRank cw).trans ?_
  have hrew :
      (∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we steps T * psiBound n n1 m (delta + 1) ht 1 T) =
      ∑ T ∈ Finset.Ico 0 (n + 1),
        snWalkWeightProb n w we steps T *
          (psiBound n n1 m (delta + 1) ht 1 T - dyadEval dyadZero) := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun T _ => by simp
  rw [hrew]
  exact abelEvalDyad_sound
    (wProb := snWalkWeightProb n w we steps)
    (fun T => snWalkExp_nonneg steps (fun _ => by split_ifs <;> norm_num))
    (fun hle hTn => psiBound_mono (by norm_num) (by norm_num) hle hTn)
    (fun _ _ => min_le_left 1 _)
    cbs 0 dyadOne dyadZero res (Nat.zero_le _)
    (by rw [sum_snWalkWeightProb_eq_one hw hwe, dyadEval_one])
    hcerts heval

/-- **Master `S_n`-DFR Bucket Certification Theorem (MDS Uniform-Message Tie-Breaking):** -/
theorem sn_dfr_mds_le_of_buckets {n n1 k m delta w we steps : ℕ}
    (hm : Odd m) (hw : w ≤ n) (hwe : we ≤ n)
    (h : n1 * (128 * m) ≤ n) (hdk : delta + 1 ≤ k) (ht : (delta + 1) * (128 * m) ≤ n)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin k → RMBlockMsg) → (Fin n1 → RMBlockMsg)} (hmds : IsMDSProjection enc)
    {cbs : List (ℕ × DyadQ × DyadQ)} {res : DyadQ}
    (hcerts : ∀ c ∈ cbs, 0 < c.1 ∧ c.1 ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico c.1 (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval c.2.1 ∧
      psiBound n n1 m (delta + 1) ht (1 / 2) (c.1 - 1) ≤ dyadEval c.2.2)
    (heval : abelEvalDyad n 0 dyadOne dyadZero cbs = some res) :
    (∑ msg : Fin k → RMBlockMsg,
      snWalkExp n w we steps
        (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ k ≤ dyadEval res := by
  refine (snWalk_dfr_mds_le_sum_psi hm h hdk ht hinj hmds).trans ?_
  have hrew :
      (∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we steps T * psiBound n n1 m (delta + 1) ht (1 / 2) T) =
      ∑ T ∈ Finset.Ico 0 (n + 1),
        snWalkWeightProb n w we steps T *
          (psiBound n n1 m (delta + 1) ht (1 / 2) T - dyadEval dyadZero) := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun T _ => by simp
  rw [hrew]
  exact abelEvalDyad_sound
    (wProb := snWalkWeightProb n w we steps)
    (fun T => snWalkExp_nonneg steps (fun _ => by split_ifs <;> norm_num))
    (fun hle hTn => psiBound_mono (by norm_num) (by norm_num) hle hTn)
    (fun _ _ => min_le_left 1 _)
    cbs 0 dyadOne dyadZero res (Nat.zero_le _)
    (by rw [sum_snWalkWeightProb_eq_one hw hwe, dyadEval_one])
    hcerts heval

/-- Separated bucket soundness lemma: shares a single `certifyHeTail` proof across BOTH
worst-case (`tauNum = 2`) and MDS uniform-message (`tauNum = 1`) certifications, and binds
explicit compact `DyadQ` literals `pNext` and `psiCur`! -/
theorem bucket_split_sound {prec n n1 m t w we steps tauNum aNext qBits qn rStar : ℕ}
    {ht : t * (128 * m) ≤ n} {coeffs : List ℕ} {thS heLog psiLog : ℤ} {usRev : List ℤ}
    {pNext psiCur : DyadQ}
    (ha0 : 0 < aNext) (han : aNext ≤ n) (hlen : usRev.length = steps)
    (hvalid : FBlkCoeffsValid m tauNum coeffs)
    (hhe : certifyHeTail prec n w we aNext thS usRev = some heLog)
    (hpsi : certifyPsi prec n n1 m t coeffs (aNext - 1) qBits qn rStar = some psiLog)
    (hp : dyadRoundUp 80 (dExpUpperDyad prec heLog) = pNext)
    (hpu : dyadRoundUp 80 (dExpUpperDyad prec psiLog) = psiCur) :
    0 < aNext ∧ aNext ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico aNext (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval pNext ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) (aNext - 1) ≤ dyadEval psiCur := by
  obtain ⟨hhe0, hhe_bd⟩ := certifyHeTail_sound hhe
  obtain ⟨hpsi0, hpsi_bd⟩ := certifyPsi_sound (ht := ht) hvalid hpsi
  rw [hlen] at hhe_bd
  refine ⟨ha0, by omega, ?_, ?_⟩
  · rw [← snWalkTailProb_eq_sum_weightProb, ← hp]
    exact hhe_bd.trans ((dExpUpperDyad_sound prec heLog hhe0).trans (dyadRoundUp_sound 80 _))
  · rw [← hpu]
    exact hpsi_bd.trans ((dExpUpperDyad_sound prec psiLog hpsi0).trans (dyadRoundUp_sound 80 _))

/-- Batch `Psi` certifier: builds `buildFBlkCoeffs m tauNum bSat` ONCE and certifies a list of
`(aNext, qBits, qn, rStar)` specs, returning the corresponding list of `(aNext, psiDyad)` pairs! -/
def certifyPsiBatchAux (prec n n1 m t : ℕ) (coeffs : List ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → Option (List (ℕ × DyadQ))
  | [] => some []
  | (aNext, qBits, qn, rStar) :: rest =>
    if aNext == 0 || n < aNext then none
    else
      match certifyPsi prec n n1 m t coeffs (aNext - 1) qBits qn rStar,
            certifyPsiBatchAux prec n n1 m t coeffs rest with
      | some psiLog, some restOut =>
        some ((aNext, dyadRoundUp 80 (dExpUpperDyad prec psiLog)) :: restOut)
      | _, _ => none

def certifyPsiBatch (prec n n1 m t tauNum bSat : ℕ)
    (specs : List (ℕ × ℕ × ℕ × ℕ)) : Option (List (ℕ × DyadQ)) :=
  let coeffs := buildFBlkCoeffs m tauNum bSat
  certifyPsiBatchAux prec n n1 m t coeffs specs

private lemma certifyPsiBatchAux_sound {prec n n1 m t tauNum : ℕ}
    {ht : t * (128 * m) ≤ n} {coeffs : List ℕ}
    (hvalid : FBlkCoeffsValid m tauNum coeffs) :
    ∀ (specs : List (ℕ × ℕ × ℕ × ℕ)) (out : List (ℕ × DyadQ)),
      certifyPsiBatchAux prec n n1 m t coeffs specs = some out →
      ∀ p ∈ out, 0 < p.1 ∧ p.1 ≤ n ∧
        psiBound n n1 m t ht ((tauNum : ℝ) / 2) (p.1 - 1) ≤ dyadEval p.2
  | [], out, h => by
    unfold certifyPsiBatchAux at h
    simp only [Option.some.injEq] at h
    subst h
    intro _ hp; cases hp
  | (aNext, qBits, qn, rStar) :: rest, out, h => by
    unfold certifyPsiBatchAux at h
    split_ifs at h with hbad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad
    obtain ⟨ha0, han⟩ := hbad
    cases hpsi : certifyPsi prec n n1 m t coeffs (aNext - 1) qBits qn rStar with
    | none => simp [hpsi] at h
    | some psiLog =>
      cases hrest : certifyPsiBatchAux prec n n1 m t coeffs rest with
      | none => simp [hpsi, hrest] at h
      | some restOut =>
        simp only [hpsi, hrest, Option.some.injEq] at h
        subst h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · obtain ⟨hpsi0, hpsi_bd⟩ := certifyPsi_sound (ht := ht) hvalid hpsi
          exact ⟨Nat.pos_of_ne_zero ha0, han,
            hpsi_bd.trans ((dExpUpperDyad_sound prec psiLog hpsi0).trans (dyadRoundUp_sound 80 _))⟩
        · exact certifyPsiBatchAux_sound hvalid rest restOut hrest p hmem

theorem certifyPsiBatch_sound {prec n n1 m t tauNum bSat : ℕ}
    {ht : t * (128 * m) ≤ n} {specs : List (ℕ × ℕ × ℕ × ℕ)} {out : List (ℕ × DyadQ)}
    (hcert : certifyPsiBatch prec n n1 m t tauNum bSat specs = some out) :
    ∀ p ∈ out, 0 < p.1 ∧ p.1 ≤ n ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) (p.1 - 1) ≤ dyadEval p.2 :=
  certifyPsiBatchAux_sound (buildFBlkCoeffs_valid m tauNum bSat) specs out hcert

/-- Concrete non-degenerate witness for `FBlkCoeffsValid`. -/
theorem fBlkCoeffsValid_witness : FBlkCoeffsValid 1 2 (buildFBlkCoeffs 1 2 60) :=
  buildFBlkCoeffs_valid 1 2 60

end HqcDfr
