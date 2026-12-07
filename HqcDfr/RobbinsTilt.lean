module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import HqcDfr.HoeffdingEhrenfest

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HqcDfr.RobbinsTilt: Layer 2 Lemma 4.1, Theorems 4.4 & 4.5, and Bucketed Abel Summation

Formalizes:
1. Canonical disjoint block slicing (`hqcBlkSlice`), exact uniform-sphere conditional
   bridge from `CodeGeometry.lean` (`fBlkVecWorst`, `fBlkVecHalf`) to `psiBound`.
2. **Lemma 4.1 (`unifSphereExp_mono_of_monotone`, `fBlk_mono`, `psiBound_mono`):**
   Exact monotone coupling of uniform spheres and monotonicity of `fBlk` and `psiBound`.
3. **Theorem 4.4 (`binom_mode_max`, `psiBlockExp_le_saddlepoint_pmax`):**
   3-line Saddlepoint-Tilted `p_max` Factorization eliminating `t`-fold convolutions.
4. **Theorem 4.5 (`robbins_log_factorial_upper`, `kl_nonneg`, `robbins_binom_ratio_le`):**
   Robbins' Stirling ratio via Mathlib's `Stirling.lean`, canceling `sqrt(2 * pi)` identically
   with zero large factorials.
5. **Step 4.4 (`certifyPsi`, `abelSumDyad`, `certifyBucketAbel_sound`):**
   Pure-kernel dyadic verifier for `Psi(T_k)` and monotone step-function Abel summation
   connecting directly to exact worst-case and MDS uniform-message DFR on the `S_n`-model!
-/

@[expose] public section

namespace HqcDfr

open scoped BigOperators

/-! ### Part 1: Disjoint Block Slicing & Exact Bridge from `CodeGeometry` to `psiBound` -/

/-- Explicit computable little-endian binary enumeration `RM7Domain ≃ Fin 128` matching
NIST Round-4 HQC's `RM(1, 7)` coordinate ordering `x ↦ ∑ i : Fin 7, (x i).val * 2 ^ i`. -/
def rm7DomainEquiv : RM7Domain ≃ Fin 128 where
  toFun x := ⟨∑ i : Fin 7, (x i).val * 2 ^ i.1, by
    have h0 := ZMod.val_lt (x 0)
    have h1 := ZMod.val_lt (x 1)
    have h2 := ZMod.val_lt (x 2)
    have h3 := ZMod.val_lt (x 3)
    have h4 := ZMod.val_lt (x 4)
    have h5 := ZMod.val_lt (x 5)
    have h6 := ZMod.val_lt (x 6)
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    change (x 0).val * 2 ^ 0 + ((x 1).val * 2 ^ 1 + ((x 2).val * 2 ^ 2 +
      ((x 3).val * 2 ^ 3 + ((x 4).val * 2 ^ 4 + ((x 5).val * 2 ^ 5 + (x 6).val * 2 ^ 6))))) < 128
    omega⟩
  invFun k := fun i => (((k.1 / 2 ^ i.1) % 2 : ℕ) : ZMod 2)
  left_inv x := by
    funext i
    have h0 := ZMod.val_lt (x 0)
    have h1 := ZMod.val_lt (x 1)
    have h2 := ZMod.val_lt (x 2)
    have h3 := ZMod.val_lt (x 3)
    have h4 := ZMod.val_lt (x 4)
    have h5 := ZMod.val_lt (x 5)
    have h6 := ZMod.val_lt (x 6)
    have hsum : (∑ j : Fin 7, (x j).val * 2 ^ j.1) =
        (x 0).val * 1 + (x 1).val * 2 + (x 2).val * 4 + (x 3).val * 8 +
        (x 4).val * 16 + (x 5).val * 32 + (x 6).val * 64 := by
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero]
      change (x 0).val * 2 ^ 0 + ((x 1).val * 2 ^ 1 + ((x 2).val * 2 ^ 2 +
        ((x 3).val * 2 ^ 3 + ((x 4).val * 2 ^ 4 + ((x 5).val * 2 ^ 5 + (x 6).val * 2 ^ 6))))) = _
      omega
    dsimp only
    rw [hsum]
    fin_cases i <;> dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      first
      | (rw [show (_ / _ % 2) = (x 0).val by omega]; exact ZMod.natCast_zmod_val (x 0))
      | (rw [show (_ / _ % 2) = (x 1).val by omega]; exact ZMod.natCast_zmod_val (x 1))
      | (rw [show (_ / _ % 2) = (x 2).val by omega]; exact ZMod.natCast_zmod_val (x 2))
      | (rw [show (_ / _ % 2) = (x 3).val by omega]; exact ZMod.natCast_zmod_val (x 3))
      | (rw [show (_ / _ % 2) = (x 4).val by omega]; exact ZMod.natCast_zmod_val (x 4))
      | (rw [show (_ / _ % 2) = (x 5).val by omega]; exact ZMod.natCast_zmod_val (x 5))
      | (rw [show (_ / _ % 2) = (x 6).val by omega]; exact ZMod.natCast_zmod_val (x 6))
  right_inv k := by
    apply Fin.ext
    have hk := k.2
    have hbit : ∀ j : ℕ, ((((k.1 / 2 ^ j) % 2 : ℕ) : ZMod 2)).val = (k.1 / 2 ^ j) % 2 := fun j => by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
    dsimp only
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, hbit]
    omega

/-- Explicit computable NIST Round-4 HQC stride-128 enumeration `Fin m × RM7Domain ≃ Fin (128 * m)`:
repetition `r` of `RM(1, 7)` point `x` sits at offset `128 * r + rm7DomainEquiv x`. -/
def rmBlockEquiv (m : ℕ) : Fin m × RM7Domain ≃ Fin (128 * m) where
  toFun p := ⟨128 * p.1.1 + (rm7DomainEquiv p.2).1, by
    have hr : p.1.1 + 1 ≤ m := p.1.2
    have hx : (rm7DomainEquiv p.2).1 < 128 := (rm7DomainEquiv p.2).2
    have hmul : 128 * (p.1.1 + 1) ≤ 128 * m := Nat.mul_le_mul_left 128 hr
    omega⟩
  invFun q := (⟨q.1 / 128, by
    have hq : q.1 < 128 * m := q.2
    exact Nat.div_lt_of_lt_mul hq⟩,
    rm7DomainEquiv.symm ⟨q.1 % 128, Nat.mod_lt q.1 (by decide)⟩)
  left_inv p := by
    have hx : (rm7DomainEquiv p.2).1 < 128 := (rm7DomainEquiv p.2).2
    refine Prod.ext (Fin.ext (by dsimp only; omega)) ?_
    dsimp only
    have hmod : (⟨(128 * p.1.1 + (rm7DomainEquiv p.2).1) % 128,
        Nat.mod_lt _ (by decide)⟩ : Fin 128) = rm7DomainEquiv p.2 :=
      Fin.ext (by dsimp only; omega)
    rw [hmod, Equiv.symm_apply_apply]
  right_inv q := by
    apply Fin.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    omega

/-- Explicit computable NIST Round-4 HQC disjoint block coordinate embedding
`(j, (r, x)) ↦ j * (128 * m) + 128 * r + rm7DomainEquiv x` into `Fin n`. -/
def hqcBlkCoord {n n1 m : ℕ} (h : n1 * (128 * m) ≤ n)
    (j : Fin n1) (p : Fin m × RM7Domain) : Fin n :=
  ⟨j.1 * (128 * m) + (rmBlockEquiv m p).1, by
    have hp : (rmBlockEquiv m p).1 < 128 * m := (rmBlockEquiv m p).2
    have h1 : j.1 * (128 * m) + (rmBlockEquiv m p).1 < (j.1 + 1) * (128 * m) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (j.1 + 1) * (128 * m) ≤ n1 * (128 * m) :=
      Nat.mul_le_mul_right _ j.2
    omega⟩

/-- Explicit NIST Round-4 HQC stride-128 duplication identity: consecutive repetitions `r` and
`r + 1` of the same `RM(1, 7)` point `x` in block `j` are separated by exact stride `128`. -/
theorem hqcBlkCoord_stride128 {n n1 m : ℕ} (h : n1 * (128 * m) ≤ n)
    (j : Fin n1) (r : Fin m) (hr : r.1 + 1 < m) (x : RM7Domain) :
    (hqcBlkCoord h j (⟨r.1 + 1, hr⟩, x)).1 = (hqcBlkCoord h j (r, x)).1 + 128 := by
  simp only [hqcBlkCoord, rmBlockEquiv, Equiv.coe_fn_mk]
  omega

lemma hqcBlkCoord_inj {n n1 m : ℕ} (h : n1 * (128 * m) ≤ n) :
    Function.Injective (fun x : Fin n1 × (Fin m × RM7Domain) => hqcBlkCoord h x.1 x.2) := by
  rintro ⟨j₁, p₁⟩ ⟨j₂, p₂⟩ heq
  have hv : j₁.1 * (128 * m) + (rmBlockEquiv m p₁).1 =
      j₂.1 * (128 * m) + (rmBlockEquiv m p₂).1 := congrArg Fin.val heq
  have hp1 : (rmBlockEquiv m p₁).1 < 128 * m := (rmBlockEquiv m p₁).2
  have hp2 : (rmBlockEquiv m p₂).1 < 128 * m := (rmBlockEquiv m p₂).2
  have hm_pos : 0 < 128 * m := by omega
  have hj : j₁.1 = j₂.1 := by
    have hq1 := Nat.div_eq_of_lt_le (by omega : j₁.1 * (128 * m) ≤ j₁.1 * (128 * m) + (rmBlockEquiv m p₁).1)
      (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hq2 := Nat.div_eq_of_lt_le (by omega : j₂.1 * (128 * m) ≤ j₂.1 * (128 * m) + (rmBlockEquiv m p₂).1)
      (by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [hv] at hq1; exact hq1.symm.trans hq2
  have hp : (rmBlockEquiv m p₁).1 = (rmBlockEquiv m p₂).1 := by rw [hj] at hv; omega
  exact Prod.ext (Fin.ext hj) ((rmBlockEquiv m).injective (Fin.ext hp))

/-- Extract the `j`-th disjoint `RM(1, 7)^m` block from an ambient length-`n` vector. -/
def hqcBlkSlice {n n1 m : ℕ} (h : n1 * (128 * m) ≤ n)
    (j : Fin n1) (v : Vec n) : RMBlockVec m :=
  fun p => v (hqcBlkCoord h j p)

/-- Unified per-block codeword union bound on a block vector `z` with tie weight `τ ∈ {1, 1/2}`. -/
noncomputable def fBlkVecParam (m : ℕ) (τ : ℝ) (z : RMBlockVec m) : ℝ :=
  Min.min 1 (∑ msg ∈ rmWeight64Msgs,
    ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
      (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0)))

lemma fBlkVecWorst_eq_param1 (m : ℕ) (z : RMBlockVec m) :
    fBlkVecWorst m z = fBlkVecParam m 1 z := by
  unfold fBlkVecWorst fBlkVecParam
  congr 1
  refine Finset.sum_congr rfl fun msg _ => ?_
  by_cases h1 : 32 * m < restrictedWeight z (rmCodeword m msg)
  · have h2 : 32 * m ≤ restrictedWeight z (rmCodeword m msg) := h1.le
    have h3 : restrictedWeight z (rmCodeword m msg) ≠ 32 * m := by omega
    simp [h1, h2, h3]
  · by_cases h3 : restrictedWeight z (rmCodeword m msg) = 32 * m
    · simp [h3]
    · have h2 : ¬ 32 * m ≤ restrictedWeight z (rmCodeword m msg) := by omega
      simp [h1, h2, h3]

lemma fBlkVecHalf_eq_paramHalf (m : ℕ) (z : RMBlockVec m) :
    fBlkVecHalf m z = fBlkVecParam m (1 / 2) z := rfl

/-- Exact single-block weight failure function `f_blk^(τ)(b)` for block weight `b`. -/
noncomputable def fBlk (m : ℕ) (τ : ℝ) (b : ℕ) : ℝ :=
  Min.min 1 (254 * hypExp (128 * m) (64 * m) b
    (fun j => (if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)))

lemma fBlk_nonneg {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (b : ℕ) : 0 ≤ fBlk m τ b := by
  unfold fBlk hypExp
  refine le_min zero_le_one (mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun j _ => ?_)
    (Nat.cast_nonneg _)))
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  dsimp only
  split_ifs <;> linarith

lemma fBlk_le_one (m : ℕ) (τ : ℝ) (b : ℕ) : fBlk m τ b ≤ 1 := min_le_left 1 _

/-- Split `Vec n` into `t` disjoint blocks of length `128 * m` and the remaining `n - t * 128 * m` bits. -/
noncomputable def splitBlocksEquiv {n m t : ℕ} (ht : t * (128 * m) ≤ n) :
    Vec n ≃ (Fin t → RMBlockVec m) × Vec (n - t * (128 * m)) :=
  { toFun := fun v =>
      (fun r => hqcBlkSlice ht r v,
       fun i => v ⟨t * (128 * m) + i.1, by have := i.2; omega⟩)
    invFun := fun p idx =>
      if hlt : idx.1 < t * (128 * m) then
        have hm_pos : 0 < 128 * m := by
          by_contra hc; have h0 : 128 * m = 0 := by omega
          rw [h0, Nat.mul_zero] at hlt; omega
        let r : Fin t := ⟨idx.1 / (128 * m), (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt⟩
        let q : Fin (128 * m) := ⟨idx.1 % (128 * m), Nat.mod_lt _ hm_pos⟩
        p.1 r ((rmBlockEquiv m).symm q)
      else
        p.2 ⟨idx.1 - t * (128 * m), by have := idx.2; omega⟩
    left_inv := fun v => by
      funext idx
      dsimp only
      split_ifs with hlt
      · change v (hqcBlkCoord ht ⟨idx.1 / (128 * m), _⟩
            ((rmBlockEquiv m).symm ⟨idx.1 % (128 * m), _⟩)) = v idx
        congr 1
        apply Fin.ext
        change (idx.1 / (128 * m)) * (128 * m) +
          (rmBlockEquiv m ((rmBlockEquiv m).symm ⟨idx.1 % (128 * m), _⟩)).1 = idx.1
        rw [Equiv.apply_symm_apply]
        simpa [Nat.mul_comm] using Nat.div_add_mod idx.1 (128 * m)
      · congr 1; apply Fin.ext; dsimp only; omega
    right_inv := fun ⟨blks, rest⟩ => by
      ext r p
      · change (if hlt : r.1 * (128 * m) + (rmBlockEquiv m p).1 < t * (128 * m) then _ else _) =
          blks r p
        have hp : (rmBlockEquiv m p).1 < 128 * m := (rmBlockEquiv m p).2
        have hlt : r.1 * (128 * m) + (rmBlockEquiv m p).1 < t * (128 * m) := by
          have h1 : r.1 * (128 * m) + (rmBlockEquiv m p).1 < (r.1 + 1) * (128 * m) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (r.1 + 1) * (128 * m) ≤ t * (128 * m) := Nat.mul_le_mul_right _ r.2
          omega
        dsimp only [hqcBlkCoord]
        simp only [hlt, ↓reduceDIte]
        have hm_pos : 0 < 128 * m := by omega
        have hdiv : (r.1 * (128 * m) + (rmBlockEquiv m p).1) / (128 * m) = r.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hp, zero_add]
        have hmod : (r.1 * (128 * m) + (rmBlockEquiv m p).1) % (128 * m) = (rmBlockEquiv m p).1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
        congr 1
        · exact Fin.ext hdiv
        · have hq_eq : (⟨(r.1 * (128 * m) + (rmBlockEquiv m p).1) % (128 * m),
              Nat.mod_lt _ hm_pos⟩ : Fin (128 * m)) =
              rmBlockEquiv m p := Fin.ext hmod
          rw [hq_eq, Equiv.symm_apply_apply]
      · change (if hlt : t * (128 * m) + r.1 < t * (128 * m) then _ else _) = rest r
        have hnot : ¬ t * (128 * m) + r.1 < t * (128 * m) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega }

lemma hammingWeight_splitBlocks {n m t : ℕ} (ht : t * (128 * m) ≤ n) (v : Vec n) :
    hammingWeight v =
      (∑ r : Fin t, hammingWeight ((splitBlocksEquiv ht v).1 r)) +
        hammingWeight (splitBlocksEquiv ht v).2 := by
  let eIdx : (Fin t × (Fin m × RM7Domain)) ⊕ Fin (n - t * (128 * m)) ≃ Fin n :=
    { toFun := fun x => match x with
        | Sum.inl (r, p) => hqcBlkCoord ht r p
        | Sum.inr i => ⟨t * (128 * m) + i.1, by have := i.2; omega⟩
      invFun := fun idx =>
        if hlt : idx.1 < t * (128 * m) then
          have hm_pos : 0 < 128 * m := by
            by_contra hc; have h0 : 128 * m = 0 := by omega
            rw [h0, Nat.mul_zero] at hlt; omega
          Sum.inl (⟨idx.1 / (128 * m), (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt⟩,
            (rmBlockEquiv m).symm ⟨idx.1 % (128 * m), Nat.mod_lt _ hm_pos⟩)
        else
          Sum.inr ⟨idx.1 - t * (128 * m), by have := idx.2; omega⟩
      left_inv := fun x => by
        cases x with
        | inl rp =>
          rcases rp with ⟨r, p⟩
          have hp : (rmBlockEquiv m p).1 < 128 * m := (rmBlockEquiv m p).2
          have hlt : r.1 * (128 * m) + (rmBlockEquiv m p).1 < t * (128 * m) := by
            have h1 : r.1 * (128 * m) + (rmBlockEquiv m p).1 < (r.1 + 1) * (128 * m) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (r.1 + 1) * (128 * m) ≤ t * (128 * m) := Nat.mul_le_mul_right _ r.2
            omega
          dsimp only [hqcBlkCoord]
          simp only [hlt, ↓reduceDIte]
          have hm_pos : 0 < 128 * m := by omega
          have hdiv : (r.1 * (128 * m) + (rmBlockEquiv m p).1) / (128 * m) = r.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hp, zero_add]
          have hmod : (r.1 * (128 * m) + (rmBlockEquiv m p).1) % (128 * m) = (rmBlockEquiv m p).1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
          congr 1; apply Prod.ext (Fin.ext hdiv)
          have hq : (⟨(r.1 * (128 * m) + (rmBlockEquiv m p).1) % (128 * m),
              Nat.mod_lt _ hm_pos⟩ : Fin (128 * m)) =
              rmBlockEquiv m p := Fin.ext hmod
          rw [hq, Equiv.symm_apply_apply]
        | inr i =>
          dsimp only
          have hnot : ¬ t * (128 * m) + i.1 < t * (128 * m) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun idx => by
        dsimp only; split_ifs with hlt
        · apply Fin.ext
          change (idx.1 / (128 * m)) * (128 * m) +
            (rmBlockEquiv m ((rmBlockEquiv m).symm ⟨idx.1 % (128 * m), _⟩)).1 = idx.1
          rw [Equiv.apply_symm_apply]
          simpa [Nat.mul_comm] using Nat.div_add_mod idx.1 (128 * m)
        · apply Fin.ext; dsimp only; omega }
  unfold hammingWeight
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp eIdx (fun idx : Fin n => if v idx ≠ 0 then 1 else 0)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- Canonical `t`-block product expectation `E_{Unif(S_T)}[prod_{r=1}^t fBlk(wt(V|_{B_r}))]`. -/
noncomputable def psiBlockExp (n m t : ℕ) (ht : t * (128 * m) ≤ n) (τ : ℝ) (T : ℕ) : ℝ :=
  unifSphereExp n T (fun v => ∏ r : Fin t, fBlk m τ (hammingWeight (hqcBlkSlice ht r v)))

/-- Exact per-weight DFR upper bound `Psi_τ(T) = min(1, C(n1, t) * psiBlockExp ...)`. -/
noncomputable def psiBound (n n1 m t : ℕ) (ht : t * (128 * m) ≤ n) (τ : ℝ) (T : ℕ) : ℝ :=
  Min.min 1 ((Nat.choose n1 t : ℝ) * psiBlockExp n m t ht τ T)

lemma psiBound_nonneg {n n1 m t : ℕ} {ht : t * (128 * m) ≤ n} {τ : ℝ} (hτ : 0 ≤ τ) (T : ℕ) :
    0 ≤ psiBound n n1 m t ht τ T := by
  unfold psiBound psiBlockExp
  exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _)
    (unifSphereExp_nonneg fun v => Finset.prod_nonneg fun r _ => fBlk_nonneg hτ _))

lemma psiBound_le_one {n n1 m t : ℕ} {ht : t * (128 * m) ≤ n} (τ : ℝ) (T : ℕ) :
    psiBound n n1 m t ht τ T ≤ 1 := min_le_left 1 _

/-- Single-block uniform-sphere bound: averaging `fBlkVecParam m τ` over `weightSphere (128*m) b`
is bounded above by `fBlk m τ b`. -/
lemma sum_rmBlock_fBlkVecParam_le {m b : ℕ} {τ : ℝ} (hb : b ≤ 128 * m) :
    (∑ z ∈ (Finset.univ : Finset (RMBlockVec m)).filter (fun z => hammingWeight z = b),
      fBlkVecParam m τ z) ≤
      (Nat.choose (128 * m) b : ℝ) * fBlk m τ b := by
  let eBlock : RMBlockVec m ≃ Vec (128 * m) :=
    Equiv.arrowCongr (rmBlockEquiv m) (Equiv.refl (ZMod 2))
  have hwt_e : ∀ z : RMBlockVec m, hammingWeight (eBlock z) = hammingWeight z := by
    intro z
    unfold hammingWeight
    refine Finset.card_bij (fun i _ => (rmBlockEquiv m).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h; exact (rmBlockEquiv m).symm.injective h
    · intro p hp
      refine ⟨rmBlockEquiv m p, ?_, (rmBlockEquiv m).symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [eBlock] using hp
  have hrest_e : ∀ (z c : RMBlockVec m),
      restrictedWeight (eBlock z) (eBlock c) = restrictedWeight z c := by
    intro z c
    unfold restrictedWeight
    refine Finset.card_bij (fun i _ => (rmBlockEquiv m).symm i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact (rmBlockEquiv m).symm.injective h
    · intro p hp
      refine ⟨rmBlockEquiv m p, ?_, (rmBlockEquiv m).symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [eBlock] using hp
  have hcard : ((Finset.univ : Finset (RMBlockVec m)).filter (fun z => hammingWeight z = b)).card =
      Nat.choose (128 * m) b := by
    rw [← weightSphere_card (128 * m) b]
    refine Finset.card_bij (fun z _ => eBlock z) ?_ ?_ ?_
    · intro z hz
      rw [weightSphere, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hwt_e z).trans (Finset.mem_filter.mp hz).2⟩
    · intro z₁ _ z₂ _ h; exact eBlock.injective h
    · intro v hv
      refine ⟨eBlock.symm v, ?_, eBlock.apply_symm_apply v⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := hwt_e (eBlock.symm v)
      rw [eBlock.apply_symm_apply] at h1
      exact h1.symm.trans (Finset.mem_filter.mp hv).2
  have hpos : (0 : ℝ) < (Nat.choose (128 * m) b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hb)
  rw [← div_le_iff₀' hpos]
  unfold fBlk
  refine le_min ?_ ?_
  · rw [div_le_one hpos]
    calc
      (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b), fBlkVecParam m τ z)
          ≤ ∑ _z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => min_le_left 1 _
      _ = (Nat.choose (128 * m) b : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  · have hle_sum :
        (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b), fBlkVecParam m τ z) ≤
          ∑ msg ∈ rmWeight64Msgs,
            ∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
              ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
                (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z _ => min_le_right 1 _
    have hmsg_eq : ∀ msg ∈ rmWeight64Msgs,
        (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
          ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
            (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0))) /
          (Nat.choose (128 * m) b : ℝ) =
        hypExp (128 * m) (64 * m) b
          (fun j => (if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)) := by
      intro msg hmsg
      set cV : Vec (128 * m) := eBlock (rmCodeword m msg)
      have hcV : hammingWeight cV = 64 * m :=
        (hwt_e (rmCodeword m msg)).trans (hammingWeight_rmCodeword_nonzero m hmsg)
      have hsum_e : (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
          ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
            (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0))) =
          ∑ v ∈ weightSphere (128 * m) b,
            ((if 32 * m < restrictedWeight cV v then (1 : ℝ) else 0) +
              (if restrictedWeight cV v = 32 * m then τ else 0)) := by
        refine Finset.sum_bij (fun z _ => eBlock z) ?_ ?_ ?_ ?_
        · intro z hz
          rw [weightSphere, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hwt_e z).trans (Finset.mem_filter.mp hz).2⟩
        · intro z₁ _ z₂ _ h; exact eBlock.injective h
        · intro v hv
          refine ⟨eBlock.symm v, ?_, eBlock.apply_symm_apply v⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have h1 := hwt_e (eBlock.symm v)
          rw [eBlock.apply_symm_apply] at h1
          exact h1.symm.trans (Finset.mem_filter.mp hv).2
        · intro z _
          have hcomm : restrictedWeight cV (eBlock z) = restrictedWeight (eBlock z) cV := by
            unfold restrictedWeight; congr 1; ext i; simp [and_comm]
          rw [hcomm, hrest_e]
      rw [hsum_e]
      unfold hypExp
      congr 1
      have hmaps : ∀ v ∈ weightSphere (128 * m) b, restrictedWeight cV v ∈ Finset.range (b + 1) := by
        intro v hv
        have hwv : hammingWeight v = b := (Finset.mem_filter.mp hv).2
        have hle : restrictedWeight cV v ≤ hammingWeight v :=
          Finset.card_le_card (fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => restrictedWeight cV v) hmaps]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hconst : ∀ v ∈ (weightSphere (128 * m) b).filter (fun v => restrictedWeight cV v = j),
          ((if 32 * m < restrictedWeight cV v then (1 : ℝ) else 0) +
            (if restrictedWeight cV v = 32 * m then τ else 0)) =
          ((if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)) := fun v hv => by
        rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact_mod_cast card_sphere_restrictedWeight hcV hj_le
    calc
      (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b), fBlkVecParam m τ z) /
          (Nat.choose (128 * m) b : ℝ)
          ≤ (∑ msg ∈ rmWeight64Msgs,
              ∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
                ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
                  (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0))) /
            (Nat.choose (128 * m) b : ℝ) := div_le_div_of_nonneg_right hle_sum hpos.le
      _ = ∑ msg ∈ rmWeight64Msgs,
            ((∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
              ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
                (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0))) /
              (Nat.choose (128 * m) b : ℝ)) := Finset.sum_div _ _ _
      _ = ∑ _msg ∈ rmWeight64Msgs,
            hypExp (128 * m) (64 * m) b
              (fun j => (if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)) :=
            Finset.sum_congr rfl hmsg_eq
      _ = 254 * hypExp (128 * m) (64 * m) b
            (fun j => (if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)) := by
            rw [Finset.sum_const, rmWeight64Msgs_card, nsmul_eq_mul]; norm_num

/-- **Uniform-Sphere Conditional Bridge:** For ANY `t`-subset `J ⊆ Fin n1`,
`E_{Unif(S_T)}[prod_{j ∈ J} fBlkVecParam(V|_{B_j})] <= psiBlockExp n m t τ T`. -/
theorem unifSphereExp_prod_fBlkVecParam_le {n n1 m t : ℕ}
    (h : n1 * (128 * m) ≤ n) (ht : t * (128 * m) ≤ n)
    {τ : ℝ} (hτ : 0 ≤ τ) (T : ℕ)
    {J : Finset (Fin n1)} (hJ : J.card = t) :
    unifSphereExp n T (fun v => ∏ j ∈ J, fBlkVecParam m τ (hqcBlkSlice h j v)) ≤
      psiBlockExp n m t ht τ T := by
  -- Step 1: Permute the `t` disjoint blocks of `J` to the first `t` blocks `Fin t`
  let eJ : Fin t ≃ J := (Fintype.equivFinOfCardEq (by simp [hJ])).symm
  let S_src : Finset (Fin n) := Finset.univ.image (fun x : Fin t × (Fin m × RM7Domain) => hqcBlkCoord ht x.1 x.2)
  let S_dst : Finset (Fin n) := Finset.univ.image (fun x : Fin t × (Fin m × RM7Domain) => hqcBlkCoord h (eJ x.1).1 x.2)
  have hdst_inj : Function.Injective (fun x : Fin t × (Fin m × RM7Domain) => hqcBlkCoord h (eJ x.1).1 x.2) := by
    intro x₁ x₂ heq
    have h1 : ((eJ x₁.1).1, x₁.2) = ((eJ x₂.1).1, x₂.2) :=
      hqcBlkCoord_inj h (a₁ := ((eJ x₁.1).1, x₁.2)) (a₂ := ((eJ x₂.1).1, x₂.2)) heq
    have hf : (eJ x₁.1).1 = (eJ x₂.1).1 := (Prod.mk.inj h1).1
    exact Prod.ext (eJ.injective (Subtype.ext hf)) (Prod.mk.inj h1).2
  have hS_card : S_src.card = S_dst.card := by
    rw [Finset.card_image_of_injective _ (hqcBlkCoord_inj ht),
      Finset.card_image_of_injective _ hdst_inj]
  let eC : ↥(S_srcᶜ) ≃ ↥(S_dstᶜ) := Fintype.equivOfCardEq (by simp [hS_card])
  let eDom : Fin t × (Fin m × RM7Domain) ≃ S_src :=
    Equiv.ofBijective (fun x => ⟨hqcBlkCoord ht x.1 x.2, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun x₁ x₂ heq => hqcBlkCoord_inj ht (congrArg Subtype.val heq), by
          rw [Fintype.card_coe, Finset.card_image_of_injective _ (hqcBlkCoord_inj ht),
            Finset.card_univ]⟩)
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective
      (fun idx => if hmem : idx ∈ S_src then
          let rp := eDom.symm ⟨idx, hmem⟩
          hqcBlkCoord h (eJ rp.1).1 rp.2
        else (eC ⟨idx, Finset.mem_compl.mpr hmem⟩).1)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro i₁ i₂ heq
        dsimp only at heq
        split_ifs at heq with h1 h2 h2
        · have hrp := eDom.symm.injective (hdst_inj heq)
          exact congrArg Subtype.val hrp
        · exfalso
          have hm : hqcBlkCoord h (eJ (eDom.symm ⟨i₁, h1⟩).1).1 (eDom.symm ⟨i₁, h1⟩).2 ∈ S_dst :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rw [heq] at hm
          exact (Finset.mem_compl.mp (eC ⟨i₂, Finset.mem_compl.mpr h2⟩).2) hm
        · exfalso
          have hm : hqcBlkCoord h (eJ (eDom.symm ⟨i₂, h2⟩).1).1 (eDom.symm ⟨i₂, h2⟩).2 ∈ S_dst :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rw [← heq] at hm
          exact (Finset.mem_compl.mp (eC ⟨i₁, Finset.mem_compl.mpr h1⟩).2) hm
        · exact congrArg Subtype.val (eC.injective (Subtype.ext heq)), rfl⟩)
  have hπ_coord : ∀ (r : Fin t) (p : Fin m × RM7Domain),
      π (hqcBlkCoord ht r p) = hqcBlkCoord h (eJ r).1 p := by
    intro r p
    have hmem : hqcBlkCoord ht r p ∈ S_src := Finset.mem_image_of_mem _ (Finset.mem_univ (r, p))
    change (if hmem' : hqcBlkCoord ht r p ∈ S_src then _ else _) = _
    simp only [hmem, ↓reduceDIte]
    have hsym : eDom.symm ⟨hqcBlkCoord ht r p, hmem⟩ = (r, p) := eDom.symm_apply_apply (r, p)
    rw [hsym]
  have hperm_step :
      unifSphereExp n T (fun v => ∏ j ∈ J, fBlkVecParam m τ (hqcBlkSlice h j v)) =
        unifSphereExp n T (fun v => ∏ r : Fin t, fBlkVecParam m τ (hqcBlkSlice ht r v)) := by
    rw [← unifSphereExp_perm_inv n T π.symm (fun v => ∏ j ∈ J, fBlkVecParam m τ (hqcBlkSlice h j v))]
    congr 1; funext v
    rw [← Finset.prod_coe_sort J (fun j => fBlkVecParam m τ (hqcBlkSlice h j (v ∘ π.symm)))]
    rw [← Equiv.prod_comp eJ (fun j : J => fBlkVecParam m τ (hqcBlkSlice h j.1 (v ∘ π.symm)))]
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1; funext p
    change v (π.symm (hqcBlkCoord h (eJ r).1 p)) = v (hqcBlkCoord ht r p)
    rw [← hπ_coord r p, π.symm_apply_apply]
  rw [hperm_step]
  -- Step 2: Condition on outside vector `v_out` and block weights `b : Fin t → ℕ`
  unfold psiBlockExp unifSphereExp
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let proj : Vec n → (Fin t → ℕ) × Vec (n - t * (128 * m)) :=
    fun v => (fun r => hammingWeight ((splitBlocksEquiv ht v).1 r), (splitBlocksEquiv ht v).2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (weightSphere n T).image proj)
    (fun v hv => Finset.mem_image_of_mem proj hv)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (weightSphere n T).image proj)
    (fun v hv => Finset.mem_image_of_mem proj hv)]
  refine Finset.sum_le_sum fun key _ => ?_
  rcases key with ⟨b, vOut⟩
  by_cases hvalid : (∀ r : Fin t, b r ≤ 128 * m) ∧ (∑ r : Fin t, b r) + hammingWeight vOut = T
  · obtain ⟨hb_le, hsumT⟩ := hvalid
    let blkSph : Fin t → Finset (RMBlockVec m) := fun r =>
      Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b r)
    let box : Finset (Fin t → RMBlockVec m) := Fintype.piFinset blkSph
    have hfib_sum : ∀ G : (Fin t → RMBlockVec m) → ℝ,
        (∑ v ∈ (weightSphere n T).filter (fun v => proj v = (b, vOut)),
          G (fun r => hqcBlkSlice ht r v)) = ∑ zs ∈ box, G zs := by
      intro G
      refine Finset.sum_bij (fun v _ => (splitBlocksEquiv ht v).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro v hv
        have hv1 := Finset.mem_filter.mp hv
        have hp : proj v = (b, vOut) := hv1.2
        have hbr : (fun r => hammingWeight ((splitBlocksEquiv ht v).1 r)) = b := congrArg Prod.fst hp
        rw [Fintype.mem_piFinset]
        intro r
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hbr r⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have hvo1 : (splitBlocksEquiv ht v₁).2 = vOut := congrArg Prod.snd (Finset.mem_filter.mp hv₁).2
        have hvo2 : (splitBlocksEquiv ht v₂).2 = vOut := congrArg Prod.snd (Finset.mem_filter.mp hv₂).2
        exact (splitBlocksEquiv ht).injective (Prod.ext heq (hvo1.trans hvo2.symm))
      · intro zs hzs
        refine ⟨(splitBlocksEquiv ht).symm (zs, vOut), ?_, by simp⟩
        rw [Finset.mem_filter, weightSphere, Finset.mem_filter]
        have hzs_wt : ∀ r : Fin t, hammingWeight (zs r) = b r := fun r =>
          (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hzs) r)).2
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hammingWeight_splitBlocks ht]
          simp only [Equiv.apply_symm_apply]
          simp_rw [hzs_wt]; exact hsumT
        · dsimp only [proj]
          simp only [Equiv.apply_symm_apply]
          exact Prod.ext (funext hzs_wt) rfl
    rw [hfib_sum (fun zs => ∏ r : Fin t, fBlkVecParam m τ (zs r)),
      hfib_sum (fun zs => ∏ r : Fin t, fBlk m τ (hammingWeight (zs r)))]
    have hprod_sum : ∀ F : Fin t → RMBlockVec m → ℝ,
        (∑ zs ∈ box, ∏ r : Fin t, F r (zs r)) = ∏ r : Fin t, ∑ z ∈ blkSph r, F r z := by
      intro F
      have h1 : (∏ r : Fin t, ∑ z ∈ blkSph r, F r z) =
          ∏ r : Fin t, ∑ z : blkSph r, F r z.1 :=
        Finset.prod_congr rfl fun r _ => (Finset.sum_coe_sort (blkSph r) (fun z => F r z)).symm
      rw [h1, Fintype.prod_sum]
      symm
      refine Finset.sum_bij (fun (g : (r : Fin t) → blkSph r) _ => fun r => (g r).1) ?_ ?_ ?_
        (fun _ _ => rfl)
      · intro g _; exact Fintype.mem_piFinset.mpr fun r => (g r).2
      · intro g₁ _ g₂ _ heq; funext r; exact Subtype.ext (congrFun heq r)
      · intro zs hzs
        exact ⟨fun r => ⟨zs r, (Fintype.mem_piFinset.mp hzs) r⟩, Finset.mem_univ _, rfl⟩
    rw [hprod_sum (fun _ z => fBlkVecParam m τ z),
      hprod_sum (fun _ z => fBlk m τ (hammingWeight z))]
    refine Finset.prod_le_prod₀ (fun r _ => ?_) (fun r _ => ?_)
    · refine Finset.sum_nonneg fun z _ => ?_
      unfold fBlkVecParam
      refine le_min zero_le_one (Finset.sum_nonneg fun _ _ => ?_)
      split_ifs <;> linarith
    · have hrhs_eq : (∑ z ∈ blkSph r, fBlk m τ (hammingWeight z)) =
          (Nat.choose (128 * m) (b r) : ℝ) * fBlk m τ (b r) := by
        have hconst : ∀ z ∈ blkSph r, fBlk m τ (hammingWeight z) = fBlk m τ (b r) :=
          fun z hz => by rw [(Finset.mem_filter.mp hz).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (blkSph r).card = Nat.choose (128 * m) (b r) := by
          let eB : RMBlockVec m ≃ Vec (128 * m) :=
            Equiv.arrowCongr (rmBlockEquiv m) (Equiv.refl (ZMod 2))
          have hwt_e : ∀ z : RMBlockVec m, hammingWeight (eB z) = hammingWeight z := by
            intro z; unfold hammingWeight
            refine Finset.card_bij (fun i _ => (rmBlockEquiv m).symm i) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
            · intro i₁ _ i₂ _ h; exact (rmBlockEquiv m).symm.injective h
            · intro p hp
              refine ⟨rmBlockEquiv m p, ?_, (rmBlockEquiv m).symm_apply_apply p⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              simpa [eB] using hp
          rw [← weightSphere_card (128 * m) (b r)]
          refine Finset.card_bij (fun z _ => eB z) ?_ ?_ ?_
          · intro z hz
            rw [weightSphere, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (hwt_e z).trans (Finset.mem_filter.mp hz).2⟩
          · intro z₁ _ z₂ _ h; exact eB.injective h
          · intro v hv
            refine ⟨eB.symm v, ?_, eB.apply_symm_apply v⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have h1 := hwt_e (eB.symm v)
            rw [eB.apply_symm_apply] at h1
            exact h1.symm.trans (Finset.mem_filter.mp hv).2
        exact_mod_cast hcard
      rw [hrhs_eq]
      exact sum_rmBlock_fBlkVecParam_le (hb_le r)
  · -- Empty fiber
    have hempty : (weightSphere n T).filter (fun v => proj v = (b, vOut)) = ∅ := by
      ext v
      simp only [Finset.mem_filter, weightSphere, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hwt, hp⟩
      apply hvalid
      have hbr : (fun r => hammingWeight ((splitBlocksEquiv ht v).1 r)) = b := congrArg Prod.fst hp
      have hvo : (splitBlocksEquiv ht v).2 = vOut := congrArg Prod.snd hp
      refine ⟨fun r => ?_, ?_⟩
      · rw [← congrFun hbr r]
        have hle : hammingWeight ((splitBlocksEquiv ht v).1 r) ≤ Fintype.card (Fin m × RM7Domain) :=
          Finset.card_le_univ _
        simpa [Fintype.card_prod, card_rm7Domain, Nat.mul_comm] using hle
      · rw [← hwt, hammingWeight_splitBlocks ht, hvo]
        congr 1; refine Finset.sum_congr rfl fun r _ => (congrFun hbr r).symm
    rw [hempty, Finset.sum_empty, Finset.sum_empty]

/-- **Exact `S_n`-Model Worst-Case DFR Weight-Decomposition Bound:**
Connects `CodeGeometry.dfr_le_worst_case` directly to `∑ T, Pr[wt(Z) = T] * psiBound ... 1 T`! -/
theorem snWalk_dfr_worst_le_sum_psi {n n1 m delta w we s : ℕ} (hm : Odd m)
    (h : n1 * (128 * m) ≤ n) (ht : (delta + 1) * (128 * m) ≤ n)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg) :
    snWalkExp n w we s (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank cw e then 1 else 0) ≤
      ∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we s T * psiBound n n1 m (delta + 1) ht 1 T := by
  rw [snWalkExp_eq_weight_decomp]
  refine Finset.sum_le_sum fun T hT => ?_
  have hTle : T ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
  have hwp_nn : 0 ≤ snWalkWeightProb n w we s T :=
    snWalkExp_nonneg s (fun _ => by split_ifs <;> norm_num)
  refine mul_le_mul_of_nonneg_left ?_ hwp_nn
  unfold psiBound
  refine le_min ?_ ?_
  · calc
      unifSphereExp n T (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank cw e then 1 else 0)
          ≤ unifSphereExp n T (fun _ => 1) := unifSphereExp_mono fun _ => by split_ifs <;> norm_num
      _ = 1 := unifSphereExp_const hTle 1
  · let wT : Vec n → ℝ := fun e => if e ∈ weightSphere n T then (Nat.choose n T : ℝ)⁻¹ else 0
    have hwT : ∀ e, 0 ≤ wT e := fun e => by dsimp only [wT]; split_ifs <;> positivity
    have hsum_eq : ∀ f : Vec n → ℝ, unifSphereExp n T f = ∑ e : Vec n, wT e * f e := by
      intro f
      unfold unifSphereExp
      rw [div_eq_inv_mul, Finset.mul_sum]
      symm
      calc
        ∑ e : Vec n, wT e * f e
            = ∑ e ∈ weightSphere n T, wT e * f e :=
              (Finset.sum_subset (Finset.subset_univ _) fun e _ he => by simp [wT, he]).symm
        _ = ∑ e ∈ weightSphere n T, (Nat.choose n T : ℝ)⁻¹ * f e :=
              Finset.sum_congr rfl fun e he => by simp [wT, he]
    rw [hsum_eq]
    have hwc := dfr_le_worst_case hm (hqcBlkSlice h) delta tieRank cw wT hwT
    refine hwc.trans ?_
    calc
      ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
          ∑ e : Vec n, wT e * ∏ j ∈ J, fBlkVecWorst m (hqcBlkSlice h j e)
          = ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
              unifSphereExp n T (fun e => ∏ j ∈ J, fBlkVecParam m 1 (hqcBlkSlice h j e)) := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [← hsum_eq]
            congr 1; funext e; refine Finset.prod_congr rfl fun j _ => fBlkVecWorst_eq_param1 m _
      _ ≤ ∑ _J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
            psiBlockExp n m (delta + 1) ht 1 T :=
            Finset.sum_le_sum fun J hJ =>
              unifSphereExp_prod_fBlkVecParam_le h ht zero_le_one T
                (Finset.mem_powersetCard.mp hJ).2
      _ = (Nat.choose n1 (delta + 1) : ℝ) * psiBlockExp n m (delta + 1) ht 1 T := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]

/-- **Exact `S_n`-Model MDS Uniform-Message DFR Weight-Decomposition Bound:**
Connects `CodeGeometry.dfr_le_mds_unif_tie` directly to `∑ T, Pr[wt(Z) = T] * psiBound ... (1/2) T`! -/
theorem snWalk_dfr_mds_le_sum_psi {n n1 k m delta w we s : ℕ} (hm : Odd m)
    (h : n1 * (128 * m) ≤ n) (hdk : delta + 1 ≤ k)
    (ht : (delta + 1) * (128 * m) ≤ n)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin k → RMBlockMsg) → (Fin n1 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin k → RMBlockMsg,
      snWalkExp n w we s (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0)) /
        (256 : ℝ) ^ k ≤
      ∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we s T * psiBound n n1 m (delta + 1) ht (1 / 2) T := by
  have hdecomp :
      (∑ msg : Fin k → RMBlockMsg,
        snWalkExp n w we s (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0)) /
          (256 : ℝ) ^ k =
      ∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we s T *
          ((∑ msg : Fin k → RMBlockMsg,
            unifSphereExp n T (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0)) /
            (256 : ℝ) ^ k) := by
    simp_rw [snWalkExp_eq_weight_decomp]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hdecomp]
  refine Finset.sum_le_sum fun T hT => ?_
  have hTle : T ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
  have hwp_nn : 0 ≤ snWalkWeightProb n w we s T :=
    snWalkExp_nonneg s (fun _ => by split_ifs <;> norm_num)
  refine mul_le_mul_of_nonneg_left ?_ hwp_nn
  unfold psiBound
  refine le_min ?_ ?_
  · rw [div_le_one (by positivity)]
    calc
      (∑ msg : Fin k → RMBlockMsg,
          unifSphereExp n T (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0))
          ≤ ∑ _msg : Fin k → RMBlockMsg, (1 : ℝ) := by
            refine Finset.sum_le_sum fun msg _ => ?_
            exact (unifSphereExp_mono fun _ => by split_ifs <;> norm_num).trans
              (le_of_eq (unifSphereExp_const hTle 1))
      _ = (256 : ℝ) ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              card_rmBlockMsg, nsmul_eq_mul, mul_one]; norm_cast
  · let wT : Vec n → ℝ := fun e => if e ∈ weightSphere n T then (Nat.choose n T : ℝ)⁻¹ else 0
    have hwT : ∀ e, 0 ≤ wT e := fun e => by dsimp only [wT]; split_ifs <;> positivity
    have hsum_eq : ∀ f : Vec n → ℝ, unifSphereExp n T f = ∑ e : Vec n, wT e * f e := by
      intro f
      unfold unifSphereExp
      rw [div_eq_inv_mul, Finset.mul_sum]
      symm
      calc
        ∑ e : Vec n, wT e * f e
            = ∑ e ∈ weightSphere n T, wT e * f e :=
              (Finset.sum_subset (Finset.subset_univ _) fun e _ he => by simp [wT, he]).symm
        _ = ∑ e ∈ weightSphere n T, (Nat.choose n T : ℝ)⁻¹ * f e :=
              Finset.sum_congr rfl fun e he => by simp [wT, he]
    simp_rw [hsum_eq]
    have hmds_bd := dfr_le_mds_unif_tie hm hdk (hqcBlkSlice h) hinj hmds wT hwT
    refine hmds_bd.trans ?_
    calc
      ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
          ∑ e : Vec n, wT e * ∏ j ∈ J, fBlkVecHalf m (hqcBlkSlice h j e)
          = ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
              unifSphereExp n T (fun e => ∏ j ∈ J, fBlkVecParam m (1 / 2) (hqcBlkSlice h j e)) := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [← hsum_eq]; rfl
      _ ≤ ∑ _J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
            psiBlockExp n m (delta + 1) ht (1 / 2) T :=
            Finset.sum_le_sum fun J hJ =>
              unifSphereExp_prod_fBlkVecParam_le h ht (by norm_num) T
                (Finset.mem_powersetCard.mp hJ).2
      _ = (Nat.choose n1 (delta + 1) : ℝ) * psiBlockExp n m (delta + 1) ht (1 / 2) T := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]

/-! ### Part 2: Lemma 4.1 (Monotone Coupling & Monotonicity of `fBlk` and `psiBound`) -/

/-- Exact monotone coupling of `Unif(S_k)` to `Unif(S_{k+1})` by double counting edges
`(v, v')` with `vecSupp v ⊆ vecSupp v'`! -/
theorem unifSphereExp_mono_of_monotone {N k : ℕ} (hk : k + 1 ≤ N) {F : Vec N → ℝ}
    (hmono : ∀ v v' : Vec N, vecSupp v ⊆ vecSupp v' → F v ≤ F v') :
    unifSphereExp N k F ≤ unifSphereExp N (k + 1) F := by
  let edges : Finset (Vec N × Vec N) :=
    (weightSphere N k ×ˢ weightSphere N (k + 1)).filter (fun p => vecSupp p.1 ⊆ vecSupp p.2)
  have hdeg_out : ∀ v ∈ weightSphere N k,
      (edges.filter (fun p => p.1 = v)).card = N - k := by
    intro v hv
    have hwk : (vecSupp v).card = k := (Finset.mem_filter.mp hv).2
    have hcompl : (vecSupp v)ᶜ.card = N - k := by
      rw [Finset.card_compl, hwk, Fintype.card_fin]
    rw [← hcompl]
    symm
    refine Finset.card_bij (fun i _ => (v, indVec (insert i (vecSupp v)))) ?_ ?_ ?_
    · intro i hi
      have hni : i ∉ vecSupp v := Finset.mem_compl.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, ?_⟩, ?_⟩, rfl⟩
      · rw [weightSphere, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← vecSupp_card, vecSupp_indVec, Finset.card_insert_of_notMem hni, hwk]
      · rw [vecSupp_indVec]; exact Finset.subset_insert i (vecSupp v)
    · intro i₁ hi₁ i₂ hi₂ heq
      have hni1 : i₁ ∉ vecSupp v := Finset.mem_compl.mp hi₁
      have hni2 : i₂ ∉ vecSupp v := Finset.mem_compl.mp hi₂
      have hset : insert i₁ (vecSupp v) = insert i₂ (vecSupp v) := by
        have h2 := congrArg (fun p => vecSupp p.2) heq
        simpa [vecSupp_indVec] using h2
      have hm : i₁ ∈ insert i₂ (vecSupp v) := by rw [← hset]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h12 | hmem
      · exact h12
      · exact absurd hmem hni1
    · rintro ⟨u, v'⟩ hp
      have hp1 := Finset.mem_filter.mp hp
      have hu : u = v := hp1.2
      rw [hu] at hp1 ⊢
      have hp2 := Finset.mem_filter.mp hp1.1
      have hsub : vecSupp v ⊆ vecSupp v' := hp2.2
      have hv' : v' ∈ weightSphere N (k + 1) := (Finset.mem_product.mp hp2.1).2
      have hwk' : (vecSupp v').card = k + 1 := (Finset.mem_filter.mp hv').2
      have hsdiff : (vecSupp v' \ vecSupp v).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hsub
        omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hi_mem : i ∈ vecSupp v' \ vecSupp v := by rw [hi_eq]; exact Finset.mem_singleton_self i
      have hni : i ∉ vecSupp v := (Finset.mem_sdiff.mp hi_mem).2
      refine ⟨i, Finset.mem_compl.mpr hni, Prod.ext rfl ?_⟩
      rw [← indVec_vecSupp v']
      congr 1
      rw [← Finset.sdiff_union_of_subset hsub, hi_eq, Finset.singleton_union]
  have hdeg_in : ∀ v' ∈ weightSphere N (k + 1),
      (edges.filter (fun p => p.2 = v')).card = k + 1 := by
    intro v' hv'
    have hwk' : (vecSupp v').card = k + 1 := (Finset.mem_filter.mp hv').2
    rw [← hwk']
    symm
    refine Finset.card_bij (fun i _ => (indVec ((vecSupp v').erase i), v')) ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hv'⟩, ?_⟩, rfl⟩
      · rw [weightSphere, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← vecSupp_card, vecSupp_indVec, Finset.card_erase_of_mem hi, hwk']; omega
      · rw [vecSupp_indVec]; exact Finset.erase_subset i (vecSupp v')
    · intro i₁ hi₁ i₂ hi₂ heq
      have hset : (vecSupp v').erase i₁ = (vecSupp v').erase i₂ := by
        have h1 := congrArg (fun p => vecSupp p.1) heq
        simpa [vecSupp_indVec] using h1
      by_contra hne
      have hm : i₁ ∈ (vecSupp v').erase i₂ := Finset.mem_erase.mpr ⟨hne, hi₁⟩
      rw [← hset] at hm
      exact (Finset.mem_erase.mp hm).1 rfl
    · rintro ⟨v, u⟩ hp
      have hp1 := Finset.mem_filter.mp hp
      have hu : u = v' := hp1.2
      rw [hu] at hp1 ⊢
      have hp2 := Finset.mem_filter.mp hp1.1
      have hsub : vecSupp v ⊆ vecSupp v' := hp2.2
      have hv : v ∈ weightSphere N k := (Finset.mem_product.mp hp2.1).1
      have hwk : (vecSupp v).card = k := (Finset.mem_filter.mp hv).2
      have hsdiff : (vecSupp v' \ vecSupp v).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hsub
        omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hi_mem : i ∈ vecSupp v' \ vecSupp v := by rw [hi_eq]; exact Finset.mem_singleton_self i
      refine ⟨i, (Finset.mem_sdiff.mp hi_mem).1, Prod.ext ?_ rfl⟩
      have hset_eq : (vecSupp v').erase i = vecSupp v := by
        ext x
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hne, hx⟩
          by_contra hnv
          have hm : x ∈ vecSupp v' \ vecSupp v := Finset.mem_sdiff.mpr ⟨hx, hnv⟩
          rw [hi_eq] at hm
          exact hne (Finset.mem_singleton.mp hm)
        · intro hx
          refine ⟨fun hxi => ?_, hsub hx⟩
          subst hxi
          exact (Finset.mem_sdiff.mp hi_mem).2 hx
      rw [hset_eq, indVec_vecSupp]
  have hsum_out : (∑ p ∈ edges, F p.1) = ((N - k : ℕ) : ℝ) * ∑ v ∈ weightSphere N k, F v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := weightSphere N k)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hconst : ∀ p ∈ edges.filter (fun p => p.1 = v), F p.1 = F v := fun p hp => by
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hdeg_out v hv]
  have hsum_in : (∑ p ∈ edges, F p.2) = ((k + 1 : ℕ) : ℝ) * ∑ v' ∈ weightSphere N (k + 1), F v' := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := weightSphere N (k + 1))
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' hv' => ?_
    have hconst : ∀ p ∈ edges.filter (fun p => p.2 = v'), F p.2 = F v' := fun p hp => by
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hdeg_in v' hv']
  have hle_sum : ((N - k : ℕ) : ℝ) * ∑ v ∈ weightSphere N k, F v ≤
      ((k + 1 : ℕ) : ℝ) * ∑ v' ∈ weightSphere N (k + 1), F v' := by
    rw [← hsum_out, ← hsum_in]
    exact Finset.sum_le_sum fun p hp => hmono p.1 p.2 (Finset.mem_filter.mp hp).2
  have hcomb : ((N - k : ℕ) : ℝ) * (Nat.choose N k : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (Nat.choose N (k + 1) : ℝ) := by
    have h1 := Nat.choose_succ_right_eq N k
    exact_mod_cast (by linarith : (N - k) * Nat.choose N k = (k + 1) * Nat.choose N (k + 1))
  have hpos1 : (0 : ℝ) < (Nat.choose N k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos2 : (0 : ℝ) < (Nat.choose N (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hpos_nk : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos_k1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  unfold unifSphereExp
  rw [div_le_div_iff₀ hpos1 hpos2]
  have h1 : (∑ v ∈ weightSphere N k, F v) * (((N - k : ℕ) : ℝ) * (Nat.choose N (k + 1) : ℝ)) ≤
      (∑ v' ∈ weightSphere N (k + 1), F v') * (((k + 1 : ℕ) : ℝ) * (Nat.choose N (k + 1) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hle_sum hpos2.le
    linarith
  have h2 : (((N - k : ℕ) : ℝ) * (Nat.choose N k : ℝ)) * (∑ v' ∈ weightSphere N (k + 1), F v') =
      (((k + 1 : ℕ) : ℝ) * (Nat.choose N (k + 1) : ℝ)) * (∑ v' ∈ weightSphere N (k + 1), F v') := by
    rw [hcomb]
  have h3 : ((N - k : ℕ) : ℝ) * ((∑ v ∈ weightSphere N k, F v) * (Nat.choose N (k + 1) : ℝ)) ≤
      ((N - k : ℕ) : ℝ) * ((∑ v' ∈ weightSphere N (k + 1), F v') * (Nat.choose N k : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_left h3 hpos_nk

/-- **Lemma 4.1(a):** `fBlk m τ b` is monotone non-decreasing in `b ∈ {0, ..., 128*m}`
whenever `0 <= τ <= 1`! -/
theorem fBlk_mono {m : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (hb2 : b₂ ≤ 128 * m) :
    fBlk m τ b₁ ≤ fBlk m τ b₂ := by
  suffices hstep : ∀ b : ℕ, b + 1 ≤ 128 * m → fBlk m τ b ≤ fBlk m τ (b + 1) by
    induction hb with
    | refl => exact le_rfl
    | @step b' hle ih => exact (ih (by omega)).trans (hstep b' hb2)
  intro b hb1
  unfold fBlk
  refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let z0 : Vec (128 * m) := fun i => if i.1 < 64 * m then 1 else 0
  have hz0 : hammingWeight z0 = 64 * m := by
    unfold hammingWeight z0
    refine (Finset.card_bij (fun i hi => (⟨i.1, by
      have h1 := (Finset.mem_filter.mp hi).2; by_contra hc; simp [hc] at h1⟩ : Fin (64 * m)))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h)) ?_).trans (by simp)
    intro y _
    refine ⟨⟨y.1, by have := y.2; omega⟩, ?_, by ext; rfl⟩
    simp [y.2]
  let g : ℕ → ℝ := fun j => (if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)
  have hhyp_eq : ∀ b' : ℕ, hypExp (128 * m) (64 * m) b' g =
      unifSphereExp (128 * m) b' (fun u => g (restrictedWeight z0 u)) := by
    intro b'
    unfold unifSphereExp hypExp
    congr 1
    have hmaps : ∀ u ∈ weightSphere (128 * m) b', restrictedWeight z0 u ∈ Finset.range (b' + 1) := by
      intro u hu
      have hwu : hammingWeight u = b' := (Finset.mem_filter.mp hu).2
      have hle : restrictedWeight z0 u ≤ hammingWeight u :=
        Finset.card_le_card (fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => restrictedWeight z0 u) hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ b' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hconst : ∀ u ∈ (weightSphere (128 * m) b').filter (fun u => restrictedWeight z0 u = j),
        g (restrictedWeight z0 u) = g j := fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (card_sphere_restrictedWeight hz0 hj_le).symm
  rw [hhyp_eq b, hhyp_eq (b + 1)]
  refine unifSphereExp_mono_of_monotone hb1 fun u v huv => ?_
  have hle : restrictedWeight z0 u ≤ restrictedWeight z0 v := by
    refine Finset.card_le_card fun i hi => ?_
    have hi' := Finset.mem_filter.mp hi
    have hiu : i ∈ vecSupp u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2.2⟩
    have hiv : v i ≠ 0 := (Finset.mem_filter.mp (huv hiu)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2.1, hiv⟩
  dsimp only [g]
  split_ifs <;> first | linarith | omega

/-- **Lemma 4.1(b):** `psiBound n n1 m t ht τ T` is monotone non-decreasing in `T ∈ {0, ..., n}`! -/
theorem psiBound_mono {n n1 m t : ℕ} {ht : t * (128 * m) ≤ n} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (hT2 : T₂ ≤ n) :
    psiBound n n1 m t ht τ T₁ ≤ psiBound n n1 m t ht τ T₂ := by
  suffices hstep : ∀ T : ℕ, T + 1 ≤ n →
      psiBound n n1 m t ht τ T ≤ psiBound n n1 m t ht τ (T + 1) by
    induction hT with
    | refl => exact le_rfl
    | @step T' hle ih => exact (ih (by omega)).trans (hstep T' hT2)
  intro T hT1
  unfold psiBound psiBlockExp
  refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine unifSphereExp_mono_of_monotone hT1 fun u v huv => ?_
  refine Finset.prod_le_prod₀ (fun r _ => fBlk_nonneg hτ0 _) fun r _ => ?_
  have hwt_le : hammingWeight (hqcBlkSlice ht r u) ≤ hammingWeight (hqcBlkSlice ht r v) := by
    refine Finset.card_le_card fun p hp => ?_
    have hpu : hqcBlkCoord ht r p ∈ vecSupp u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (huv hpu)).2⟩
  have hwt_bd : hammingWeight (hqcBlkSlice ht r v) ≤ 128 * m := by
    have hle : hammingWeight (hqcBlkSlice ht r v) ≤ Fintype.card (Fin m × RM7Domain) :=
      Finset.card_le_univ _
    simpa [Fintype.card_prod, card_rm7Domain, Nat.mul_comm] using hle
  exact fBlk_mono hτ0 hτ1 hwt_le hwt_bd

/-! ### Part 3: Binomial Mode & Theorem 4.4 (Saddlepoint-Tilted `p_max` Factorization) -/

/-- Exact Binomial mode lemma: any `rStar ≤ N` satisfying the adjacent ratio inequalities
maximizes `binomPMF N q r` over all `r ≤ N`! -/
theorem binom_mode_max {N rStar : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hrStar : rStar ≤ N)
    (hleft : ((N - rStar + 1 : ℕ) : ℝ) * q ≥ (rStar : ℝ) * (1 - q))
    (hright : ((N - rStar : ℕ) : ℝ) * q ≤ ((rStar + 1 : ℕ) : ℝ) * (1 - q)) :
    ∀ r ≤ N, binomPMF N q r ≤ binomPMF N q rStar := by
  have hstep_rel : ∀ r : ℕ, r < N →
      ((r + 1 : ℕ) : ℝ) * (1 - q) * binomPMF N q (r + 1) =
        ((N - r : ℕ) : ℝ) * q * binomPMF N q r := by
    intro r hr
    unfold binomPMF
    have hcomb : ((r + 1 : ℕ) : ℝ) * (Nat.choose N (r + 1) : ℝ) =
        ((N - r : ℕ) : ℝ) * (Nat.choose N r : ℝ) := by
      have h1 := Nat.choose_succ_right_eq N r
      exact_mod_cast (by linarith : (r + 1) * Nat.choose N (r + 1) = (N - r) * Nat.choose N r)
    have hsub : N - r = (N - (r + 1)) + 1 := by omega
    have hpow : (1 - q) ^ (N - r) = (1 - q) ^ (N - (r + 1)) * (1 - q) := by
      rw [hsub, pow_succ]
    rw [pow_succ q r, hpow]
    calc
      ((r + 1 : ℕ) : ℝ) * (1 - q) * ((Nat.choose N (r + 1) : ℝ) * (q ^ r * q) * (1 - q) ^ (N - (r + 1)))
          = (((r + 1 : ℕ) : ℝ) * (Nat.choose N (r + 1) : ℝ)) *
              (q ^ r * q * (1 - q) ^ (N - (r + 1)) * (1 - q)) := by ring
      _ = (((N - r : ℕ) : ℝ) * (Nat.choose N r : ℝ)) *
              (q ^ r * q * (1 - q) ^ (N - (r + 1)) * (1 - q)) := by rw [hcomb]
      _ = _ := by ring
  have hinc : ∀ r : ℕ, r < rStar → binomPMF N q r ≤ binomPMF N q (r + 1) := by
    intro r hr
    have hrel := hstep_rel r (lt_of_lt_of_le hr hrStar)
    have hpos : 0 < ((r + 1 : ℕ) : ℝ) * (1 - q) := by
      have : 0 < 1 - q := by linarith
      positivity
    have hcmp : ((r + 1 : ℕ) : ℝ) * (1 - q) ≤ ((N - r : ℕ) : ℝ) * q := by
      have h1 : ((r + 1 : ℕ) : ℝ) ≤ (rStar : ℝ) := by exact_mod_cast hr
      have h2 : ((N - rStar + 1 : ℕ) : ℝ) ≤ ((N - r : ℕ) : ℝ) := by exact_mod_cast (by omega : N - rStar + 1 ≤ N - r)
      have h1q : 0 < 1 - q := by linarith
      nlinarith
    have hpmf_nn : 0 ≤ binomPMF N q r := by
      unfold binomPMF
      have h1q : 0 ≤ 1 - q := by linarith
      positivity
    nlinarith
  have hdec : ∀ r : ℕ, rStar ≤ r → r < N → binomPMF N q (r + 1) ≤ binomPMF N q r := by
    intro r hr hrN
    have hrel := hstep_rel r hrN
    have hpos : 0 < ((r + 1 : ℕ) : ℝ) * (1 - q) := by
      have : 0 < 1 - q := by linarith
      positivity
    have hcmp : ((N - r : ℕ) : ℝ) * q ≤ ((r + 1 : ℕ) : ℝ) * (1 - q) := by
      have h1 : ((rStar + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : rStar + 1 ≤ r + 1)
      have h2 : ((N - r : ℕ) : ℝ) ≤ ((N - rStar : ℕ) : ℝ) := by exact_mod_cast (by omega : N - r ≤ N - rStar)
      have h1q : 0 < 1 - q := by linarith
      nlinarith
    have hpmf_nn : 0 ≤ binomPMF N q r := by
      unfold binomPMF
      have h1q : 0 ≤ 1 - q := by linarith
      positivity
    nlinarith
  intro r hrN
  rcases le_total r rStar with hle | hge
  · suffices ∀ d : ℕ, d ≤ rStar → binomPMF N q (rStar - d) ≤ binomPMF N q rStar by
      simpa [Nat.sub_sub_self hle] using this (rStar - r) (Nat.sub_le rStar r)
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 : binomPMF N q (rStar - (d + 1)) ≤ binomPMF N q (rStar - (d + 1) + 1) :=
        hinc (rStar - (d + 1)) (by omega)
      have h2 : rStar - (d + 1) + 1 = rStar - d := by omega
      rw [h2] at h1
      exact h1.trans (ih (by omega))
  · induction hge with
    | refl => exact le_rfl
    | @step m hrm ih => exact (hdec m hrm (by omega)).trans (ih (by omega))

/-- **Theorem 4.4 (3-Line Saddlepoint-Tilted `p_max` Factorization):**
For `t * (128 * m) <= n`, `N_out = n - t * (128 * m)`, `T <= n`, `0 < q < 1`, and mode `rStar`
of `Bin(N_out, q)`:
`psiBlockExp n m t ht τ T <= (binomPMF N_out q rStar / binomPMF n q T) * (binomExp (128 * m) q (fBlk m τ))^t`! -/
theorem psiBlockExp_le_saddlepoint_pmax {n m t : ℕ} (ht : t * (128 * m) ≤ n)
    {τ : ℝ} (hτ : 0 ≤ τ) {T rStar : ℕ} (hT : T ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hmode : ∀ r ≤ n - t * (128 * m), binomPMF (n - t * (128 * m)) q r ≤ binomPMF (n - t * (128 * m)) q rStar) :
    psiBlockExp n m t ht τ T ≤
      (binomPMF (n - t * (128 * m)) q rStar / binomPMF n q T) *
        (binomExp (128 * m) q (fBlk m τ)) ^ t := by
  set Nb := 128 * m
  set Nout := n - t * Nb
  have h1q : 0 < 1 - q := by linarith
  have hpmf_pos : 0 < binomPMF n q T := by
    unfold binomPMF
    have hc : 0 < (Nat.choose n T : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hT)
    positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpmf_pos]
  -- Left side: `psiBlockExp * binomPMF n q T = ∑ v ∈ S_T, q^T (1-q)^(n-T) * prod fBlk(wt v_r)`
  have hlhs : psiBlockExp n m t ht τ T * binomPMF n q T =
      ∑ v ∈ weightSphere n T,
        q ^ (hammingWeight v) * (1 - q) ^ (n - hammingWeight v) *
          ∏ r : Fin t, fBlk m τ (hammingWeight (hqcBlkSlice ht r v)) := by
    unfold psiBlockExp unifSphereExp binomPMF
    have hc_ne : (Nat.choose n T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hT).ne'
    have hmul : (∑ v ∈ weightSphere n T, ∏ r : Fin t, fBlk m τ (hammingWeight (hqcBlkSlice ht r v))) /
        (Nat.choose n T : ℝ) * ((Nat.choose n T : ℝ) * q ^ T * (1 - q) ^ (n - T)) =
        (q ^ T * (1 - q) ^ (n - T)) *
          ∑ v ∈ weightSphere n T, ∏ r : Fin t, fBlk m τ (hammingWeight (hqcBlkSlice ht r v)) := by
      field_simp [hc_ne]
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hwt : hammingWeight v = T := (Finset.mem_filter.mp hv).2
    rw [hwt]
  rw [hlhs]
  -- Pull back along `splitBlocksEquiv ht : Vec n ≃ (Fin t → RMBlockVec m) × Vec Nout`
  let bernIn : (Fin t → RMBlockVec m) → ℝ := fun zs =>
    ∏ r : Fin t, (q ^ (hammingWeight (zs r)) * (1 - q) ^ (Nb - hammingWeight (zs r)) *
      fBlk m τ (hammingWeight (zs r)))
  let bernOut : Vec Nout → ℝ := fun vo => q ^ (hammingWeight vo) * (1 - q) ^ (Nout - hammingWeight vo)
  have hsplit_sum :
      (∑ v ∈ weightSphere n T,
        q ^ (hammingWeight v) * (1 - q) ^ (n - hammingWeight v) *
          ∏ r : Fin t, fBlk m τ (hammingWeight (hqcBlkSlice ht r v))) =
      ∑ zs : Fin t → RMBlockVec m,
        bernIn zs *
          ∑ vo ∈ (Finset.univ : Finset (Vec Nout)).filter
            (fun vo => (∑ r : Fin t, hammingWeight (zs r)) + hammingWeight vo = T), bernOut vo := by
    have hfilt : (∑ v ∈ weightSphere n T,
        q ^ (hammingWeight v) * (1 - q) ^ (n - hammingWeight v) *
          ∏ r : Fin t, fBlk m τ (hammingWeight (hqcBlkSlice ht r v))) =
        ∑ p : (Fin t → RMBlockVec m) × Vec Nout,
          if (∑ r : Fin t, hammingWeight (p.1 r)) + hammingWeight p.2 = T then
            bernIn p.1 * bernOut p.2
          else 0 := by
      have hfilt_lhs : (∑ v ∈ weightSphere n T,
          q ^ (hammingWeight v) * (1 - q) ^ (n - hammingWeight v) *
            ∏ r : Fin t, fBlk m τ (hammingWeight (hqcBlkSlice ht r v))) =
          ∑ v : Vec n, if hammingWeight v = T then
            q ^ (hammingWeight v) * (1 - q) ^ (n - hammingWeight v) *
              ∏ r : Fin t, fBlk m τ (hammingWeight (hqcBlkSlice ht r v))
          else 0 := by
        rw [weightSphere, Finset.sum_filter]
      rw [hfilt_lhs, ← Equiv.sum_comp (splitBlocksEquiv ht).symm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hwt_p : hammingWeight ((splitBlocksEquiv ht).symm p) =
          (∑ r : Fin t, hammingWeight (p.1 r)) + hammingWeight p.2 := by
        rw [hammingWeight_splitBlocks ht, Equiv.apply_symm_apply]
      have hslice_p : ∀ r : Fin t, hqcBlkSlice ht r ((splitBlocksEquiv ht).symm p) = p.1 r := fun r =>
        congrFun (congrArg Prod.fst ((splitBlocksEquiv ht).apply_symm_apply p)) r
      rw [hwt_p]
      split_ifs with hsumT
      · simp_rw [hslice_p]
        dsimp only [bernIn, bernOut]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          Finset.prod_pow_eq_pow_sum]
        have hsum_comp : (∑ r : Fin t, (Nb - hammingWeight (p.1 r))) + (Nout - hammingWeight p.2) =
            n - ((∑ r : Fin t, hammingWeight (p.1 r)) + hammingWeight p.2) := by
          have hbr_le : ∀ r : Fin t, hammingWeight (p.1 r) ≤ Nb := fun r => by
            have hle : hammingWeight (p.1 r) ≤ Fintype.card (Fin m × RM7Domain) := Finset.card_le_univ _
            simpa [Nb, Fintype.card_prod, card_rm7Domain, Nat.mul_comm] using hle
          have hvo_le : hammingWeight p.2 ≤ Nout := by
            rw [← vecSupp_card]; simpa using Finset.card_le_univ (vecSupp p.2)
          have hsum_add : (∑ r : Fin t, (Nb - hammingWeight (p.1 r))) + (∑ r : Fin t, hammingWeight (p.1 r)) =
              t * Nb := by
            rw [← Finset.sum_add_distrib]
            have hconst : ∀ r : Fin t, (Nb - hammingWeight (p.1 r)) + hammingWeight (p.1 r) = Nb :=
              fun r => Nat.sub_add_cancel (hbr_le r)
            simp [hconst]
          omega
        rw [pow_add, ← hsum_comp, pow_add]
        ring
      · rfl
    rw [hfilt, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun zs _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hsplit_sum]
  -- Bound the inner `vo` sum by `binomPMF Nout q rStar`!
  have hinner_le : ∀ zs : Fin t → RMBlockVec m,
      (∑ vo ∈ (Finset.univ : Finset (Vec Nout)).filter
          (fun vo => (∑ r : Fin t, hammingWeight (zs r)) + hammingWeight vo = T), bernOut vo) ≤
        binomPMF Nout q rStar := by
    intro zs
    set S := ∑ r : Fin t, hammingWeight (zs r)
    by_cases hST : S ≤ T ∧ T - S ≤ Nout
    · have hfilt_eq : (Finset.univ : Finset (Vec Nout)).filter
          (fun vo => S + hammingWeight vo = T) = weightSphere Nout (T - S) := by
        ext vo; simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightSphere]; omega
      rw [hfilt_eq]
      have hconst : ∀ vo ∈ weightSphere Nout (T - S),
          bernOut vo = q ^ (T - S) * (1 - q) ^ (Nout - (T - S)) := fun vo hvo => by
        dsimp only [bernOut]; rw [(Finset.mem_filter.mp hvo).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, weightSphere_card, nsmul_eq_mul, ← mul_assoc]
      exact hmode (T - S) hST.2
    · have hempty : (Finset.univ : Finset (Vec Nout)).filter
          (fun vo => S + hammingWeight vo = T) = ∅ := by
        ext vo
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hsum
        have hvo_le : hammingWeight vo ≤ Nout := by
          rw [← vecSupp_card]; simpa using Finset.card_le_univ (vecSupp vo)
        omega
      rw [hempty, Finset.sum_empty]
      unfold binomPMF; positivity
  have hbernIn_nn : ∀ zs : Fin t → RMBlockVec m, 0 ≤ bernIn zs := fun zs =>
    Finset.prod_nonneg fun r _ =>
      mul_nonneg (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg h1q.le _))
        (fBlk_nonneg hτ (hammingWeight (zs r)))
  -- Factor `∑ zs, bernIn zs = (binomExp Nb q (fBlk m τ))^t`!
  have hfactor : (∑ zs : Fin t → RMBlockVec m, bernIn zs) = (binomExp Nb q (fBlk m τ)) ^ t := by
    dsimp only [bernIn]
    rw [(Fintype.prod_sum (fun (_ : Fin t) (z : RMBlockVec m) =>
      q ^ (hammingWeight z) * (1 - q) ^ (Nb - hammingWeight z) * fBlk m τ (hammingWeight z))).symm,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    -- Show `∑ z : RMBlockVec m, q^(wt z) * (1-q)^(Nb - wt z) * fBlk(wt z) = binomExp Nb q (fBlk m τ)`
    let eB : RMBlockVec m ≃ Vec Nb := Equiv.arrowCongr (rmBlockEquiv m) (Equiv.refl (ZMod 2))
    have hwt_e : ∀ z : RMBlockVec m, hammingWeight (eB z) = hammingWeight z := by
      intro z; unfold hammingWeight
      refine Finset.card_bij (fun i _ => (rmBlockEquiv m).symm i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact (rmBlockEquiv m).symm.injective h
      · intro p hp
        refine ⟨rmBlockEquiv m p, ?_, (rmBlockEquiv m).symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; simpa [eB] using hp
    have hsum_v : (∑ z : RMBlockVec m, q ^ (hammingWeight z) * (1 - q) ^ (Nb - hammingWeight z) *
        fBlk m τ (hammingWeight z)) =
        ∑ v : Vec Nb, q ^ (hammingWeight v) * (1 - q) ^ (Nb - hammingWeight v) *
          fBlk m τ (hammingWeight v) := by
      rw [← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun z _ => by rw [hwt_e z]
    rw [hsum_v]
    have hmaps : ∀ v : Vec Nb, hammingWeight v ∈ Finset.range (Nb + 1) := fun v => by
      have hle : hammingWeight v ≤ Nb := by
        rw [← vecSupp_card]; simpa using Finset.card_le_univ (vecSupp v)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Vec Nb => hammingWeight v) (fun v _ => hmaps v)]
    unfold binomExp binomPMF
    refine Finset.sum_congr rfl fun b _ => ?_
    have hconst : ∀ v ∈ Finset.univ.filter (fun v : Vec Nb => hammingWeight v = b),
        q ^ (hammingWeight v) * (1 - q) ^ (Nb - hammingWeight v) * fBlk m τ (hammingWeight v) =
        q ^ b * (1 - q) ^ (Nb - b) * fBlk m τ b := fun v hv => by rw [(Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun v : Vec Nb => hammingWeight v = b)).card = Nat.choose Nb b :=
      weightSphere_card Nb b
    rw [hcard]; ring
  calc
    ∑ zs : Fin t → RMBlockVec m,
        bernIn zs *
          ∑ vo ∈ (Finset.univ : Finset (Vec Nout)).filter
            (fun vo => (∑ r : Fin t, hammingWeight (zs r)) + hammingWeight vo = T), bernOut vo
        ≤ ∑ zs : Fin t → RMBlockVec m, bernIn zs * binomPMF Nout q rStar :=
          Finset.sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left (hinner_le zs) (hbernIn_nn zs)
    _ = binomPMF Nout q rStar * ∑ zs : Fin t → RMBlockVec m, bernIn zs := by
          rw [← Finset.sum_mul, mul_comm]
    _ = binomPMF Nout q rStar * (binomExp Nb q (fBlk m τ)) ^ t := by rw [hfactor]

/-! ### Part 4: Theorem 4.5 (Robbins' Stirling Ratio: Zero `pi`, Zero Large Factorials!) -/

/-- **Robbins' Sharp Upper Bound on `log(m!)`:**
For every `m >= 1`,
`log (m!) <= m * log m - m + log m / 2 + log (2 * pi) / 2 + 1 / (12 * m)`.
Derived cleanly from Mathlib's `Stirling.log_stirlingSeq_sdiff_le` and `tendsto_stirlingSeq_sqrt_pi`! -/
theorem robbins_log_factorial_upper {m : ℕ} (hm : 0 < m) :
    Real.log (Nat.factorial m : ℝ) ≤
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log (m : ℝ) / 2 +
        Real.log (2 * Real.pi) / 2 + 1 / (12 * (m : ℝ)) := by
  have htele : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + N)) ≤
        1 / (12 * (m : ℝ)) := by
    intro N
    let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (m + k))
    let g : ℕ → ℝ := fun k => 1 / (12 * ((m + k : ℕ) : ℝ))
    have hstep : ∀ k ∈ Finset.range N, f k - f (k + 1) ≤ g k - g (k + 1) := by
      intro k _
      have h1 := Stirling.log_stirlingSeq_sdiff_le (m + k)
      have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmk1_pos : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_eq : 1 / (12 * ((m + k : ℕ) : ℝ) * (((m + k : ℕ) : ℝ) + 1)) =
          1 / (12 * ((m + k : ℕ) : ℝ)) - 1 / (12 * ((m + (k + 1) : ℕ) : ℝ)) := by
        push_cast; field_simp [hmk_pos.ne']; ring
      have heq_idx : m + k + 1 = m + (k + 1) := by omega
      dsimp only [f, g]
      rw [← heq_idx]
      exact h1.trans (le_of_eq (by simpa [heq_idx] using hdiff_eq))
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    simp only [f, g, Nat.add_zero] at hsum
    have hgnn : 0 ≤ 1 / (12 * ((m + N : ℕ) : ℝ)) := by positivity
    linarith
  have htend_seq : Filter.Tendsto (fun N : ℕ => Stirling.stirlingSeq (m + N))
      Filter.atTop (nhds (Real.sqrt Real.pi)) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat m)
    simpa [Function.comp_def, Nat.add_comm] using h1
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have htend_log : Filter.Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq (m + N)))
      Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log hsqrt_pos.ne').tendsto.comp htend_seq
  have hlim : Real.log (Stirling.stirlingSeq m) - 1 / (12 * (m : ℝ)) ≤
      Real.log (Real.sqrt Real.pi) :=
    ge_of_tendsto htend_log (Filter.Eventually.of_forall fun N => by linarith [htele N])
  have hform := Stirling.log_stirlingSeq_formula m
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_div : Real.log ((m : ℝ) / Real.exp 1) = Real.log (m : ℝ) - 1 := by
    rw [Real.log_div hmR.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) hmR.ne'
  have hlog_2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_pos.ne'
  have hlog_sqrt : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 := Real.log_sqrt Real.pi_pos.le
  rw [hform, hlog_div, hlog_2m] at hlim
  rw [hlog_sqrt] at hlim
  rw [hlog_2pi]
  linarith

/-- Gibbs' inequality: binary KL divergence `p * log(p/q) + (1-p) * log((1-p)/(1-q)) >= 0`. -/
lemma kl_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos h1q h1p)
  have hl1 : Real.log (q / p) = -Real.log (p / q) := by
    rw [← Real.log_inv, inv_div]
  have hl2 : Real.log ((1 - q) / (1 - p)) = -Real.log ((1 - p) / (1 - q)) := by
    rw [← Real.log_inv, inv_div]
  rw [hl1] at h1
  rw [hl2] at h2
  have hm1 : p * (-Real.log (p / q)) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h1 hp0.le
  have hm2 : (1 - p) * (-Real.log ((1 - p) / (1 - q))) ≤ (1 - p) * ((1 - q) / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left h2 h1p.le
  have hsum_zero : p * (q / p - 1) + (1 - p) * ((1 - q) / (1 - p) - 1) = 0 := by
    field_simp [hp0.ne', h1p.ne']; ring
  linarith

/-- **Theorem 4.5 (Robbins' Stirling Ratio: Zero `pi`, Zero Large Factorials):**
For `1 <= rStar < Nout`, `1 <= T < n`, and `0 < q < 1`:
`log (binomPMF Nout q rStar / binomPMF n q T)` is upper-bounded purely by elementary `Real.log`
terms and `1/(12*Nout) + 1/(12*T) + 1/(12*(n-T))`, with `log(2*pi)/2` canceling identically! -/
theorem robbins_binom_ratio_le {Nout rStar n T : ℕ} {q : ℝ}
    (hr0 : 0 < rStar) (hr1 : rStar < Nout) (hT0 : 0 < T) (hT1 : T < n)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Real.log (binomPMF Nout q rStar / binomPMF n q T) ≤
      (Real.log (Nout : ℝ) - Real.log (rStar : ℝ) - Real.log ((Nout - rStar : ℕ) : ℝ) -
        Real.log (n : ℝ) + Real.log (T : ℝ) + Real.log ((n - T : ℕ) : ℝ)) / 2 +
      1 / (12 * (Nout : ℝ)) + 1 / (12 * (T : ℝ)) + 1 / (12 * ((n - T : ℕ) : ℝ)) +
      (T : ℝ) * Real.log ((T : ℝ) / ((n : ℝ) * q)) +
      ((n - T : ℕ) : ℝ) * Real.log (((n - T : ℕ) : ℝ) / ((n : ℝ) * (1 - q))) := by
  have h1q : 0 < 1 - q := by linarith
  have hNout_pos : 0 < Nout := by omega
  have hNr_pos : 0 < Nout - rStar := by omega
  have hn_pos : 0 < n := by omega
  have hnT_pos : 0 < n - T := by omega
  have hNoutR : (0 : ℝ) < (Nout : ℝ) := Nat.cast_pos.mpr hNout_pos
  have hrR : (0 : ℝ) < (rStar : ℝ) := Nat.cast_pos.mpr hr0
  have hNrR : (0 : ℝ) < ((Nout - rStar : ℕ) : ℝ) := Nat.cast_pos.mpr hNr_pos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT0
  have hnTR : (0 : ℝ) < ((n - T : ℕ) : ℝ) := Nat.cast_pos.mpr hnT_pos
  -- Expand log of both Binomial PMFs via factorials
  have hlog_pmf : ∀ (M k : ℕ), 0 < k → k < M →
      Real.log (binomPMF M q k) =
        Real.log (Nat.factorial M : ℝ) - Real.log (Nat.factorial k : ℝ) -
          Real.log (Nat.factorial (M - k) : ℝ) +
          (k : ℝ) * Real.log q + ((M - k : ℕ) : ℝ) * Real.log (1 - q) := by
    intro M k hk0 hkM
    unfold binomPMF
    have hch : (Nat.choose M k : ℝ) =
        (Nat.factorial M : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (M - k) : ℝ)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hkM.le
      have h1R : (Nat.choose M k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (M - k) : ℝ) =
          (Nat.factorial M : ℝ) := by exact_mod_cast h1
      have hne1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hne2 : (Nat.factorial (M - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff (mul_ne_zero hne1 hne2), ← mul_assoc]; exact h1R
    have hch_pos : (0 : ℝ) < (Nat.choose M k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkM.le)
    rw [Real.log_mul (mul_pos hch_pos (pow_pos hq0 k)).ne' (pow_pos h1q _).ne',
      Real.log_mul hch_pos.ne' (pow_pos hq0 k).ne', hch,
      Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      Real.log_pow, Real.log_pow]
    ring
  have hpmf1_pos : 0 < binomPMF Nout q rStar := by
    unfold binomPMF; have := Nat.choose_pos hr1.le; positivity
  have hpmf2_pos : 0 < binomPMF n q T := by
    unfold binomPMF; have := Nat.choose_pos hT1.le; positivity
  rw [Real.log_div hpmf1_pos.ne' hpmf2_pos.ne', hlog_pmf Nout rStar hr0 hr1, hlog_pmf n T hT0 hT1]
  -- Apply Robbins' upper bound to `+` factorials (`Nout`, `T`, `n - T`) and Stirling's lower bound to `-` factorials (`rStar`, `Nout - rStar`, `n`)!
  have hu1 := robbins_log_factorial_upper hNout_pos
  have hu2 := robbins_log_factorial_upper hT0
  have hu3 := robbins_log_factorial_upper hnT_pos
  have hl1 := Stirling.le_log_factorial_stirling hr0.ne'
  have hl2 := Stirling.le_log_factorial_stirling hNr_pos.ne'
  have hl3 := Stirling.le_log_factorial_stirling hn_pos.ne'
  -- Apply Gibbs' inequality to the numerator KL term:
  have hp_lt1 : (rStar : ℝ) / (Nout : ℝ) < 1 := (div_lt_one hNoutR).mpr (by exact_mod_cast hr1)
  have hgibbs := kl_nonneg (div_pos hrR hNoutR) hp_lt1 hq0 hq1
  have h1sub_p : 1 - (rStar : ℝ) / (Nout : ℝ) = ((Nout - rStar : ℕ) : ℝ) / (Nout : ℝ) := by
    rw [Nat.cast_sub hr1.le]; field_simp [hNoutR.ne']
  have hgibbs_mul : 0 ≤ (rStar : ℝ) * Real.log ((rStar : ℝ) / ((Nout : ℝ) * q)) +
      ((Nout - rStar : ℕ) : ℝ) * Real.log (((Nout - rStar : ℕ) : ℝ) / ((Nout : ℝ) * (1 - q))) := by
    have hmul := mul_nonneg hNoutR.le hgibbs
    rw [h1sub_p] at hmul
    have hsimp : (Nout : ℝ) * ((rStar : ℝ) / (Nout : ℝ) * Real.log ((rStar : ℝ) / (Nout : ℝ) / q) +
        ((Nout - rStar : ℕ) : ℝ) / (Nout : ℝ) * Real.log (((Nout - rStar : ℕ) : ℝ) / (Nout : ℝ) / (1 - q))) =
        (rStar : ℝ) * Real.log ((rStar : ℝ) / ((Nout : ℝ) * q)) +
        ((Nout - rStar : ℕ) : ℝ) * Real.log (((Nout - rStar : ℕ) : ℝ) / ((Nout : ℝ) * (1 - q))) := by
      rw [div_div, div_div]
      field_simp [hNoutR.ne']
    rwa [hsimp] at hmul
  -- Expand all 4 KL logarithms
  have hkl1 : Real.log ((rStar : ℝ) / ((Nout : ℝ) * q)) =
      Real.log (rStar : ℝ) - Real.log (Nout : ℝ) - Real.log q := by
    rw [Real.log_div hrR.ne' (mul_pos hNoutR hq0).ne', Real.log_mul hNoutR.ne' hq0.ne']; ring
  have hkl2 : Real.log (((Nout - rStar : ℕ) : ℝ) / ((Nout : ℝ) * (1 - q))) =
      Real.log ((Nout - rStar : ℕ) : ℝ) - Real.log (Nout : ℝ) - Real.log (1 - q) := by
    rw [Real.log_div hNrR.ne' (mul_pos hNoutR h1q).ne', Real.log_mul hNoutR.ne' h1q.ne']; ring
  have hkl3 : Real.log ((T : ℝ) / ((n : ℝ) * q)) =
      Real.log (T : ℝ) - Real.log (n : ℝ) - Real.log q := by
    rw [Real.log_div hTR.ne' (mul_pos hnR hq0).ne', Real.log_mul hnR.ne' hq0.ne']; ring
  have hkl4 : Real.log (((n - T : ℕ) : ℝ) / ((n : ℝ) * (1 - q))) =
      Real.log ((n - T : ℕ) : ℝ) - Real.log (n : ℝ) - Real.log (1 - q) := by
    rw [Real.log_div hnTR.ne' (mul_pos hnR h1q).ne', Real.log_mul hnR.ne' h1q.ne']; ring
  have hNout_sum : (rStar : ℝ) + ((Nout - rStar : ℕ) : ℝ) = (Nout : ℝ) := by
    rw [Nat.cast_sub hr1.le]; ring
  have hn_sum : (T : ℝ) + ((n - T : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_sub hT1.le]; ring
  rw [hkl1, hkl2] at hgibbs_mul
  rw [hkl3, hkl4]
  have hNout_mul : (rStar : ℝ) * Real.log (Nout : ℝ) + ((Nout - rStar : ℕ) : ℝ) * Real.log (Nout : ℝ) =
      (Nout : ℝ) * Real.log (Nout : ℝ) := by rw [← add_mul, hNout_sum]
  have hn_mul : (T : ℝ) * Real.log (n : ℝ) + ((n - T : ℕ) : ℝ) * Real.log (n : ℝ) =
      (n : ℝ) * Real.log (n : ℝ) := by rw [← add_mul, hn_sum]
  linarith

end HqcDfr
