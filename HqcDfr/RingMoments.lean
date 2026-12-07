module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import HqcDfr.RingBasic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HqcDfr.RingMoments: Theorem 3.3 (`AGL(1, F_n)`, Cycle-Run Bijection & Strict Negative Covariance)

All theorems in this module hold **100% unconditionally** for the exact unmodified HQC cyclic ring
distribution `e' = x * r2 + y * r1 + e ∈ F_2[X] / (X^n - 1)`:
1. **`agl_overlap_invariance`:** `AGL(1, ZMod n)` 2-transitivity for prime `n`.
2. **`cycle_run_card`:** Exact cycle-run counting identity via Pascal-triangle recurrence
   `r * |{x ∈ S_w(n) : λ_1(x) = lam}| = n * C(w-1, r-1) * C(n-w-1, r-1)`.
3. **`exact_pairwise_cov`:** Exact rational formula for `Cov(e'_i, e'_j)` for all `i ≠ j`.
4. **`cov_neg_hqc128`, `cov_neg_hqc192`, `cov_neg_hqc256`:** Certified strict negative pairwise
   covariance `Cov(e'_i, e'_j) < 0` on all three official NIST Round-4 parameter sets.
-/

@[expose] public section

namespace HqcDfr

open scoped BigOperators

/-! ### Part 1: Cyclic Overlap & `AGL(1, ZMod n)` 2-Transitivity -/

/-- Cyclic shift overlap `λ_d(x) = |{k ∈ ZMod n : x k ≠ 0 ∧ x (k + d) ≠ 0}|`. -/
def cyclicOverlap {n : ℕ} [NeZero n] (x : PolyRing n) (d : ZMod n) : ℕ :=
  (Finset.univ.filter (fun k : ZMod n => x k ≠ 0 ∧ x (k + d) ≠ 0)).card

lemma polyWeight_diff_shift_rev {n : ℕ} [NeZero n] (x : PolyRing n) (i j : ZMod n) :
    polyWeight (fun k : ZMod n => x (i - k) + x (j - k)) =
      2 * polyWeight x - 2 * cyclicOverlap x (j - i) := by
  let S1 : Finset (ZMod n) := Finset.univ.filter (fun k : ZMod n => x (i - k) ≠ 0)
  let S2 : Finset (ZMod n) := Finset.univ.filter (fun k : ZMod n => x (j - k) ≠ 0)
  have hS1 : S1.card = polyWeight x := polyWeight_shift_rev x i
  have hS2 : S2.card = polyWeight x := polyWeight_shift_rev x j
  have hInter : (S1 ∩ S2).card = cyclicOverlap x (j - i) := by
    unfold cyclicOverlap
    refine Finset.card_bij (fun k _ => i - k) ?_ ?_ ?_
    · intro k hk
      simp only [S1, S2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨hk.1, ?_⟩
      simpa [show i - k + (j - i) = j - k by ring] using hk.2
    · intro k₁ _ k₂ _ h; exact sub_right_injective h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨i - u, ?_, sub_sub_cancel i u⟩
      simp only [S1, S2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simpa [sub_sub_cancel] using hu.1, ?_⟩
      simpa [show j - (i - u) = u + (j - i) by ring] using hu.2
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hSupp : polySupp (fun k : ZMod n => x (i - k) + x (j - k)) = (S1 \ S2) ∪ (S2 \ S1) := by
    ext k
    simp only [polySupp, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff]
    rcases zmod2_cases (x (i - k)) with h1 | h1 <;> rcases zmod2_cases (x (j - k)) with h2 | h2 <;>
      simp [h1, h2, h11]
  have hdisj : Disjoint (S1 \ S2) (S2 \ S1) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    exact (Finset.mem_sdiff.mp hk1).2 (Finset.mem_sdiff.mp hk2).1
  have hc1 : (S1 \ S2).card + (S1 ∩ S2).card = S1.card := Finset.card_sdiff_add_card_inter S1 S2
  have hc2 : (S2 \ S1).card + (S1 ∩ S2).card = S2.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter S2 S1
  unfold polyWeight
  rw [hSupp, Finset.card_union_of_disjoint hdisj]
  have hS1' : S1.card = (polySupp x).card := hS1
  have hS2' : S2.card = (polySupp x).card := hS2
  have hle : cyclicOverlap x (j - i) ≤ (polySupp x).card := by
    rw [← hInter, ← hS1']; exact Finset.card_le_card Finset.inter_subset_left
  change (S1 \ S2).card + (S2 \ S1).card = 2 * (polySupp x).card - 2 * cyclicOverlap x (j - i)
  omega

/-- **`AGL(1, ZMod n)` 2-Transitivity Invariance:**
For prime `n` and ANY `d ≠ 0` in `ZMod n`, the distribution of `cyclicOverlap x d` on `polySphere n w`
equals the distribution of `cyclicOverlap x 1`! -/
theorem agl_overlap_invariance {n w : ℕ} [Fact (Nat.Prime n)] {d : ZMod n} (hd : d ≠ 0)
    (g : ℕ → ℝ) :
    unifPolyExp n w (fun x => g (cyclicOverlap x d)) =
      unifPolyExp n w (fun x => g (cyclicOverlap x 1)) := by
  let mulD : ZMod n ≃ ZMod n := Equiv.mulLeft₀ d hd
  let act : PolyRing n → PolyRing n := fun x k => x (mulD k)
  have hact_wt : ∀ x : PolyRing n, polyWeight (act x) = polyWeight x := by
    intro x; unfold polyWeight polySupp act
    refine Finset.card_bij (fun k _ => mulD k) ?_ ?_ ?_
    · intro k hk; simpa using hk
    · intro k₁ _ k₂ _ h; exact mulD.injective h
    · intro u hu
      refine ⟨mulD.symm u, ?_, mulD.apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rwa [mulD.apply_symm_apply]
  have hact_ov : ∀ x : PolyRing n, cyclicOverlap (act x) 1 = cyclicOverlap x d := by
    intro x; unfold cyclicOverlap act
    refine Finset.card_bij (fun k _ => mulD k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have heq : mulD (k + 1) = mulD k + d := by simp [mulD, mul_add]
      rw [heq] at hk
      exact hk
    · intro k₁ _ k₂ _ h; exact mulD.injective h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨mulD.symm u, ?_, mulD.apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : mulD (mulD.symm u + 1) = u + d := by
        change d * (mulD.symm u + 1) = u + d
        rw [mul_add, mul_one]
        have h1 : d * mulD.symm u = u := mulD.apply_symm_apply u
        rw [h1]
      rw [mulD.apply_symm_apply, heq]
      exact hu
  unfold unifPolyExp
  congr 1
  refine Finset.sum_bij (fun x _ => act x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [polySphere, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hact_wt, hx]
  · intro x₁ _ x₂ _ h
    funext u
    have := congrFun h (mulD.symm u)
    simpa [act, mulD.apply_symm_apply] using this
  · intro y hy
    refine ⟨fun u => y (mulD.symm u), ?_, ?_⟩
    · simp only [polySphere, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hwt : polyWeight (fun u => y (mulD.symm u)) = polyWeight y := by
        unfold polyWeight polySupp
        refine Finset.card_bij (fun u _ => mulD.symm u) ?_ ?_ ?_
        · intro u hu; simpa using hu
        · intro u₁ _ u₂ _ h; exact mulD.symm.injective h
        · intro k hk
          refine ⟨mulD k, ?_, mulD.symm_apply_apply k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rwa [mulD.symm_apply_apply]
      rw [hwt, hy]
    · funext k; simp [act, mulD.symm_apply_apply]
  · intro x _; rw [hact_ov]

/-! ### Part 2: Exact Cycle-Run Bijection via Pascal-Triangle Recurrence -/

/-- Number of `0 -> 1` transitions (runs of `true`) in a `List Bool` starting from state `prev`. -/
def runsFrom : Bool → List Bool → ℕ
  | _, [] => 0
  | prev, b :: rest => (if !prev && b then 1 else 0) + runsFrom b rest

/-- Set of `f : Fin (m + 1) → Bool` with `f 0 = b0`, `f (Fin.last m) = false`, `a` ones, and `r` runs. -/
def endZeroSet (m a r : ℕ) (b0 : Bool) : Finset (Fin (m + 1) → Bool) :=
  Finset.univ.filter fun f =>
    f 0 = b0 ∧ f (Fin.last m) = false ∧
    (Finset.univ.filter (fun i => f i = true)).card = a ∧
    runsFrom false (List.ofFn f) = r

private lemma runsFrom_cons_true_tail {m : ℕ} (f : Fin (m + 2) → Bool) (hf0 : f 0 = true) :
    runsFrom false (List.ofFn f) =
      (if f 1 = true then 0 else 1) + runsFrom false (List.ofFn (fun i : Fin (m + 1) => f i.succ)) := by
  rw [List.ofFn_succ, hf0]
  change 1 + runsFrom true (List.ofFn (fun i : Fin (m + 1) => f i.succ)) = _
  rw [List.ofFn_succ]
  have h1eq : f (Fin.succ (0 : Fin (m + 1))) = f 1 := rfl
  rw [h1eq]
  cases f 1 <;> simp [runsFrom]

private lemma runsFrom_cons_false_tail {m : ℕ} (f : Fin (m + 2) → Bool) (hf0 : f 0 = false) :
    runsFrom false (List.ofFn f) = runsFrom false (List.ofFn (fun i : Fin (m + 1) => f i.succ)) := by
  rw [List.ofFn_succ, hf0]
  simp [runsFrom]

private lemma card_endZeroSet :
    ∀ (m a r : ℕ),
      (endZeroSet m a r true).card =
        (if 1 ≤ a ∧ a ≤ m ∧ 1 ≤ r then Nat.choose (a - 1) (r - 1) * Nat.choose (m - a) (r - 1) else 0) ∧
      (endZeroSet m a r false).card =
        (if a = 0 then (if r = 0 then 1 else 0)
         else if a ≤ m ∧ 1 ≤ r then Nat.choose (a - 1) (r - 1) * Nat.choose (m - a) r else 0)
  | 0, a, r => by
    constructor
    · have hempty : endZeroSet 0 a r true = ∅ := by
        ext f; simp only [endZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.last_zero]
        rintro ⟨h1, h2, _⟩; rw [h1] at h2; cases h2
      rw [hempty, Finset.card_empty]
      have hcond : ¬ (1 ≤ a ∧ a ≤ 0 ∧ 1 ≤ r) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    · by_cases ha0 : a = 0
      · subst ha0
        by_cases hr0 : r = 0
        · subst hr0
          have hsing : endZeroSet 0 0 0 false = {fun _ => false} := by
            ext f
            simp only [endZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.last_zero]
            constructor
            · rintro ⟨h0, _⟩; funext i; fin_cases i; exact h0
            · rintro rfl; simp [runsFrom]
          rw [hsing, Finset.card_singleton]; simp
        · have hempty : endZeroSet 0 0 r false = ∅ := by
            ext f; simp only [endZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, Fin.last_zero]
            rintro ⟨h0, _, _, hr⟩
            have hfeq : f = fun _ => false := by funext i; fin_cases i; exact h0
            subst hfeq; simp [runsFrom] at hr; exact hr0 hr.symm
          rw [hempty, Finset.card_empty]; simp [hr0]
      · have hempty : endZeroSet 0 a r false = ∅ := by
          ext f; simp only [endZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Fin.last_zero]
          rintro ⟨h0, _, ha, _⟩
          have hfeq : f = fun _ => false := by funext i; fin_cases i; exact h0
          subst hfeq; simp at ha; exact ha0 ha.symm
        rw [hempty, Finset.card_empty]
        have hcond : ¬ (a ≤ 0 ∧ 1 ≤ r) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false ha0), ite_eq_right_of_eq_false _ _ (eq_false hcond)]
  | m + 1, a, r => by
    have hwt_tail : ∀ f : Fin (m + 2) → Bool,
        (Finset.univ.filter (fun i : Fin (m + 2) => f i = true)).card =
          (if f 0 = true then 1 else 0) +
            (Finset.univ.filter (fun i : Fin (m + 1) => f i.succ = true)).card := by
      intro f
      simp only [Finset.card_filter, Fin.sum_univ_succ]
    have hsplit_card : ∀ (b0 : Bool) (a' rT rF : ℕ),
        (∀ f ∈ endZeroSet (m + 1) a r b0,
          (Finset.univ.filter (fun i : Fin (m + 1) => f i.succ = true)).card = a' ∧
          (f 1 = true → runsFrom false (List.ofFn (fun i : Fin (m + 1) => f i.succ)) = rT) ∧
          (f 1 = false → runsFrom false (List.ofFn (fun i : Fin (m + 1) => f i.succ)) = rF)) →
        (∀ g ∈ endZeroSet m a' rT true,
          Fin.cons (α := fun _ => Bool) b0 g ∈ endZeroSet (m + 1) a r b0) →
        (∀ g ∈ endZeroSet m a' rF false,
          Fin.cons (α := fun _ => Bool) b0 g ∈ endZeroSet (m + 1) a r b0) →
        (endZeroSet (m + 1) a r b0).card =
          (endZeroSet m a' rT true).card + (endZeroSet m a' rF false).card := by
      intro b0 a' rT rF hfwd hbkT hbkF
      have hdisj : Disjoint (endZeroSet m a' rT true) (endZeroSet m a' rF false) := by
        rw [Finset.disjoint_left]; intro g hg1 hg2
        have h1 := (Finset.mem_filter.mp hg1).2.1
        have h2 := (Finset.mem_filter.mp hg2).2.1
        rw [h1] at h2; cases h2
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_bij (fun f _ => fun i : Fin (m + 1) => f i.succ) ?_ ?_ ?_
      · intro f hf
        have hfi := Finset.mem_filter.mp hf
        obtain ⟨ha', hrT, hrF⟩ := hfwd f hf
        rw [Finset.mem_union]
        cases h1 : f 1
        · right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_, ha', hrF h1⟩
          simpa [Fin.succ_last] using hfi.2.2.1
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_, ha', hrT h1⟩
          simpa [Fin.succ_last] using hfi.2.2.1
      · intro f₁ hf₁ f₂ hf₂ heq
        funext i
        refine Fin.cases ?_ (fun j => congrFun heq j) i
        rw [(Finset.mem_filter.mp hf₁).2.1, (Finset.mem_filter.mp hf₂).2.1]
      · intro g hg
        refine ⟨Fin.cons (α := fun _ => Bool) b0 g, ?_, by funext i; simp⟩
        rcases Finset.mem_union.mp hg with hgT | hgF
        · exact hbkT g hgT
        · exact hbkF g hgF
    constructor
    · -- `b0 = true`
      by_cases har : 1 ≤ a ∧ 1 ≤ r
      · obtain ⟨ha1, hr1⟩ := har
        have hrec := hsplit_card true (a - 1) r (r - 1)
          (by
            intro f hf
            have hfi := (Finset.mem_filter.mp hf).2
            have ha_eq := hfi.2.2.1
            have hr_eq := hfi.2.2.2
            have hw := hwt_tail f
            rw [hfi.1, ha_eq] at hw
            simp only [↓reduceIte] at hw
            have hrun := runsFrom_cons_true_tail f hfi.1
            refine ⟨by omega, fun h1 => ?_, fun h1 => ?_⟩
            · rw [h1] at hrun; simp only [↓reduceIte, zero_add] at hrun; omega
            · rw [h1] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun; omega)
          (by
            intro g hg
            have hgi := (Finset.mem_filter.mp hg).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_, ?_, ?_⟩
            · simpa [Fin.cons_succ] using hgi.2.1
            · have hw := hwt_tail (Fin.cons (α := fun _ => Bool) true g)
              simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte] at hw
              rw [hw, hgi.2.2.1]; omega
            · have hrun := runsFrom_cons_true_tail (Fin.cons (α := fun _ => Bool) true g) (by simp)
              simp only [Fin.cons_succ] at hrun
              have h1 : Fin.cons (α := fun _ => Bool) true g 1 = true := by simpa using hgi.1
              rw [h1] at hrun; simp only [↓reduceIte, zero_add] at hrun; rw [hrun, hgi.2.2.2])
          (by
            intro g hg
            have hgi := (Finset.mem_filter.mp hg).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_, ?_, ?_⟩
            · simpa [Fin.cons_succ] using hgi.2.1
            · have hw := hwt_tail (Fin.cons (α := fun _ => Bool) true g)
              simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte] at hw
              rw [hw, hgi.2.2.1]; omega
            · have hrun := runsFrom_cons_true_tail (Fin.cons (α := fun _ => Bool) true g) (by simp)
              simp only [Fin.cons_succ] at hrun
              have h1 : Fin.cons (α := fun _ => Bool) true g 1 = false := by simpa using hgi.1
              rw [h1] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun; rw [hrun, hgi.2.2.2]; omega)
        rw [hrec, (card_endZeroSet m (a - 1) r).1, (card_endZeroSet m (a - 1) (r - 1)).2]
        by_cases ha_le : a ≤ m + 1
        · have hcond : 1 ≤ a ∧ a ≤ m + 1 ∧ 1 ≤ r := ⟨ha1, ha_le, hr1⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          by_cases ha_eq1 : a = 1
          · subst ha_eq1
            by_cases hr_eq1 : r = 1
            · subst hr_eq1; simp
            · have h1 : ¬ (r - 1 = 0) := by omega
              have h2 : Nat.choose 0 (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              simp [h1, h2]
          · have ha_sub_ne : a - 1 ≠ 0 := by omega
            have hma : m - (a - 1) = m + 1 - a := by omega
            by_cases hr_eq1 : r = 1
            · subst hr_eq1
              have h1 : 1 ≤ a - 1 ∧ a - 1 ≤ m ∧ 1 ≤ 1 := by omega
              have h2 : ¬ (a - 1 ≤ m ∧ 1 ≤ 0) := by omega
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false ha_sub_ne),
                ite_eq_right_of_eq_false _ _ (eq_false h2)]; simp
            · have h1 : 1 ≤ a - 1 ∧ a - 1 ≤ m ∧ 1 ≤ r := by omega
              have h2 : a - 1 ≤ m ∧ 1 ≤ r - 1 := by omega
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false ha_sub_ne),
                ite_eq_left_of_eq_true _ _ (eq_true h2), hma]
              have hpas : Nat.choose (a - 1) (r - 1) =
                  Nat.choose (a - 1 - 1) (r - 1 - 1) + Nat.choose (a - 1 - 1) (r - 1) := by
                have h0 := Nat.choose_succ_succ (a - 2) (r - 2)
                simp only [Nat.succ_eq_add_one, show a - 2 + 1 = a - 1 by omega,
                  show r - 2 + 1 = r - 1 by omega] at h0
                rw [show a - 1 - 1 = a - 2 by omega, show r - 1 - 1 = r - 2 by omega]
                omega
              rw [hpas]; ring
        · have h1 : ¬ (1 ≤ a - 1 ∧ a - 1 ≤ m ∧ 1 ≤ r) := by omega
          have h2 : ¬ (a - 1 = 0) := by omega
          have h3 : ¬ (a - 1 ≤ m ∧ 1 ≤ r - 1) := by omega
          have h4 : ¬ (1 ≤ a ∧ a ≤ m + 1 ∧ 1 ≤ r) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4)]
      · have hempty : endZeroSet (m + 1) a r true = ∅ := by
          ext f; simp only [endZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨h0, _, ha, hr⟩
          have hw := hwt_tail f; rw [h0, ha] at hw
          simp only [↓reduceIte] at hw
          have h0pos : 1 ≤ runsFrom false (List.ofFn f) := by
            rw [List.ofFn_succ, h0]; simp [runsFrom]
          omega
        rw [hempty, Finset.card_empty]
        have hcond : ¬ (1 ≤ a ∧ a ≤ m + 1 ∧ 1 ≤ r) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    · -- `b0 = false`
      have hrec := hsplit_card false a r r
        (by
          intro f hf
          have hfi := (Finset.mem_filter.mp hf).2
          have ha_eq := hfi.2.2.1
          have hr_eq := hfi.2.2.2
          have hw := hwt_tail f; rw [hfi.1, ha_eq] at hw
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hw
          have hrun := runsFrom_cons_false_tail f hfi.1
          exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩)
        (by
          intro g hg
          have hgi := (Finset.mem_filter.mp hg).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_, ?_, ?_⟩
          · simpa [Fin.cons_succ] using hgi.2.1
          · have hw := hwt_tail (Fin.cons (α := fun _ => Bool) false g)
            simp only [Fin.cons_zero, Fin.cons_succ] at hw
            simpa [hw] using hgi.2.2.1
          · rw [runsFrom_cons_false_tail _ (by simp)]; simpa using hgi.2.2.2)
        (by
          intro g hg
          have hgi := (Finset.mem_filter.mp hg).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_, ?_, ?_⟩
          · simpa [Fin.cons_succ] using hgi.2.1
          · have hw := hwt_tail (Fin.cons (α := fun _ => Bool) false g)
            simp only [Fin.cons_zero, Fin.cons_succ] at hw
            simpa [hw] using hgi.2.2.1
          · rw [runsFrom_cons_false_tail _ (by simp)]; simpa using hgi.2.2.2)
      rw [hrec, (card_endZeroSet m a r).1, (card_endZeroSet m a r).2]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha0), ite_eq_right_of_eq_false _ _ (eq_false ha0)]
        by_cases hcond : a ≤ m + 1 ∧ 1 ≤ r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          by_cases ham : a ≤ m
          · have h1 : 1 ≤ a ∧ a ≤ m ∧ 1 ≤ r := by omega
            have h2 : a ≤ m ∧ 1 ≤ r := by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
            have hpas : Nat.choose (m + 1 - a) r =
                Nat.choose (m - a) (r - 1) + Nat.choose (m - a) r := by
              have h0 := Nat.choose_succ_succ (m - a) (r - 1)
              simp only [Nat.succ_eq_add_one, show m - a + 1 = m + 1 - a by omega,
                show r - 1 + 1 = r by omega] at h0
              exact h0
            rw [hpas]; ring
          · have ha_eq : a = m + 1 := by omega
            subst ha_eq
            have h1 : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m ∧ 1 ≤ r) := by omega
            have h2 : ¬ (m + 1 ≤ m ∧ 1 ≤ r) := by omega
            have hc0 : Nat.choose 0 r = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
              Nat.sub_self, hc0]; simp
        · have h1 : ¬ (1 ≤ a ∧ a ≤ m ∧ 1 ≤ r) := by omega
          have h2 : ¬ (a ≤ m ∧ 1 ≤ r) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false hcond)]

/-- **Exact Cycle-Run Counting Formula (`cycle_run_card`):**
For `1 ≤ w < n` and `lam < w`, setting `r = w - lam`:
`r * |{x ∈ polySphere n w : cyclicOverlap x 1 = lam}| = n * C(w - 1, r - 1) * C(n - w - 1, r - 1)`. -/
theorem cycle_run_card {n w lam : ℕ} [NeZero n] (hw0 : 1 ≤ w) (hwn : w < n) (hlam : lam < w) :
    (w - lam) * ((polySphere n w).filter (fun x => cyclicOverlap x 1 = lam)).card =
      n * Nat.choose (w - 1) (w - lam - 1) * Nat.choose (n - w - 1) (w - lam - 1) := by
  set r := w - lam
  have hr1 : 1 ≤ r := by omega
  have hn_eq : n - 1 + 1 = n := by omega
  let runStarts : PolyRing n → Finset (ZMod n) :=
    fun x => Finset.univ.filter (fun k : ZMod n => x k ≠ 0 ∧ x (k - 1) = 0)
  have hrunStarts_card : ∀ x ∈ polySphere n w, (runStarts x).card = w - cyclicOverlap x 1 := by
    intro x hx
    have hwx : (polySupp x).card = w := (Finset.mem_filter.mp hx).2
    let ovSet : Finset (ZMod n) := Finset.univ.filter (fun k : ZMod n => x k ≠ 0 ∧ x (k - 1) ≠ 0)
    have hov_eq : ovSet.card = cyclicOverlap x 1 := by
      unfold cyclicOverlap ovSet
      refine Finset.card_bij (fun k _ => k - 1) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk.2, by simpa using hk.1⟩
      · intro k₁ _ k₂ _ h; exact sub_left_injective h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨u + 1, ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hu.2, by simpa using hu.1⟩
    have hdisj : Disjoint (runStarts x) ovSet := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact (Finset.mem_filter.mp hk2).2.2 (Finset.mem_filter.mp hk1).2.2
    have hunion : runStarts x ∪ ovSet = polySupp x := by
      ext k; simp only [runStarts, ovSet, polySupp, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, hwx, hov_eq] at hadd
    omega
  let S := (polySphere n w).filter (fun x => cyclicOverlap x 1 = lam)
  let pairs := S.sigma runStarts
  have hpairs_lhs : pairs.card = r * S.card := by
    rw [Finset.card_sigma]
    have hconst : ∀ x ∈ S, (runStarts x).card = r := fun x hx => by
      have h1 := Finset.mem_filter.mp hx
      rw [hrunStarts_card x h1.1, h1.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  let S0 := S.filter (fun x => (0 : ZMod n) ∈ runStarts x)
  have hpairs_rhs : pairs.card = n * S0.card := by
    have hbij : pairs.card = ((Finset.univ : Finset (ZMod n)) ×ˢ S0).card := by
      refine Finset.card_bij
        (fun p _ => (p.2, fun i : ZMod n => p.1 (i + p.2))) ?_ ?_ ?_
      · rintro ⟨x, k0⟩ hp
        rw [Finset.mem_sigma] at hp
        obtain ⟨hxS, hk0⟩ := hp
        have hxSph := (Finset.mem_filter.mp hxS).1
        have hxOv := (Finset.mem_filter.mp hxS).2
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩⟩
        · simp only [polySphere, Finset.mem_filter, Finset.mem_univ, true_and] at hxSph ⊢
          have hwt : polyWeight (fun i : ZMod n => x (i + k0)) = polyWeight x := by
            unfold polyWeight polySupp
            refine Finset.card_bij (fun i _ => i + k0) (fun i hi => by simpa using hi)
              (fun _ _ _ _ h => add_right_cancel h)
              (fun u hu => ⟨u - k0, by simpa using hu, sub_add_cancel u k0⟩)
          rw [hwt, hxSph]
        · have hov : cyclicOverlap (fun i : ZMod n => x (i + k0)) 1 = cyclicOverlap x 1 := by
            unfold cyclicOverlap
            refine Finset.card_bij (fun i _ => i + k0)
              (fun i hi => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨hi.1, by simpa [add_right_comm] using hi.2⟩)
              (fun _ _ _ _ h => add_right_cancel h)
              (fun u hu => ⟨u - k0, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                exact ⟨by simpa using hu.1, by simpa [show u - k0 + 1 + k0 = u + 1 by ring] using hu.2⟩,
                sub_add_cancel u k0⟩)
          rw [hov, hxOv]
        · simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 ⊢
          exact ⟨by simpa using hk0.1, by simpa [sub_eq_add_neg, add_comm] using hk0.2⟩
      · rintro ⟨x₁, k₁⟩ _ ⟨x₂, k₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, hx⟩ := h
        have hx_eq : x₁ = x₂ := by
          funext u
          have := congrFun hx (u - k₁)
          simpa [sub_add_cancel] using this
        subst hx_eq; rfl
      · rintro ⟨k0, y⟩ hy
        rw [Finset.mem_product] at hy
        have hyS0 := Finset.mem_filter.mp hy.2
        have hyS := Finset.mem_filter.mp hyS0.1
        refine ⟨⟨fun i : ZMod n => y (i - k0), k0⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · simp only [polySphere, Finset.mem_filter, Finset.mem_univ, true_and] at hyS ⊢
            have hwt : polyWeight (fun i : ZMod n => y (i - k0)) = polyWeight y := by
              unfold polyWeight polySupp
              refine Finset.card_bij (fun i _ => i - k0) (fun i hi => by simpa using hi)
                (fun _ _ _ _ h => sub_left_injective h)
                (fun u hu => ⟨u + k0, by simpa using hu, add_sub_cancel_right u k0⟩)
            rw [hwt, hyS.1]
          · have hov : cyclicOverlap (fun i : ZMod n => y (i - k0)) 1 = cyclicOverlap y 1 := by
              unfold cyclicOverlap
              refine Finset.card_bij (fun i _ => i - k0)
                (fun i hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  exact ⟨hi.1, by simpa [show i + 1 - k0 = i - k0 + 1 by ring] using hi.2⟩)
                (fun _ _ _ _ h => sub_left_injective h)
                (fun u hu => ⟨u + k0, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                  exact ⟨by simpa using hu.1, by simpa [show u + k0 + 1 - k0 = u + 1 by ring] using hu.2⟩,
                  add_sub_cancel_right u k0⟩)
            rw [hov, hyS.2]
          · have h0 := (Finset.mem_filter.mp hyS0.2).2
            simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by simpa using h0.1, by simpa [show k0 - 1 - k0 = 0 - 1 by ring] using h0.2⟩
        · simp [add_sub_cancel_right]
    rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card]
  have hS0_eq : S0.card = (endZeroSet (n - 1) w r true).card := by
    let toFn : PolyRing n → (Fin (n - 1 + 1) → Bool) := fun x i => decide (x (i.1 : ZMod n) ≠ 0)
    have hcast_last : ((n - 1 : ℕ) : ZMod n) = (0 : ZMod n) - 1 := by
      have hadd : ((n - 1 : ℕ) : ZMod n) + (1 : ZMod n) = 0 := by
        rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by simp, ← Nat.cast_add, hn_eq, ZMod.natCast_self]
      linear_combination hadd
    have hruns_eq : ∀ f : Fin (n - 1 + 1) → Bool,
        runsFrom false (List.ofFn f) =
          (Finset.univ.filter (fun i : Fin (n - 1 + 1) =>
            f i = true ∧ (i.1 = 0 ∨ f ⟨i.1 - 1, by omega⟩ = false))).card := by
      intro f
      have hgen : ∀ (k : ℕ) (hk : k ≤ n - 1 + 1) (prev : Bool),
          runsFrom prev ((List.ofFn f).drop (n - 1 + 1 - k)) =
            (Finset.univ.filter (fun i : Fin (n - 1 + 1) =>
              n - 1 + 1 - k ≤ i.1 ∧ f i = true ∧
              (if i.1 = n - 1 + 1 - k then prev = false else f ⟨i.1 - 1, by omega⟩ = false))).card := by
        intro k
        induction k with
        | zero =>
          intro _ prev
          have hd : (List.ofFn f).drop (n - 1 + 1 - 0) = [] := by simp
          rw [hd, runsFrom]
          symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; have := i.2; omega
        | succ k ih =>
          intro hk prev
          set idx := n - 1 + 1 - (k + 1)
          have hidx_lt : idx < n - 1 + 1 := by omega
          have hdrop : (List.ofFn f).drop idx =
              f ⟨idx, hidx_lt⟩ :: (List.ofFn f).drop (n - 1 + 1 - k) := by
            have hlen : idx < (List.ofFn f).length := by simp [hidx_lt]
            rw [List.drop_eq_getElem_cons hlen, List.getElem_ofFn,
              show idx + 1 = n - 1 + 1 - k by omega]
          rw [hdrop, runsFrom, ih (by omega) (f ⟨idx, hidx_lt⟩)]
          set i0 : Fin (n - 1 + 1) := ⟨idx, hidx_lt⟩
          have hsplit :
              (Finset.univ.filter (fun i : Fin (n - 1 + 1) =>
                idx ≤ i.1 ∧ f i = true ∧
                (if i.1 = idx then prev = false else f ⟨i.1 - 1, by omega⟩ = false))) =
              (if !prev && f i0 then {i0} else ∅) ∪
              (Finset.univ.filter (fun i : Fin (n - 1 + 1) =>
                n - 1 + 1 - k ≤ i.1 ∧ f i = true ∧
                (if i.1 = n - 1 + 1 - k then f i0 = false else f ⟨i.1 - 1, by omega⟩ = false))) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            by_cases hi : i = i0
            · subst hi
              have hlt : ¬ n - 1 + 1 - k ≤ i0.1 := by dsimp only [i0]; omega
              simp only [i0, hlt, false_and, or_false, ↓reduceIte]
              cases prev <;> cases f ⟨idx, hidx_lt⟩ <;> simp
            · have hne : i.1 ≠ idx := fun h => hi (Fin.ext h)
              have hnot_left : i ∉ (if !prev && f i0 then ({i0} : Finset _) else ∅) := by
                split_ifs <;> simp [hi]
              simp only [hnot_left, false_or, hne, ↓reduceIte]
              have hge_iff : idx ≤ i.1 ↔ n - 1 + 1 - k ≤ i.1 := by omega
              rw [hge_iff]
              by_cases hi1 : i.1 = n - 1 + 1 - k
              · simp only [hi1, ↓reduceIte]
                have heq_sub : (⟨n - 1 + 1 - k - 1, by omega⟩ : Fin (n - 1 + 1)) = i0 :=
                  Fin.ext (by dsimp only [i0]; omega)
                rw [heq_sub]
              · simp only [hi1, ↓reduceIte]
          have hdisj : Disjoint (if !prev && f i0 then ({i0} : Finset _) else ∅)
              (Finset.univ.filter (fun i : Fin (n - 1 + 1) =>
                n - 1 + 1 - k ≤ i.1 ∧ f i = true ∧
                (if i.1 = n - 1 + 1 - k then f i0 = false else f ⟨i.1 - 1, by omega⟩ = false))) := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            have hi_eq : i = i0 := by split_ifs at hi1 <;> simp_all
            have hge := (Finset.mem_filter.mp hi2).2.1
            subst hi_eq; dsimp only [i0] at hge; omega
          rw [hsplit, Finset.card_union_of_disjoint hdisj]
          split_ifs <;> simp
      have h0 := hgen (n - 1 + 1) le_rfl false
      simp only [Nat.sub_self, List.drop_zero, Nat.zero_le, true_and] at h0
      rw [h0]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i.1 = 0 <;> simp [hi]
    refine Finset.card_bij (fun x _ => toFn x) ?_ ?_ ?_
    · intro x hx
      have hx0 := Finset.mem_filter.mp hx
      have hxS := Finset.mem_filter.mp hx0.1
      have h0 := (Finset.mem_filter.mp hx0.2).2
      have hwt : (Finset.univ.filter (fun i : Fin (n - 1 + 1) => toFn x i = true)).card = w := by
        rw [← (Finset.mem_filter.mp hxS.1).2]
        unfold polyWeight polySupp toFn
        refine Finset.card_bij (fun i _ => (i.1 : ZMod n)) ?_ ?_ ?_
        · intro i hi; simpa using hi
        · intro i₁ _ i₂ _ h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv
          exact Fin.ext hv
        · intro u hu
          refine ⟨⟨u.val, by have := ZMod.val_lt u; omega⟩, ?_, by simp⟩
          simpa using hu
      have hlast : toFn x (Fin.last (n - 1)) = false := by
        dsimp only [toFn, Fin.last]
        rw [hcast_last, h0.2]; simp
      have hruns : runsFrom false (List.ofFn (toFn x)) = r := by
        rw [hruns_eq, ← show (runStarts x).card = r by rw [hrunStarts_card x hxS.1, hxS.2]]
        unfold runStarts toFn
        refine Finset.card_bij (fun i _ => (i.1 : ZMod n)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            decide_eq_false_iff_not, not_not] at hi ⊢
          refine ⟨hi.1, ?_⟩
          rcases hi.2 with hi0 | hprev
          · rw [hi0]; simpa using h0.2
          · by_cases hiz : i.1 = 0
            · rw [hiz]; simpa using h0.2
            · have hsub : ((i.1 - 1 : ℕ) : ZMod n) = (i.1 : ZMod n) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]
              rwa [hsub] at hprev
        · intro i₁ _ i₂ _ h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv
          exact Fin.ext hv
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨⟨u.val, by have := ZMod.val_lt u; omega⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            decide_eq_false_iff_not, not_not, ZMod.natCast_zmod_val]
          refine ⟨hu.1, ?_⟩
          by_cases huv : u.val = 0
          · exact Or.inl huv
          · right
            rw [Nat.cast_sub (by omega : 1 ≤ u.val), Nat.cast_one, ZMod.natCast_zmod_val]
            exact hu.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hlast, hwt, hruns⟩
      dsimp only [toFn]; simp [h0.1]
    · intro x₁ _ x₂ _ h
      funext u
      have := congrFun h ⟨u.val, by have := ZMod.val_lt u; omega⟩
      dsimp only [toFn] at this
      rw [ZMod.natCast_zmod_val] at this
      rcases zmod2_cases (x₁ u) with h1 | h1 <;> rcases zmod2_cases (x₂ u) with h2 | h2 <;>
        simp_all
    · intro f hf
      have hfi := (Finset.mem_filter.mp hf).2
      let uToFin : ZMod n → Fin (n - 1 + 1) := fun u => ⟨u.val, by have := ZMod.val_lt u; omega⟩
      let x : PolyRing n := fun u => if f (uToFin u) then 1 else 0
      have huToFin_nat : ∀ i : Fin (n - 1 + 1), uToFin (i.1 : ZMod n) = i := fun i =>
        Fin.ext (by dsimp only [uToFin]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)])
      have hto : toFn x = f := by
        funext i
        simp only [toFn, x, huToFin_nat i]
        cases f i <;> simp
      have hx0 : (0 : ZMod n) ∈ runStarts x := by
        simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and, x]
        have hi0 : uToFin (0 : ZMod n) = 0 := Fin.ext ZMod.val_zero
        have hil : uToFin ((0 : ZMod n) - 1) = Fin.last (n - 1) := by
          rw [← hcast_last]; exact huToFin_nat (Fin.last (n - 1))
        rw [hi0, hil, hfi.1, hfi.2.1]; simp
      have hxwt : polyWeight x = w := by
        rw [← hfi.2.2.1]
        unfold polyWeight polySupp x
        refine Finset.card_bij (fun u _ => uToFin u) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          cases hfu : f (uToFin u) <;> simp_all
        · intro u₁ _ u₂ _ h; exact ZMod.val_injective n (Fin.mk.inj h)
        · intro i hi
          refine ⟨(i.1 : ZMod n), ?_, huToFin_nat i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [huToFin_nat i, hi]; simp
      have hxrs : (runStarts x).card = r := by
        rw [← hfi.2.2.2, hruns_eq]
        refine Finset.card_bij (fun u _ => uToFin u) ?_ ?_ ?_
        · intro u hu
          simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and, x] at hu ⊢
          have hfu : f (uToFin u) = true := by
            cases hf1 : f (uToFin u) <;> simp_all
          refine ⟨hfu, ?_⟩
          by_cases huv : u.val = 0
          · exact Or.inl huv
          · right
            have huv1 : 1 ≤ u.val := by omega
            have hprev_eq : uToFin (u - 1) = ⟨u.val - 1, by have := ZMod.val_lt u; omega⟩ := by
              have hsub : u - 1 = ((u.val - 1 : ℕ) : ZMod n) := by
                rw [Nat.cast_sub huv1, Nat.cast_one, ZMod.natCast_zmod_val]
              rw [hsub]; exact huToFin_nat ⟨u.val - 1, by have := ZMod.val_lt u; omega⟩
            rw [hprev_eq] at hu
            cases hf2 : f ⟨u.val - 1, by have := ZMod.val_lt u; omega⟩ <;> simp_all
        · intro u₁ _ u₂ _ h; exact ZMod.val_injective n (Fin.mk.inj h)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨(i.1 : ZMod n), ?_, huToFin_nat i⟩
          simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and, x, huToFin_nat i,
            hi.1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, true_and]
          rcases hi.2 with hi0 | hprev
          · have hiz : (i.1 : ZMod n) = 0 := by rw [hi0]; simp
            rw [hiz]
            exact (Finset.mem_filter.mp hx0).2.2
          · by_cases hi0 : i.1 = 0
            · have hiz : (i.1 : ZMod n) = 0 := by rw [hi0]; simp
              rw [hiz]
              exact (Finset.mem_filter.mp hx0).2.2
            · have hsub : (i.1 : ZMod n) - 1 = ((i.1 - 1 : ℕ) : ZMod n) := by
                rw [Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]
              rw [hsub, huToFin_nat ⟨i.1 - 1, by omega⟩, hprev]; simp
      have hxov : cyclicOverlap x 1 = lam := by
        have h1 := hrunStarts_card x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxwt⟩)
        have hle : cyclicOverlap x 1 ≤ w := by
          rw [← hxwt]; unfold cyclicOverlap polyWeight polySupp
          exact Finset.card_le_card (fun k hk =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩)
        omega
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxwt⟩, hxov⟩, hx0⟩, hto⟩
  have hcard_ez := (card_endZeroSet (n - 1) w r).1
  have hcond : 1 ≤ w ∧ w ≤ n - 1 ∧ 1 ≤ r := by omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hcard_ez
  have hmul : r * S.card = n * (Nat.choose (w - 1) (r - 1) * Nat.choose (n - 1 - w) (r - 1)) := by
    rw [← hpairs_lhs, hpairs_rhs, hS0_eq, hcard_ez]
  rw [show n - 1 - w = n - w - 1 by omega] at hmul
  rw [hmul]; ring

/-- Exact cycle-run count `cnt(n, w, lam) = n * C(w-1, w-lam-1) * C(n-w-1, w-lam-1) / (w-lam)`. -/
def cycleRunCount (n w lam : ℕ) : ℕ :=
  n * Nat.choose (w - 1) (w - lam - 1) * Nat.choose (n - w - 1) (w - lam - 1) / (w - lam)

lemma card_polySphere_overlap_eq {n w lam : ℕ} [NeZero n] (hw0 : 1 ≤ w) (hwn : w < n) (hlam : lam < w) :
    ((polySphere n w).filter (fun x => cyclicOverlap x 1 = lam)).card = cycleRunCount n w lam := by
  have h := cycle_run_card hw0 hwn hlam
  unfold cycleRunCount
  rw [← h, Nat.mul_div_cancel_left _ (by omega : 0 < w - lam)]

/-! ### Part 3: Theorem 3.3 Part B (Exact Pairwise Covariance Formula) -/

/-- Exact pairwise second-order Krawtchouk average `α_{2, xr}`. -/
noncomputable def a2xr (n w wr : ℕ) : ℝ :=
  (∑ lam ∈ Finset.range w, (cycleRunCount n w lam : ℝ) * krawtchoukNorm n (2 * w - 2 * lam) wr) /
    (Nat.choose n w : ℝ)

private lemma cyclicOverlap_lt_of_mem_sphere {n w : ℕ} [NeZero n] (hw0 : 1 ≤ w) (hwn : w < n)
    {x : PolyRing n} (hx : x ∈ polySphere n w) : cyclicOverlap x 1 < w := by
  have hwx : (polySupp x).card = w := (Finset.mem_filter.mp hx).2
  have hle : cyclicOverlap x 1 ≤ w := by
    rw [← hwx]; unfold cyclicOverlap polySupp
    exact Finset.card_le_card (fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩)
  by_contra hge
  have heq : cyclicOverlap x 1 = w := by omega
  have hsub : Finset.univ.filter (fun k : ZMod n => x k ≠ 0 ∧ x (k + 1) ≠ 0) ⊆ polySupp x :=
    fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩
  have hset_eq := Finset.eq_of_subset_of_card_le hsub (by rw [hwx]; exact heq.ge)
  obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (show 0 < (polySupp x).card by omega)
  have hclosed : ∀ k : ZMod n, x k ≠ 0 → x (k + 1) ≠ 0 := fun k hk => by
    have hm : k ∈ Finset.univ.filter (fun k : ZMod n => x k ≠ 0 ∧ x (k + 1) ≠ 0) := by
      rw [hset_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    exact (Finset.mem_filter.mp hm).2.2
  have hall_nat : ∀ t : ℕ, x (k0 + (t : ZMod n)) ≠ 0 := fun t => by
    induction t with
    | zero => simpa using (Finset.mem_filter.mp hk0).2
    | succ t ih => rw [Nat.cast_succ, ← add_assoc]; exact hclosed _ ih
  have hall : polySupp x = Finset.univ := by
    ext u; simp only [polySupp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    simpa [ZMod.natCast_zmod_val, add_sub_cancel] using hall_nat (u - k0).val
  rw [hall, Finset.card_univ, ZMod.card] at hwx; omega

lemma hqcRingExp_signBit_pair {n w wr we : ℕ} [Fact (Nat.Prime n)]
    (hw0 : 1 ≤ w) (hwn : w < n) (hwr : wr ≤ n) (hwe : we ≤ n) {i j : ZMod n} (hij : i ≠ j) :
    hqcRingExp n w wr we (fun e' => signBit (e' i + e' j)) =
      (a2xr n w wr) ^ 2 * krawtchoukNorm n 2 we := by
  have _ := hwr; have _ := hwe
  unfold hqcRingExp hqcRingError
  have he_eval : ∀ x y r1 r2 : PolyRing n,
      unifPolyExp n we (fun e =>
        signBit ((cyclicMul x r2 + cyclicMul y r1 + e) i + (cyclicMul x r2 + cyclicMul y r1 + e) j)) =
      signBit ((cyclicMul x r2) i + (cyclicMul x r2) j) *
      signBit ((cyclicMul y r1) i + (cyclicMul y r1) j) * krawtchoukNorm n 2 we := by
    intro x y r1 r2
    have hrew : ∀ e : PolyRing n,
        signBit ((cyclicMul x r2 + cyclicMul y r1 + e) i + (cyclicMul x r2 + cyclicMul y r1 + e) j) =
        (signBit ((cyclicMul x r2) i + (cyclicMul x r2) j) *
         signBit ((cyclicMul y r1) i + (cyclicMul y r1) j)) * signBit (e i + e j) := by
      intro e
      have hsum : (cyclicMul x r2 + cyclicMul y r1 + e) i + (cyclicMul x r2 + cyclicMul y r1 + e) j =
          ((cyclicMul x r2) i + (cyclicMul x r2) j) + ((cyclicMul y r1) i + (cyclicMul y r1) j) +
          (e i + e j) := by
        change ((cyclicMul x r2) i + (cyclicMul y r1) i + e i) +
          ((cyclicMul x r2) j + (cyclicMul y r1) j + e j) = _
        ring
      rw [hsum, signBit_add, signBit_add]
    simp_rw [hrew]
    rw [unifPolyExp_const_mul]
    congr 1
    let eij : PolyRing n := fun k => if k = i ∨ k = j then 1 else 0
    have heij_wt : polyWeight eij = 2 := by
      unfold polyWeight polySupp eij
      have : Finset.univ.filter (fun k : ZMod n => (if k = i ∨ k = j then (1 : ZMod 2) else 0) ≠ 0) =
          {i, j} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hk : k = i ∨ k = j <;> simp [hk]
      rw [this, Finset.card_pair hij]
    have heij_ip : ∀ e : PolyRing n, e i + e j = ∑ k : ZMod n, eij k * e k := by
      intro e
      have hsub : ({i, j} : Finset (ZMod n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [eij, hk.1, hk.2])]
      rw [Finset.sum_pair hij]
      simp [eij]
    simp_rw [heij_ip]
    rw [unifPolyExp_innerProd_signBit eij, heij_wt]
  simp_rw [he_eval]
  have hxr_pair : ∀ x : PolyRing n,
      unifPolyExp n wr (fun r => signBit ((cyclicMul x r) i + (cyclicMul x r) j)) =
      krawtchoukNorm n (2 * polyWeight x - 2 * cyclicOverlap x (j - i)) wr := by
    intro x
    have hsum : ∀ r : PolyRing n,
        (cyclicMul x r) i + (cyclicMul x r) j = ∑ k : ZMod n, (x (i - k) + x (j - k)) * r k := by
      intro r; unfold cyclicMul; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hsum]
    rw [unifPolyExp_innerProd_signBit, polyWeight_diff_shift_rev]
  have hr2_step : ∀ x y r1 : PolyRing n,
      unifPolyExp n wr (fun r2 =>
        signBit ((cyclicMul x r2) i + (cyclicMul x r2) j) *
        signBit ((cyclicMul y r1) i + (cyclicMul y r1) j) * krawtchoukNorm n 2 we) =
      (signBit ((cyclicMul y r1) i + (cyclicMul y r1) j) * krawtchoukNorm n 2 we) *
        krawtchoukNorm n (2 * polyWeight x - 2 * cyclicOverlap x (j - i)) wr := by
    intro x y r1
    have hrew : ∀ r2 : PolyRing n,
        signBit ((cyclicMul x r2) i + (cyclicMul x r2) j) *
        signBit ((cyclicMul y r1) i + (cyclicMul y r1) j) * krawtchoukNorm n 2 we =
        (signBit ((cyclicMul y r1) i + (cyclicMul y r1) j) * krawtchoukNorm n 2 we) *
          signBit ((cyclicMul x r2) i + (cyclicMul x r2) j) := fun _ => by ring
    simp_rw [hrew]
    rw [unifPolyExp_const_mul, hxr_pair]
  simp_rw [hr2_step]
  have hr1_step : ∀ x y : PolyRing n,
      unifPolyExp n wr (fun r1 =>
        (signBit ((cyclicMul y r1) i + (cyclicMul y r1) j) * krawtchoukNorm n 2 we) *
          krawtchoukNorm n (2 * polyWeight x - 2 * cyclicOverlap x (j - i)) wr) =
      (krawtchoukNorm n (2 * polyWeight x - 2 * cyclicOverlap x (j - i)) wr *
        krawtchoukNorm n (2 * polyWeight y - 2 * cyclicOverlap y (j - i)) wr) *
        krawtchoukNorm n 2 we := by
    intro x y
    have hrew : ∀ r1 : PolyRing n,
        (signBit ((cyclicMul y r1) i + (cyclicMul y r1) j) * krawtchoukNorm n 2 we) *
          krawtchoukNorm n (2 * polyWeight x - 2 * cyclicOverlap x (j - i)) wr =
        (krawtchoukNorm n 2 we * krawtchoukNorm n (2 * polyWeight x - 2 * cyclicOverlap x (j - i)) wr) *
          signBit ((cyclicMul y r1) i + (cyclicMul y r1) j) := fun _ => by ring
    simp_rw [hrew]
    rw [unifPolyExp_const_mul, hxr_pair]; ring
  simp_rw [hr1_step]
  have ha2_eq : unifPolyExp n w (fun x => krawtchoukNorm n (2 * w - 2 * cyclicOverlap x (j - i)) wr) =
      a2xr n w wr := by
    have hd : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    rw [agl_overlap_invariance hd (fun lam => krawtchoukNorm n (2 * w - 2 * lam) wr)]
    unfold unifPolyExp a2xr
    congr 1
    have hmaps : ∀ x ∈ polySphere n w, cyclicOverlap x 1 ∈ Finset.range w := fun x hx =>
      Finset.mem_range.mpr (cyclicOverlap_lt_of_mem_sphere hw0 hwn hx)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => cyclicOverlap x 1) hmaps]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    have hconst : ∀ x ∈ (polySphere n w).filter (fun x => cyclicOverlap x 1 = lam),
        krawtchoukNorm n (2 * w - 2 * cyclicOverlap x 1) wr = krawtchoukNorm n (2 * w - 2 * lam) wr :=
      fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_polySphere_overlap_eq hw0 hwn (Finset.mem_range.mp hlam)]
  have hinner : ∀ x ∈ polySphere n w,
      unifPolyExp n w (fun y =>
        (krawtchoukNorm n (2 * polyWeight x - 2 * cyclicOverlap x (j - i)) wr *
          krawtchoukNorm n (2 * polyWeight y - 2 * cyclicOverlap y (j - i)) wr) *
          krawtchoukNorm n 2 we) =
      (krawtchoukNorm n (2 * w - 2 * cyclicOverlap x (j - i)) wr * krawtchoukNorm n 2 we) *
        a2xr n w wr := by
    intro x hx
    have hwx : polyWeight x = w := (Finset.mem_filter.mp hx).2
    rw [hwx, ← ha2_eq]
    unfold unifPolyExp
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    dsimp only
    rw [(Finset.mem_filter.mp hy).2]; ring
  rw [unifPolyExp, Finset.sum_congr rfl hinner]
  have hmul : ∑ x ∈ polySphere n w,
      (krawtchoukNorm n (2 * w - 2 * cyclicOverlap x (j - i)) wr * krawtchoukNorm n 2 we) *
        a2xr n w wr =
      (∑ x ∈ polySphere n w, krawtchoukNorm n (2 * w - 2 * cyclicOverlap x (j - i)) wr) *
        (krawtchoukNorm n 2 we * a2xr n w wr) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hmul, mul_div_right_comm]
  change unifPolyExp n w (fun x => krawtchoukNorm n (2 * w - 2 * cyclicOverlap x (j - i)) wr) *
      (krawtchoukNorm n 2 we * a2xr n w wr) = _
  rw [ha2_eq]; ring

/-- **Theorem 3.3 (Part B: Exact Pairwise Covariance Formula on the Raw Cyclic Ring):**
For prime `n`, `1 ≤ w < n`, `wr ≤ n`, `we ≤ n`, and ANY `i ≠ j : ZMod n`:
`Cov(e'_i, e'_j) = ((a2xr n w wr)^2 * krawtchoukNorm n 2 we - (krawtchoukNorm n w wr)^4 * (krawtchoukNorm n 1 we)^2) / 4`. -/
theorem exact_pairwise_cov {n w wr we : ℕ} [Fact (Nat.Prime n)]
    (hw0 : 1 ≤ w) (hwn : w < n) (hwr : wr ≤ n) (hwe : we ≤ n) {i j : ZMod n} (hij : i ≠ j) :
    hqcRingExp n w wr we (fun e' => (if e' i = 1 then 1 else 0) * (if e' j = 1 then 1 else 0)) -
      hqcRingExp n w wr we (fun e' => if e' i = 1 then 1 else 0) *
      hqcRingExp n w wr we (fun e' => if e' j = 1 then 1 else 0) =
    ((a2xr n w wr) ^ 2 * krawtchoukNorm n 2 we -
      (krawtchoukNorm n w wr) ^ 4 * (krawtchoukNorm n 1 we) ^ 2) / 4 := by
  have hw : w ≤ n := hwn.le
  have hprod : ∀ e' : PolyRing n,
      (if e' i = 1 then (1 : ℝ) else 0) * (if e' j = 1 then 1 else 0) =
      (1 - signBit (e' i) - signBit (e' j) + signBit (e' i + e' j)) / 4 := by
    intro e'
    rw [indicator_eq_one_sub_signBit, indicator_eq_one_sub_signBit, signBit_add]
    ring
  have hlin : hqcRingExp n w wr we (fun e' =>
        (if e' i = 1 then 1 else 0) * (if e' j = 1 then 1 else 0)) =
      (1 - hqcRingExp n w wr we (fun e' => signBit (e' i)) -
        hqcRingExp n w wr we (fun e' => signBit (e' j)) +
        hqcRingExp n w wr we (fun e' => signBit (e' i + e' j))) / 4 := by
    simp_rw [hprod]
    unfold hqcRingExp
    simp_rw [unifPolyExp_div_const, unifPolyExp_add, unifPolyExp_sub,
      unifPolyExp_const hwe 1, unifPolyExp_const hwr 1, unifPolyExp_const hw 1]
  have hmarg : ∀ idx : ZMod n,
      hqcRingExp n w wr we (fun e' => if e' idx = 1 then 1 else 0) =
      (1 - hqcRingExp n w wr we (fun e' => signBit (e' idx))) / 2 := by
    intro idx; unfold hqcRingExp
    simp_rw [indicator_eq_one_sub_signBit, unifPolyExp_div_const, unifPolyExp_sub,
      unifPolyExp_const hwe 1, unifPolyExp_const hwr 1, unifPolyExp_const hw 1]
  rw [hlin, hmarg i, hmarg j, hqcRingExp_signBit hw hwr hwe i, hqcRingExp_signBit hw hwr hwe j,
    hqcRingExp_signBit_pair hw0 hwn hwr hwe hij]
  ring

/-! ### Part 4: Theorem 3.3 Part C (Fast Kernel Proofs of `Cov(e'_i, e'_j) < 0` on NIST Sets) -/

/-- Exact truncated cycle-run sum `(cntSum, headNum)` over `lam = 0 .. L - 1`. -/
def truncCycleRunAux (n w wr : ℕ) : ℕ → ℕ → ℕ → ℤ → ℕ × ℤ
  | 0, _, cntAcc, numAcc => (cntAcc, numAcc)
  | steps + 1, lam, cntAcc, numAcc =>
    let r := w - lam
    let cnt := n * fastChoose (w - 1) (r - 1) * fastChoose (n - w - 1) (r - 1) / r
    let kVal := fastKrawtchouk n (2 * w - 2 * lam) wr
    truncCycleRunAux n w wr steps (lam + 1) (cntAcc + cnt) (numAcc + (cnt : ℤ) * kVal)

private lemma truncCycleRunAux_eq (n w wr : ℕ) :
    ∀ (steps lam cntAcc : ℕ) (numAcc : ℤ),
      truncCycleRunAux n w wr steps lam cntAcc numAcc =
        (cntAcc + ∑ i ∈ Finset.range steps, cycleRunCount n w (lam + i),
         numAcc + ∑ i ∈ Finset.range steps,
           (cycleRunCount n w (lam + i) : ℤ) * krawtchouk n (2 * w - 2 * (lam + i)) wr)
  | 0, _, cntAcc, numAcc => by simp [truncCycleRunAux]
  | steps + 1, lam, cntAcc, numAcc => by
    unfold truncCycleRunAux
    dsimp only
    rw [fastChoose_eq, fastChoose_eq, fastKrawtchouk_eq]
    change truncCycleRunAux n w wr steps (lam + 1)
      (cntAcc + cycleRunCount n w lam)
      (numAcc + (cycleRunCount n w lam : ℤ) * krawtchouk n (2 * w - 2 * lam) wr) = _
    rw [truncCycleRunAux_eq n w wr steps (lam + 1)]
    apply Prod.ext <;> dsimp only
    · rw [Finset.sum_range_succ']
      have hshift : ∑ x ∈ Finset.range steps, cycleRunCount n w (lam + 1 + x) =
          ∑ x ∈ Finset.range steps, cycleRunCount n w (lam + (x + 1)) :=
        Finset.sum_congr rfl fun x _ => by rw [show lam + 1 + x = lam + (x + 1) by omega]
      rw [hshift]; simp; omega
    · rw [Finset.sum_range_succ']
      have hshift : ∑ x ∈ Finset.range steps,
            (cycleRunCount n w (lam + 1 + x) : ℤ) * krawtchouk n (2 * w - 2 * (lam + 1 + x)) wr =
          ∑ x ∈ Finset.range steps,
            (cycleRunCount n w (lam + (x + 1)) : ℤ) * krawtchouk n (2 * w - 2 * (lam + (x + 1))) wr :=
        Finset.sum_congr rfl fun x _ => by rw [show lam + 1 + x = lam + (x + 1) by omega]
      rw [hshift]; simp only [add_zero]; ring

/-- Pure-kernel checker certifying `|a2xr n w wr| < (krawtchoukNorm n w wr)^2` via `L` head terms! -/
def checkA2xrLtSq (n w wr L : ℕ) : Bool :=
  let cNW := fastChoose n w
  let cNWr := fastChoose n wr
  let k1 := fastKrawtchouk n w wr
  let (cntSum, headNum) := truncCycleRunAux n w wr L 0 0 0
  decide (L ≤ w ∧ 2 * w ≤ n ∧ cntSum ≤ cNW ∧
    (((headNum.natAbs + (cNW - cntSum) * cNWr) * cNWr : ℕ) : ℤ) < (k1 * k1) * (cNW : ℤ))

/-- General theorem: `checkA2xrLtSq` + `0 < 4 * we * (n - we) < n * (n - 1)` implies strict
negative pairwise covariance `Cov(e'_i, e'_j) < 0` for ALL `i ≠ j`! -/
theorem cov_neg_of_check {n w wr we L : ℕ} [Fact (Nat.Prime n)]
    (hw0 : 1 ≤ w) (hwn : w < n) (hwr : wr ≤ n) (hwe0 : 1 ≤ we) (hwen : we < n)
    (he_pos : 4 * we * (n - we) < n * (n - 1))
    (hchk : checkA2xrLtSq n w wr L = true) {i j : ZMod n} (hij : i ≠ j) :
    hqcRingExp n w wr we (fun e' => (if e' i = 1 then 1 else 0) * (if e' j = 1 then 1 else 0)) -
      hqcRingExp n w wr we (fun e' => if e' i = 1 then 1 else 0) *
      hqcRingExp n w wr we (fun e' => if e' j = 1 then 1 else 0) < 0 := by
  rw [exact_pairwise_cov hw0 hwn hwr hwen.le hij]
  have hn2 : 2 ≤ n := (Fact.out : Nat.Prime n).two_le
  have ha2e_pos : 0 < krawtchoukNorm n 2 we := by
    rw [krawtchoukNorm_two hn2 hwen.le]
    have hnum : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) - 4 * (we : ℝ) * ((n : ℝ) - (we : ℝ)) := by
      have h1 : ((4 * we * (n - we) : ℕ) : ℝ) < ((n * (n - 1) : ℕ) : ℝ) := Nat.cast_lt.mpr he_pos
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hwen.le,
        Nat.cast_sub (by omega : 1 ≤ n)] at h1
      push_cast at h1; linarith
    have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    exact div_pos hnum hden
  have ha2e_lt : krawtchoukNorm n 2 we < (krawtchoukNorm n 1 we) ^ 2 := by
    rw [krawtchoukNorm_two hn2 hwen.le, krawtchoukNorm_one (by omega) hwen.le]
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hweR : (0 : ℝ) < (we : ℝ) := Nat.cast_pos.mpr hwe0
    have hnwR : (0 : ℝ) < (n : ℝ) - (we : ℝ) := by
      have : (we : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hwen
      linarith
    rw [div_pow, div_lt_div_iff₀ (mul_pos hnR hn1R) (pow_pos hnR 2)]
    have hdiff : ((n : ℝ) - 2 * (we : ℝ)) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) -
        ((n : ℝ) * ((n : ℝ) - 1) - 4 * (we : ℝ) * ((n : ℝ) - (we : ℝ))) * (n : ℝ) ^ 2 =
        4 * (n : ℝ) * (we : ℝ) * ((n : ℝ) - (we : ℝ)) := by ring
    have hpos : 0 < 4 * (n : ℝ) * (we : ℝ) * ((n : ℝ) - (we : ℝ)) := by positivity
    linarith
  unfold checkA2xrLtSq at hchk
  dsimp only at hchk
  rw [fastChoose_eq, fastChoose_eq, fastKrawtchouk_eq, truncCycleRunAux_eq] at hchk
  simp only [zero_add, decide_eq_true_eq] at hchk
  obtain ⟨hLw, h2wn, hcnt_le, hineq⟩ := hchk
  set cNW := Nat.choose n w
  set cNWr := Nat.choose n wr
  set cntSum := ∑ lam ∈ Finset.range L, cycleRunCount n w lam
  set headNum := ∑ lam ∈ Finset.range L, (cycleRunCount n w lam : ℤ) * krawtchouk n (2 * w - 2 * lam) wr
  have hsum_all_cnt : (∑ lam ∈ Finset.range w, cycleRunCount n w lam) = cNW := by
    have hmaps : ∀ x ∈ polySphere n w, cyclicOverlap x 1 ∈ Finset.range w := fun x hx =>
      Finset.mem_range.mpr (cyclicOverlap_lt_of_mem_sphere hw0 hwn hx)
    have hcard := Finset.card_eq_sum_card_fiberwise hmaps
    rw [polySphere_card] at hcard
    change (∑ lam ∈ Finset.range w, cycleRunCount n w lam) = Nat.choose n w
    rw [hcard]
    refine Finset.sum_congr rfl fun lam hlam =>
      (card_polySphere_overlap_eq hw0 hwn (Finset.mem_range.mp hlam)).symm
  have htail_cnt : (∑ lam ∈ Finset.Ico L w, cycleRunCount n w lam) = cNW - cntSum := by
    have hsplit : Finset.range w = Finset.range L ∪ Finset.Ico L w := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range L) (Finset.Ico L w) := by
      rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_range, Finset.mem_Ico] at hx ⊢; omega
    rw [hsplit, Finset.sum_union hdisj] at hsum_all_cnt
    omega
  have hcNW_pos : (0 : ℝ) < (cNW : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwn.le)
  have hcNWr_pos : (0 : ℝ) < (cNWr : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwr)
  have habs_a2xr : |a2xr n w wr| < (krawtchoukNorm n w wr) ^ 2 := by
    unfold a2xr
    rw [abs_div, abs_of_pos hcNW_pos]
    have hsplit : Finset.range w = Finset.range L ∪ Finset.Ico L w := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range L) (Finset.Ico L w) := by
      rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_range, Finset.mem_Ico] at hx ⊢; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead_eq : ∑ lam ∈ Finset.range L,
        (cycleRunCount n w lam : ℝ) * krawtchoukNorm n (2 * w - 2 * lam) wr =
        (headNum : ℝ) / (cNWr : ℝ) := by
      unfold krawtchoukNorm
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      congr 1
      dsimp only [headNum]; push_cast
      refine Finset.sum_congr rfl fun lam _ => by ring
    have htail_bd : |∑ lam ∈ Finset.Ico L w,
        (cycleRunCount n w lam : ℝ) * krawtchoukNorm n (2 * w - 2 * lam) wr| ≤
        ((cNW - cntSum : ℕ) : ℝ) := by
      calc
        |∑ lam ∈ Finset.Ico L w, (cycleRunCount n w lam : ℝ) * krawtchoukNorm n (2 * w - 2 * lam) wr|
            ≤ ∑ lam ∈ Finset.Ico L w,
                |(cycleRunCount n w lam : ℝ) * krawtchoukNorm n (2 * w - 2 * lam) wr| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ lam ∈ Finset.Ico L w, (cycleRunCount n w lam : ℝ) := by
              refine Finset.sum_le_sum fun lam _ => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hk1 := abs_krawtchoukNorm_le_one (n := n) (u := 2 * w - 2 * lam) (wr := wr) (by omega) hwr
              nlinarith [Nat.cast_nonneg (α := ℝ) (cycleRunCount n w lam)]
        _ = ((cNW - cntSum : ℕ) : ℝ) := by exact_mod_cast htail_cnt
    have htri : |(headNum : ℝ) / (cNWr : ℝ) +
        ∑ lam ∈ Finset.Ico L w, (cycleRunCount n w lam : ℝ) * krawtchoukNorm n (2 * w - 2 * lam) wr| ≤
        ((headNum.natAbs : ℝ) + ((cNW - cntSum : ℕ) : ℝ) * (cNWr : ℝ)) / (cNWr : ℝ) := by
      have h1 := abs_add_le ((headNum : ℝ) / (cNWr : ℝ))
        (∑ lam ∈ Finset.Ico L w, (cycleRunCount n w lam : ℝ) * krawtchoukNorm n (2 * w - 2 * lam) wr)
      have habs_h : |(headNum : ℝ) / (cNWr : ℝ)| = (headNum.natAbs : ℝ) / (cNWr : ℝ) := by
        rw [abs_div, abs_of_pos hcNWr_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs_h] at h1
      have hrew : ((headNum.natAbs : ℝ) + ((cNW - cntSum : ℕ) : ℝ) * (cNWr : ℝ)) / (cNWr : ℝ) =
          (headNum.natAbs : ℝ) / (cNWr : ℝ) + ((cNW - cntSum : ℕ) : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hcNWr_pos.ne']
      linarith
    rw [hhead_eq]
    refine (div_le_div_of_nonneg_right htri hcNW_pos.le).trans_lt ?_
    unfold krawtchoukNorm
    rw [div_pow, div_div, div_lt_div_iff₀ (mul_pos hcNWr_pos hcNW_pos) (pow_pos hcNWr_pos 2)]
    have hineqR : (((((headNum.natAbs + (cNW - cntSum) * cNWr) * cNWr : ℕ) : ℤ) : ℝ)) <
        (((krawtchouk n w wr * krawtchouk n w wr) * (cNW : ℤ) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hineq
    push_cast at hineqR
    have habs_cast : (headNum.natAbs : ℝ) = |(headNum : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs_cast]
    nlinarith [hcNWr_pos]
  have hsq_lt : (a2xr n w wr) ^ 2 < (krawtchoukNorm n w wr) ^ 4 := by
    have h1 : (a2xr n w wr) ^ 2 = |a2xr n w wr| ^ 2 := (sq_abs _).symm
    have h2 : (krawtchoukNorm n w wr) ^ 4 = ((krawtchoukNorm n w wr) ^ 2) ^ 2 := by ring
    rw [h1, h2]
    exact sq_lt_sq' (by linarith [abs_nonneg (a2xr n w wr)]) habs_a2xr
  have hprod_lt : (a2xr n w wr) ^ 2 * krawtchoukNorm n 2 we <
      (krawtchoukNorm n w wr) ^ 4 * (krawtchoukNorm n 1 we) ^ 2 := by
    calc
      (a2xr n w wr) ^ 2 * krawtchoukNorm n 2 we
          < (krawtchoukNorm n w wr) ^ 4 * krawtchoukNorm n 2 we :=
            mul_lt_mul_of_pos_right hsq_lt ha2e_pos
      _ ≤ (krawtchoukNorm n w wr) ^ 4 * (krawtchoukNorm n 1 we) ^ 2 :=
            mul_le_mul_of_nonneg_left ha2e_lt.le (by positivity)
  linarith

set_option maxRecDepth 4096 in
private theorem check_cov_128 : checkA2xrLtSq 17669 66 75 5 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_cov_192 : checkA2xrLtSq 35851 100 114 5 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_cov_256 : checkA2xrLtSq 57637 131 149 6 = true := by decide

/-- **Theorem 3.3 (HQC-128 Strict Negative Pairwise Covariance, 100% Unconditional):** -/
theorem cov_neg_hqc128 {i j : ZMod 17669} (hij : i ≠ j) :
    hqcRingExp 17669 66 75 75 (fun e' => (if e' i = 1 then 1 else 0) * (if e' j = 1 then 1 else 0)) -
      hqcRingExp 17669 66 75 75 (fun e' => if e' i = 1 then 1 else 0) *
      hqcRingExp 17669 66 75 75 (fun e' => if e' j = 1 then 1 else 0) < 0 := by
  have : Fact (Nat.Prime 17669) := ⟨hqc128_prime_and_prim2.1⟩
  exact cov_neg_of_check (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    check_cov_128 hij

/-- **Theorem 3.3 (HQC-192 Strict Negative Pairwise Covariance, 100% Unconditional):** -/
theorem cov_neg_hqc192 {i j : ZMod 35851} (hij : i ≠ j) :
    hqcRingExp 35851 100 114 114 (fun e' => (if e' i = 1 then 1 else 0) * (if e' j = 1 then 1 else 0)) -
      hqcRingExp 35851 100 114 114 (fun e' => if e' i = 1 then 1 else 0) *
      hqcRingExp 35851 100 114 114 (fun e' => if e' j = 1 then 1 else 0) < 0 := by
  have : Fact (Nat.Prime 35851) := ⟨hqc192_prime_and_prim2.1⟩
  exact cov_neg_of_check (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    check_cov_192 hij

/-- **Theorem 3.3 (HQC-256 Strict Negative Pairwise Covariance, 100% Unconditional):** -/
theorem cov_neg_hqc256 {i j : ZMod 57637} (hij : i ≠ j) :
    hqcRingExp 57637 131 149 149 (fun e' => (if e' i = 1 then 1 else 0) * (if e' j = 1 then 1 else 0)) -
      hqcRingExp 57637 131 149 149 (fun e' => if e' i = 1 then 1 else 0) *
      hqcRingExp 57637 131 149 149 (fun e' => if e' j = 1 then 1 else 0) < 0 := by
  have : Fact (Nat.Prime 57637) := ⟨hqc256_prime_and_prim2.1⟩
  exact cov_neg_of_check (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    check_cov_256 hij

end HqcDfr
