module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import HqcDfr.Params
public import HqcDfr.HoeffdingEhrenfest
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HqcDfr.RingBasic: Exact Cyclic Ring `F_2[X]/(X^n - 1)`, Krawtchouk Parity, Exact `p*` & Theorem 3.4

Layer 1 unconditional foundations on the exact unmodified HQC raw cyclic ring
`e' = x * r2 + y * r1 + e ∈ F_2[X] / (X^n - 1)`:
1. Exact cyclic ring model (`PolyRing`, `polySphere`, `unifPolyExp`, `cyclicMul`, `hqcRingExp`,
   `hqcIidShiftExp`).
2. Exact Krawtchouk polynomial & hypergeometric parity identity (`unifPolyExp_innerProd_signBit`,
   `abs_krawtchoukNorm_le_one`, `krawtchoukNorm_one`, `krawtchoukNorm_two`, `fastKrawtchouk`).
3. **Theorem 3.3 (Part A, `exact_marginal_hqc`):** Exact marginal bit error rate `p*`.
4. **Theorem 3.4 (`rn_without_to_iid`, `exact_marginal_iid_shifts`, `rn_hqc128_lt`, `rn_hqc192_lt`,
   `rn_hqc256_lt`):** Exact Radon-Nikodym without-replacement-to-i.i.d.-shifts comparison with
   exact overhead `(n^wr / (n)_wr)^2` (`+0.454 / +0.519 / +0.552` bits).
-/

@[expose] public section

namespace HqcDfr

open scoped BigOperators

/-! ### Part 1: Exact Cyclic Ring `F_2[X]/(X^n - 1)` & Exact HQC Error Distribution -/

/-- Elements of the cyclic ring `F_2[X] / (X^n - 1)` represented as coefficient maps `ZMod n → ZMod 2`. -/
abbrev PolyRing (n : ℕ) := ZMod n → ZMod 2

/-- Support of a cyclic ring element. -/
def polySupp {n : ℕ} [NeZero n] (x : PolyRing n) : Finset (ZMod n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

/-- Hamming weight of a cyclic ring element. -/
def polyWeight {n : ℕ} [NeZero n] (x : PolyRing n) : ℕ :=
  (polySupp x).card

/-- Indicator polynomial of a subset `S ⊆ ZMod n`. -/
def polyInd {n : ℕ} (S : Finset (ZMod n)) : PolyRing n :=
  fun i => if i ∈ S then 1 else 0

lemma polySupp_polyInd {n : ℕ} [NeZero n] (S : Finset (ZMod n)) : polySupp (polyInd S) = S := by
  ext i
  rw [polySupp, Finset.mem_filter]
  by_cases hi : i ∈ S <;> simp [polyInd, hi]

lemma polyInd_polySupp {n : ℕ} [NeZero n] (x : PolyRing n) : polyInd (polySupp x) = x := by
  funext i
  simp only [polyInd, polySupp, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_cases (x i) with h | h <;> simp [h]

/-- Exact weight sphere of polynomials of length `n` and Hamming weight `w`. -/
def polySphere (n w : ℕ) [NeZero n] : Finset (PolyRing n) :=
  Finset.univ.filter (fun x => polyWeight x = w)

lemma polySphere_card (n w : ℕ) [NeZero n] : (polySphere n w).card = Nat.choose n w := by
  have hbij : (polySphere n w).card =
      (Finset.powersetCard w (Finset.univ : Finset (ZMod n))).card := by
    refine Finset.card_bij (fun x _ => polySupp x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ h
      rw [← polyInd_polySupp x₁, ← polyInd_polySupp x₂, h]
    · intro S hS
      refine ⟨polyInd S, ?_, polySupp_polyInd S⟩
      rw [polySphere, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [polyWeight, polySupp_polyInd]; exact (Finset.mem_powersetCard.mp hS).2⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, ZMod.card]

/-- Uniform expectation over `polySphere n w`. -/
noncomputable def unifPolyExp (n w : ℕ) [NeZero n] (f : PolyRing n → ℝ) : ℝ :=
  (∑ x ∈ polySphere n w, f x) / (Nat.choose n w : ℝ)

lemma unifPolyExp_const {n w : ℕ} [NeZero n] (hw : w ≤ n) (c : ℝ) :
    unifPolyExp n w (fun _ => c) = c := by
  unfold unifPolyExp
  rw [Finset.sum_const, polySphere_card, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (Nat.choose_pos hw).ne')

lemma unifPolyExp_const_mul (n w : ℕ) [NeZero n] (c : ℝ) (f : PolyRing n → ℝ) :
    unifPolyExp n w (fun x => c * f x) = c * unifPolyExp n w f := by
  unfold unifPolyExp; rw [← Finset.mul_sum, mul_div_assoc]

lemma unifPolyExp_mul_const (n w : ℕ) [NeZero n] (c : ℝ) (f : PolyRing n → ℝ) :
    unifPolyExp n w (fun x => f x * c) = unifPolyExp n w f * c := by
  unfold unifPolyExp; rw [← Finset.sum_mul, mul_div_right_comm]

lemma unifPolyExp_add (n w : ℕ) [NeZero n] (f g : PolyRing n → ℝ) :
    unifPolyExp n w (fun x => f x + g x) = unifPolyExp n w f + unifPolyExp n w g := by
  unfold unifPolyExp; rw [Finset.sum_add_distrib, add_div]

lemma unifPolyExp_sub (n w : ℕ) [NeZero n] (f g : PolyRing n → ℝ) :
    unifPolyExp n w (fun x => f x - g x) = unifPolyExp n w f - unifPolyExp n w g := by
  unfold unifPolyExp; rw [Finset.sum_sub_distrib, sub_div]

lemma unifPolyExp_div_const (n w : ℕ) [NeZero n] (f : PolyRing n → ℝ) (c : ℝ) :
    unifPolyExp n w (fun x => f x / c) = unifPolyExp n w f / c := by
  unfold unifPolyExp; rw [← Finset.sum_div, div_right_comm]

lemma unifPolyExp_nonneg {n w : ℕ} [NeZero n] {f : PolyRing n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ unifPolyExp n w f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

lemma unifPolyExp_mono {n w : ℕ} [NeZero n] {f g : PolyRing n → ℝ} (hfg : ∀ x, f x ≤ g x) :
    unifPolyExp n w f ≤ unifPolyExp n w g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hfg x) (Nat.cast_nonneg _)

/-- Exact canonical conversion `PolyRing n → Vec n`. -/
def polyToVec {n : ℕ} [NeZero n] (x : PolyRing n) : Vec n :=
  fun i => x (i : ZMod n)

/-- Exact cyclic convolution multiplication in `F_2[X] / (X^n - 1)`. -/
def cyclicMul {n : ℕ} [NeZero n] (x r : PolyRing n) : PolyRing n :=
  fun i => ∑ j : ZMod n, x (i - j) * r j

/-- Exact raw cyclic ring HQC decryption error `e' = x * r2 + y * r1 + e`. -/
def hqcRingError {n : ℕ} [NeZero n] (x y r1 r2 e : PolyRing n) : PolyRing n :=
  cyclicMul x r2 + cyclicMul y r1 + e

/-- Exact uniform expectation over the unmodified HQC raw cyclic ring distribution. -/
noncomputable def hqcRingExp (n w wr we : ℕ) [NeZero n] (f : PolyRing n → ℝ) : ℝ :=
  unifPolyExp n w fun x =>
    unifPolyExp n w fun y =>
      unifPolyExp n wr fun r1 =>
        unifPolyExp n wr fun r2 =>
          unifPolyExp n we fun e => f (hqcRingError x y r1 r2 e)

/-- Polynomial formed by summing `wr` i.i.d. uniform monomials `X^(v a)` in `F_2[X]/(X^n - 1)`. -/
def iidShiftPoly {n wr : ℕ} [NeZero n] (v : Fin wr → ZMod n) : PolyRing n :=
  fun i => ∑ a : Fin wr, if v a = i then 1 else 0

/-- Exact uniform expectation over the i.i.d.-shift HQC cyclic ring distribution
`(x, y, v1, v2, e)` where `r1~ = ∑ X^(v1 a)`, `r2~ = ∑ X^(v2 a)`. -/
noncomputable def hqcIidShiftExp (n w wr we : ℕ) [NeZero n] (f : PolyRing n → ℝ) : ℝ :=
  unifPolyExp n w fun x =>
    unifPolyExp n w fun y =>
      (∑ v1 : Fin wr → ZMod n, ∑ v2 : Fin wr → ZMod n,
        unifPolyExp n we fun e =>
          f (hqcRingError x y (iidShiftPoly v1) (iidShiftPoly v2) e)) /
        ((n : ℝ) ^ wr * (n : ℝ) ^ wr)

/-! ### Part 2: Exact Krawtchouk Polynomial & Hypergeometric Parity Identity -/

/-- Exact integer binary Krawtchouk polynomial `K_wr(u; n) = ∑_j (-1)^j C(u, j) C(n - u, wr - j)`. -/
def krawtchouk (n u wr : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (wr + 1),
    ((-1 : ℤ) ^ j) * ((Nat.choose u j * Nat.choose (n - u) (wr - j) : ℕ) : ℤ)

/-- Normalized Krawtchouk value `K_wr(u; n) / C(n, wr) = E[(-1)^Hyp(n, u, wr)]`. -/
noncomputable def krawtchoukNorm (n u wr : ℕ) : ℝ :=
  (krawtchouk n u wr : ℝ) / (Nat.choose n wr : ℝ)

/-- Trivial bound `|krawtchoukNorm n u wr| <= 1` via Vandermonde's identity. -/
lemma abs_krawtchoukNorm_le_one {n u wr : ℕ} (hu : u ≤ n) (hwr : wr ≤ n) :
    |krawtchoukNorm n u wr| ≤ 1 := by
  unfold krawtchoukNorm krawtchouk
  have hpos : (0 : ℝ) < (Nat.choose n wr : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwr)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  push_cast
  calc
    |∑ j ∈ Finset.range (wr + 1),
        (-1 : ℝ) ^ j * ((Nat.choose u j : ℝ) * (Nat.choose (n - u) (wr - j) : ℝ))|
        ≤ ∑ j ∈ Finset.range (wr + 1),
            |(-1 : ℝ) ^ j * ((Nat.choose u j : ℝ) * (Nat.choose (n - u) (wr - j) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (wr + 1), (Nat.choose u j : ℝ) * (Nat.choose (n - u) (wr - j) : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    _ = (Nat.choose n wr : ℝ) := by
          have hv := Nat.add_choose_eq u (n - u) wr
          rw [Nat.add_sub_of_le hu, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => Nat.choose u a * Nat.choose (n - u) b) wr] at hv
          exact_mod_cast hv.symm

lemma krawtchoukNorm_one {n we : ℕ} (hn : 0 < n) (hwe : we ≤ n) :
    krawtchoukNorm n 1 we = ((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ) := by
  unfold krawtchoukNorm krawtchouk
  cases we with
  | zero => simp [hn.ne']
  | succ w' =>
    have hsplit : ∑ j ∈ Finset.range (w' + 2),
        ((-1 : ℤ) ^ j) * ((Nat.choose 1 j * Nat.choose (n - 1) (w' + 1 - j) : ℕ) : ℤ) =
        ((Nat.choose (n - 1) (w' + 1) : ℕ) : ℤ) - ((Nat.choose (n - 1) w' : ℕ) : ℤ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range w',
          ((-1 : ℤ) ^ (x + 1 + 1)) * ((Nat.choose 1 (x + 1 + 1) * Nat.choose (n - 1) (w' + 1 - (x + 1 + 1)) : ℕ) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hc : Nat.choose 1 (x + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc]
      rw [hrest, zero_add]
      simp [Nat.choose_self]
      ring
    rw [hsplit]
    have h1nat : n * Nat.choose (n - 1) w' = (w' + 1) * Nat.choose n (w' + 1) := by
      have h0 := Nat.add_one_mul_choose_eq (n - 1) w'
      rw [show n - 1 + 1 = n by omega] at h0
      linarith
    have h1 : (n : ℝ) * (Nat.choose (n - 1) w' : ℝ) = ((w' + 1 : ℕ) : ℝ) * (Nat.choose n (w' + 1) : ℝ) := by
      exact_mod_cast h1nat
    have h2nat : Nat.choose (n - 1) (w' + 1) + Nat.choose (n - 1) w' = Nat.choose n (w' + 1) := by
      have h0 := Nat.choose_succ_succ (n - 1) w'
      simp only [Nat.succ_eq_add_one, show n - 1 + 1 = n by omega] at h0
      omega
    have h2 : (Nat.choose (n - 1) (w' + 1) : ℝ) + (Nat.choose (n - 1) w' : ℝ) = (Nat.choose n (w' + 1) : ℝ) := by
      exact_mod_cast h2nat
    have hch_ne : (Nat.choose n (w' + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hwe).ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast at h1 ⊢
    rw [div_eq_div_iff hch_ne hn_ne]
    nlinarith

lemma krawtchoukNorm_two {n we : ℕ} (hn : 2 ≤ n) (hwe : we ≤ n) :
    krawtchoukNorm n 2 we =
      ((n : ℝ) * ((n : ℝ) - 1) - 4 * (we : ℝ) * ((n : ℝ) - (we : ℝ))) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  unfold krawtchoukNorm krawtchouk
  have hterm : ∑ j ∈ Finset.range (we + 1),
      ((-1 : ℤ) ^ j) * ((Nat.choose 2 j * Nat.choose (n - 2) (we - j) : ℕ) : ℤ) =
      ((Nat.choose (n - 2) we : ℕ) : ℤ) -
      (if 1 ≤ we then 2 * ((Nat.choose (n - 2) (we - 1) : ℕ) : ℤ) else 0) +
      (if 2 ≤ we then ((Nat.choose (n - 2) (we - 2) : ℕ) : ℤ) else 0) := by
    cases we with
    | zero => simp
    | succ w1 =>
      cases w1 with
      | zero => simp [Finset.sum_range_succ]; ring
      | succ w2 =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range w2,
            ((-1 : ℤ) ^ (x + 1 + 1 + 1)) *
              ((Nat.choose 2 (x + 1 + 1 + 1) * Nat.choose (n - 2) (w2 + 2 - (x + 1 + 1 + 1)) : ℕ) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hc : Nat.choose 2 (x + 1 + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hc]
        rw [hrest, zero_add]
        simp only [pow_zero, Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.cast_mul,
          show w2 + 1 + 1 - 1 = w2 + 1 by omega, show w2 + 1 + 1 - 2 = w2 by omega, Nat.choose_self,
          show (1 : ℕ) ≤ w2 + 1 + 1 by omega, show (2 : ℕ) ≤ w2 + 1 + 1 by omega, ↓reduceIte]
        have hc21 : Nat.choose 2 1 = 2 := by decide
        rw [hc21]
        norm_num; ring
  rw [hterm]
  have hch_ne : (Nat.choose n we : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hwe).ne'
  have hden_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hvand : (Nat.choose (n - 2) we : ℝ) +
      (if 1 ≤ we then 2 * (Nat.choose (n - 2) (we - 1) : ℝ) else 0) +
      (if 2 ≤ we then (Nat.choose (n - 2) (we - 2) : ℝ) else 0) = (Nat.choose n we : ℝ) := by
    have hv := Nat.add_choose_eq 2 (n - 2) we
    rw [show 2 + (n - 2) = n by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Nat.choose 2 a * Nat.choose (n - 2) b) we] at hv
    have hnat : ∑ j ∈ Finset.range (we + 1), Nat.choose 2 j * Nat.choose (n - 2) (we - j) =
        Nat.choose (n - 2) we + (if 1 ≤ we then 2 * Nat.choose (n - 2) (we - 1) else 0) +
        (if 2 ≤ we then Nat.choose (n - 2) (we - 2) else 0) := by
      cases we with
      | zero => simp
      | succ w1 =>
        cases w1 with
        | zero => simp [Finset.sum_range_succ]
        | succ w2 =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
          have hrest : ∑ x ∈ Finset.range w2,
              Nat.choose 2 (x + 1 + 1 + 1) * Nat.choose (n - 2) (w2 + 2 - (x + 1 + 1 + 1)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          rw [hrest, zero_add]
          have hc21 : Nat.choose 2 1 = 2 := by decide
          have hc22 : Nat.choose 2 2 = 1 := by decide
          simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul,
            show w2 + 1 + 1 - 1 = w2 + 1 by omega, show w2 + 1 + 1 - 2 = w2 by omega,
            show 1 ≤ w2 + 1 + 1 by omega, show 2 ≤ w2 + 1 + 1 by omega, ↓reduceIte]
          rw [hc21, hc22]; omega
    rw [hnat] at hv
    have hR : ((Nat.choose (n - 2) we + (if 1 ≤ we then 2 * Nat.choose (n - 2) (we - 1) else 0) +
        (if 2 ≤ we then Nat.choose (n - 2) (we - 2) else 0) : ℕ) : ℝ) = (Nat.choose n we : ℝ) := by
      exact_mod_cast hv.symm
    push_cast at hR
    simpa [apply_ite Nat.cast] using hR
  have hmid : (n : ℝ) * ((n : ℝ) - 1) * (if 1 ≤ we then (Nat.choose (n - 2) (we - 1) : ℝ) else 0) =
      (we : ℝ) * ((n : ℝ) - (we : ℝ)) * (Nat.choose n we : ℝ) := by
    cases we with
    | zero => simp
    | succ w1 =>
      have hge1 : 1 ≤ w1 + 1 := by omega
      simp only [hge1, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : n * Nat.choose (n - 1) w1 = (w1 + 1) * Nat.choose n (w1 + 1) := by
        have h0 := Nat.add_one_mul_choose_eq (n - 1) w1
        rw [show n - 1 + 1 = n by omega] at h0
        linarith
      have h2 : (n - 1) * Nat.choose (n - 2) w1 = (n - 1 - w1) * Nat.choose (n - 1) w1 := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show w1 ≤ n - 1 by omega)
        by_cases hlt : w1 ≤ n - 2
        · have hch2 := Nat.choose_mul_factorial_mul_factorial hlt
          have hf1 : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) := by
            have := Nat.factorial_succ (n - 2); rwa [show n - 2 + 1 = n - 1 by omega] at this
          have hf2 : Nat.factorial (n - 1 - w1) = (n - 1 - w1) * Nat.factorial (n - 2 - w1) := by
            have := Nat.factorial_succ (n - 2 - w1); rwa [show n - 2 - w1 + 1 = n - 1 - w1 by omega] at this
          have heq : (n - 1) * (Nat.choose (n - 2) w1 * Nat.factorial w1 * Nat.factorial (n - 2 - w1)) =
              (n - 1 - w1) * (Nat.choose (n - 1) w1 * Nat.factorial w1 * Nat.factorial (n - 2 - w1)) := by
            calc
              (n - 1) * (Nat.choose (n - 2) w1 * Nat.factorial w1 * Nat.factorial (n - 2 - w1))
                  = (n - 1) * Nat.factorial (n - 2) := by rw [hch2]
              _ = Nat.factorial (n - 1) := hf1.symm
              _ = Nat.choose (n - 1) w1 * Nat.factorial w1 * Nat.factorial (n - 1 - w1) := hch.symm
              _ = Nat.choose (n - 1) w1 * Nat.factorial w1 * ((n - 1 - w1) * Nat.factorial (n - 2 - w1)) := by rw [hf2]
              _ = (n - 1 - w1) * (Nat.choose (n - 1) w1 * Nat.factorial w1 * Nat.factorial (n - 2 - w1)) := by ring
          have hpos : 0 < Nat.factorial w1 * Nat.factorial (n - 2 - w1) :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          have heq' : ((n - 1) * Nat.choose (n - 2) w1) * (Nat.factorial w1 * Nat.factorial (n - 2 - w1)) =
              ((n - 1 - w1) * Nat.choose (n - 1) w1) * (Nat.factorial w1 * Nat.factorial (n - 2 - w1)) := by
            linarith
          exact Nat.eq_of_mul_eq_mul_right hpos heq'
        · have heq : w1 = n - 1 := by omega
          subst heq
          simp [Nat.choose_eq_zero_of_lt (show n - 2 < n - 1 by omega)]
      have hcomb : n * (n - 1) * Nat.choose (n - 2) w1 = (w1 + 1) * (n - 1 - w1) * Nat.choose n (w1 + 1) := by
        calc
          n * (n - 1) * Nat.choose (n - 2) w1 = n * ((n - 1) * Nat.choose (n - 2) w1) := by ring
          _ = n * ((n - 1 - w1) * Nat.choose (n - 1) w1) := by rw [h2]
          _ = (n - 1 - w1) * (n * Nat.choose (n - 1) w1) := by ring
          _ = (n - 1 - w1) * ((w1 + 1) * Nat.choose n (w1 + 1)) := by rw [h1]
          _ = (w1 + 1) * (n - 1 - w1) * Nat.choose n (w1 + 1) := by ring
      have hcombR : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) w1 : ℝ) =
          ((w1 + 1 : ℕ) : ℝ) * ((n - 1 - w1 : ℕ) : ℝ) * (Nat.choose n (w1 + 1) : ℝ) := by
        exact_mod_cast hcomb
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcombR
      push_cast at hcombR ⊢
      linarith
  rw [div_eq_div_iff hch_ne hden_ne]
  have hcast_lhs : ((((Nat.choose (n - 2) we : ℕ) : ℤ) -
      (if 1 ≤ we then 2 * ((Nat.choose (n - 2) (we - 1) : ℕ) : ℤ) else 0) +
      (if 2 ≤ we then ((Nat.choose (n - 2) (we - 2) : ℕ) : ℤ) else 0) : ℤ) : ℝ) =
      (Nat.choose n we : ℝ) - 4 * (if 1 ≤ we then (Nat.choose (n - 2) (we - 1) : ℝ) else 0) := by
    have hsplit : ((((Nat.choose (n - 2) we : ℕ) : ℤ) -
        (if 1 ≤ we then 2 * ((Nat.choose (n - 2) (we - 1) : ℕ) : ℤ) else 0) +
        (if 2 ≤ we then ((Nat.choose (n - 2) (we - 2) : ℕ) : ℤ) else 0) : ℤ) : ℝ) =
        (Nat.choose (n - 2) we : ℝ) -
        (if 1 ≤ we then 2 * (Nat.choose (n - 2) (we - 1) : ℝ) else 0) +
        (if 2 ≤ we then (Nat.choose (n - 2) (we - 2) : ℝ) else 0) := by
      push_cast
      split_ifs <;> ring
    rw [hsplit]
    split_ifs at hvand ⊢ <;> linarith
  rw [hcast_lhs]
  nlinarith

/-- Linear-time kernel Krawtchouk evaluator using exact incremental binomials. -/
def fastKrawtchoukAux (u m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _, _, _, acc => acc
  | steps + 1, j, r, c1, c2, sgn, acc =>
    let acc' := acc + sgn * ((c1 * c2 : ℕ) : ℤ)
    let c1' := c1 * (u - j) / (j + 1)
    let c2' := if r = 0 then 0 else c2 * r / (m - r + 1)
    fastKrawtchoukAux u m steps (j + 1) (r - 1) c1' c2' (-sgn) acc'

def fastKrawtchouk (n u wr : ℕ) : ℤ :=
  if u + wr ≤ n then
    let c2_0 := fastChoose (n - u) wr
    fastKrawtchoukAux u (n - u) (wr + 1) 0 wr 1 c2_0 1 0
  else
    krawtchouk n u wr

private lemma fastKrawtchoukAux_eq (u m : ℕ) :
    ∀ (steps j r : ℕ) (sgn acc : ℤ), r ≤ m → steps ≤ r + 1 →
      fastKrawtchoukAux u m steps j r (Nat.choose u j) (Nat.choose m r) sgn acc =
        acc + ∑ i ∈ Finset.range steps,
          (sgn * (-1 : ℤ) ^ i) * ((Nat.choose u (j + i) * Nat.choose m (r - i) : ℕ) : ℤ)
  | 0, _, _, _, acc, _, _ => by simp [fastKrawtchoukAux]
  | steps + 1, j, r, sgn, acc, hrm, hsteps => by
    unfold fastKrawtchoukAux
    have hc1 : Nat.choose u j * (u - j) / (j + 1) = Nat.choose u (j + 1) := by
      have hmul := Nat.choose_succ_right_eq u j
      have h1 : Nat.choose u j * (u - j) = Nat.choose u (j + 1) * (j + 1) := by
        simpa [Nat.mul_comm] using hmul.symm
      rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos j)]
    cases r with
    | zero =>
      have hst0 : steps = 0 := by omega
      subst hst0
      simp [fastKrawtchoukAux]
    | succ r' =>
      have hc2 : (if r' + 1 = 0 then 0 else Nat.choose m (r' + 1) * (r' + 1) / (m - (r' + 1) + 1)) =
          Nat.choose m r' := by
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hmul := Nat.choose_succ_right_eq m r'
        have hsub : m - (r' + 1) + 1 = m - r' := by omega
        have hpos : 0 < m - r' := by omega
        rw [hsub, hmul, Nat.mul_div_cancel _ hpos]
      rw [hc1, hc2, show r' + 1 - 1 = r' by omega,
        fastKrawtchoukAux_eq u m steps (j + 1) r' (-sgn) _ (by omega) (by omega)]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.add_zero, Nat.sub_zero]
      have hshift :
          ∑ x ∈ Finset.range steps,
            (-sgn * (-1 : ℤ) ^ x) * ((Nat.choose u (j + 1 + x) * Nat.choose m (r' - x) : ℕ) : ℤ) =
          ∑ x ∈ Finset.range steps,
            (sgn * (-1 : ℤ) ^ (x + 1)) *
              ((Nat.choose u (j + (x + 1)) * Nat.choose m (r' + 1 - (x + 1)) : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : j + 1 + x = j + (x + 1) := by omega
        have h2 : r' - x = r' + 1 - (x + 1) := by omega
        rw [h1, h2, pow_succ]; ring
      rw [hshift]; ring

lemma fastKrawtchouk_eq (n u wr : ℕ) : fastKrawtchouk n u wr = krawtchouk n u wr := by
  unfold fastKrawtchouk
  split_ifs with hle
  · dsimp only
    rw [fastChoose_eq]
    have h := fastKrawtchoukAux_eq u (n - u) (wr + 1) 0 wr 1 0 (by omega) le_rfl
    simpa [krawtchouk] using h
  · rfl

/-- Sign character `(-1)^b` on `ZMod 2`. -/
def signBit (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

lemma signBit_add (a b : ZMod 2) : signBit (a + b) = signBit a * signBit b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [signBit, h11]

lemma signBit_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signBit (∑ i ∈ s, f i) = ∏ i ∈ s, signBit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, signBit_add, ih]

lemma indicator_eq_one_sub_signBit (b : ZMod 2) :
    (if b = 1 then (1 : ℝ) else 0) = (1 - signBit b) / 2 := by
  rcases zmod2_cases b with rfl | rfl <;> norm_num [signBit]

lemma signBit_innerProd_eq_neg_one_pow {n : ℕ} [NeZero n] (a r : PolyRing n) :
    signBit (∑ j : ZMod n, a j * r j) = (-1 : ℝ) ^ (polySupp a ∩ polySupp r).card := by
  rw [signBit_sum]
  have hterm : ∀ j : ZMod n, signBit (a j * r j) = if j ∈ polySupp a ∩ polySupp r then (-1 : ℝ) else 1 := by
    intro j
    simp only [polySupp, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (a j) with ha | ha <;> rcases zmod2_cases (r j) with hr | hr <;>
      simp [ha, hr, signBit]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2
  ext j; simp

/-- Exact hypergeometric overlap count on `polySphere n wr`. -/
lemma card_polySphere_inter {n wr : ℕ} [NeZero n] (A : Finset (ZMod n)) {j : ℕ} (hj : j ≤ wr) :
    ((polySphere n wr).filter (fun r => (A ∩ polySupp r).card = j)).card =
      Nat.choose A.card j * Nat.choose (n - A.card) (wr - j) := by
  have hbij : ((polySphere n wr).filter (fun r => (A ∩ polySupp r).card = j)).card =
      (Finset.powersetCard j A ×ˢ Finset.powersetCard (wr - j) Aᶜ).card := by
    refine Finset.card_bij (fun r _ => (A ∩ polySupp r, Aᶜ ∩ polySupp r)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, polySphere, Finset.mem_univ, true_and] at hr
      obtain ⟨hwr, hinter⟩ := hr
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_left, hinter⟩, ⟨Finset.inter_subset_left, ?_⟩⟩
      have hdisj : Disjoint (A ∩ polySupp r) (Aᶜ ∩ polySupp r) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1) (Finset.mem_inter.mp hx1).1
      have hunion : (A ∩ polySupp r) ∪ (Aᶜ ∩ polySupp r) = polySupp r := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, hinter] at hcard
      have hwr' : (polySupp r).card = wr := hwr
      dsimp only; omega
    · intro r₁ _ r₂ _ h
      have h1 : A ∩ polySupp r₁ = A ∩ polySupp r₂ := congrArg Prod.fst h
      have h2 : Aᶜ ∩ polySupp r₁ = Aᶜ ∩ polySupp r₂ := congrArg Prod.snd h
      have hunion : ∀ r : PolyRing n, (A ∩ polySupp r) ∪ (Aᶜ ∩ polySupp r) = polySupp r := by
        intro r; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hsupp : polySupp r₁ = polySupp r₂ := by rw [← hunion r₁, ← hunion r₂, h1, h2]
      rw [← polyInd_polySupp r₁, ← polyInd_polySupp r₂, hsupp]
    · rintro ⟨S1, S2⟩ hS
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hS
      obtain ⟨⟨hS1A, hS1c⟩, ⟨hS2Ac, hS2c⟩⟩ := hS
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_compl.mp (hS2Ac hx2)) (hS1A hx1)
      have hinter : A ∩ (S1 ∪ S2) = S1 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxA, hx1 | hx2⟩
          · exact hx1
          · exact absurd hxA (Finset.mem_compl.mp (hS2Ac hx2))
        · intro hx1; exact ⟨hS1A hx1, Or.inl hx1⟩
      refine ⟨polyInd (S1 ∪ S2), ?_, ?_⟩
      · rw [Finset.mem_filter, polySphere, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [polyWeight, polySupp_polyInd, Finset.card_union_of_disjoint hdisj, hS1c, hS2c]
          exact Nat.add_sub_of_le hj
        · rw [polySupp_polyInd, hinter, hS1c]
      · rw [polySupp_polyInd]
        apply Prod.ext
        · exact hinter
        · ext x; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxAc, hx1 | hx2⟩
            · exact absurd (hS1A hx1) (Finset.mem_compl.mp hxAc)
            · exact hx2
          · intro hx2; exact ⟨hS2Ac hx2, Or.inr hx2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_compl, ZMod.card]

/-- **Exact Krawtchouk Hypergeometric Parity Identity:**
For any `a : PolyRing n`, `E_{r ~ Unif(S_wr)}[(-1)^(⟨a, r⟩)] = K_wr(wt(a); n) / C(n, wr)`. -/
theorem unifPolyExp_innerProd_signBit {n wr : ℕ} [NeZero n] (a : PolyRing n) :
    unifPolyExp n wr (fun r => signBit (∑ j : ZMod n, a j * r j)) =
      krawtchoukNorm n (polyWeight a) wr := by
  unfold unifPolyExp krawtchoukNorm krawtchouk
  congr 1
  simp_rw [signBit_innerProd_eq_neg_one_pow]
  have hmaps : ∀ r ∈ polySphere n wr, (polySupp a ∩ polySupp r).card ∈ Finset.range (wr + 1) := by
    intro r hr
    have hwr : (polySupp r).card = wr := (Finset.mem_filter.mp hr).2
    have hle : (polySupp a ∩ polySupp r).card ≤ (polySupp r).card :=
      Finset.card_le_card Finset.inter_subset_right
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => (polySupp a ∩ polySupp r).card) hmaps]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ wr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hconst : ∀ r ∈ (polySphere n wr).filter (fun r => (polySupp a ∩ polySupp r).card = j),
      (-1 : ℝ) ^ (polySupp a ∩ polySupp r).card = (-1 : ℝ) ^ j := fun r hr => by
    rw [(Finset.mem_filter.mp hr).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_polySphere_inter (polySupp a) hj_le]
  change ((Nat.choose (polyWeight a) j * Nat.choose (n - polyWeight a) (wr - j) : ℕ) : ℝ) * (-1 : ℝ) ^ j = _
  push_cast
  ring

/-! ### Part 3: Theorem 3.3 Part A (Exact Marginal `p*`) -/

lemma polyWeight_shift_rev {n : ℕ} [NeZero n] (x : PolyRing n) (i : ZMod n) :
    polyWeight (fun j : ZMod n => x (i - j)) = polyWeight x := by
  unfold polyWeight polySupp
  refine Finset.card_bij (fun j _ => i - j) ?_ ?_ ?_
  · intro j hj; simpa using hj
  · intro j₁ _ j₂ _ h; exact sub_right_injective h
  · intro k hk
    refine ⟨i - k, ?_, sub_sub_cancel i k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rwa [sub_sub_cancel]

lemma hqcRingExp_signBit {n w wr we : ℕ} [NeZero n]
    (hw : w ≤ n) (hwr : wr ≤ n) (hwe : we ≤ n) (i : ZMod n) :
    hqcRingExp n w wr we (fun e' => signBit (e' i)) =
      (krawtchoukNorm n w wr) ^ 2 * krawtchoukNorm n 1 we := by
  have _ := hwr; have _ := hwe
  unfold hqcRingExp hqcRingError
  have he_eval : ∀ x y r1 r2 : PolyRing n,
      unifPolyExp n we (fun e => signBit ((cyclicMul x r2 + cyclicMul y r1 + e) i)) =
      signBit ((cyclicMul x r2) i) * signBit ((cyclicMul y r1) i) * krawtchoukNorm n 1 we := by
    intro x y r1 r2
    have hrew : ∀ e : PolyRing n,
        signBit ((cyclicMul x r2 + cyclicMul y r1 + e) i) =
        (signBit ((cyclicMul x r2) i) * signBit ((cyclicMul y r1) i)) * signBit (e i) := by
      intro e
      change signBit ((cyclicMul x r2) i + (cyclicMul y r1) i + e i) = _
      rw [signBit_add, signBit_add]
    simp_rw [hrew]
    rw [unifPolyExp_const_mul]
    congr 1
    let ei : PolyRing n := fun j => if j = i then 1 else 0
    have hei_wt : polyWeight ei = 1 := by
      unfold polyWeight polySupp ei
      have : Finset.univ.filter (fun j : ZMod n => (if j = i then (1 : ZMod 2) else 0) ≠ 0) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hji : j = i <;> simp [hji]
      rw [this, Finset.card_singleton]
    have hei_ip : ∀ e : PolyRing n, e i = ∑ j : ZMod n, ei j * e j := by intro e; simp [ei]
    simp_rw [hei_ip]
    rw [unifPolyExp_innerProd_signBit ei, hei_wt]
  simp_rw [he_eval]
  have h1 : ∀ x ∈ polySphere n w, ∀ y ∈ polySphere n w,
      unifPolyExp n wr (fun r1 =>
        unifPolyExp n wr (fun r2 =>
          signBit ((cyclicMul x r2) i) * signBit ((cyclicMul y r1) i) * krawtchoukNorm n 1 we)) =
      (krawtchoukNorm n w wr) ^ 2 * krawtchoukNorm n 1 we := by
    intro x hx y hy
    have hwx : polyWeight x = w := (Finset.mem_filter.mp hx).2
    have hwy : polyWeight y = w := (Finset.mem_filter.mp hy).2
    have hr2 : ∀ r1 : PolyRing n,
        unifPolyExp n wr (fun r2 =>
          signBit ((cyclicMul x r2) i) * signBit ((cyclicMul y r1) i) * krawtchoukNorm n 1 we) =
        (signBit ((cyclicMul y r1) i) * krawtchoukNorm n 1 we) * krawtchoukNorm n w wr := by
      intro r1
      have hrew : ∀ r2 : PolyRing n,
          signBit ((cyclicMul x r2) i) * signBit ((cyclicMul y r1) i) * krawtchoukNorm n 1 we =
          (signBit ((cyclicMul y r1) i) * krawtchoukNorm n 1 we) *
            signBit (∑ j : ZMod n, x (i - j) * r2 j) := by
        intro r2; unfold cyclicMul; ring
      simp_rw [hrew]
      rw [unifPolyExp_const_mul, unifPolyExp_innerProd_signBit, polyWeight_shift_rev, hwx]
    simp_rw [hr2]
    have hrew1 : ∀ r1 : PolyRing n,
        (signBit ((cyclicMul y r1) i) * krawtchoukNorm n 1 we) * krawtchoukNorm n w wr =
        (krawtchoukNorm n 1 we * krawtchoukNorm n w wr) *
          signBit (∑ j : ZMod n, y (i - j) * r1 j) := by
      intro r1; unfold cyclicMul; ring
    simp_rw [hrew1]
    rw [unifPolyExp_const_mul, unifPolyExp_innerProd_signBit, polyWeight_shift_rev, hwy]
    ring
  have hx_eq : ∀ x ∈ polySphere n w,
      unifPolyExp n w (fun y =>
        unifPolyExp n wr (fun r1 =>
          unifPolyExp n wr (fun r2 =>
            signBit ((cyclicMul x r2) i) * signBit ((cyclicMul y r1) i) * krawtchoukNorm n 1 we))) =
      (krawtchoukNorm n w wr) ^ 2 * krawtchoukNorm n 1 we := by
    intro x hx
    rw [unifPolyExp, Finset.sum_congr rfl (fun y hy => h1 x hx y hy), Finset.sum_const,
      polySphere_card, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hw).ne')]
  rw [unifPolyExp, Finset.sum_congr rfl hx_eq, Finset.sum_const, polySphere_card, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hw).ne')]

/-- **Theorem 3.3 (Part A: Exact Marginal `p*` on the Raw Cyclic Ring):**
For every `i : ZMod n`, `Pr[e'_i = 1] = (1 - (K_wr(w; n) / C(n, wr))^2 * (n - 2*we) / n) / 2`. -/
theorem exact_marginal_hqc {n w wr we : ℕ} [NeZero n]
    (hw : w ≤ n) (hwr : wr ≤ n) (hwe : we ≤ n) (i : ZMod n) :
    hqcRingExp n w wr we (fun e' => if e' i = 1 then 1 else 0) =
      (1 - (krawtchoukNorm n w wr) ^ 2 * (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ))) / 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : hqcRingExp n w wr we (fun e' => if e' i = 1 then 1 else 0) =
      (1 - hqcRingExp n w wr we (fun e' => signBit (e' i))) / 2 := by
    unfold hqcRingExp
    simp_rw [indicator_eq_one_sub_signBit, unifPolyExp_div_const, unifPolyExp_sub,
      unifPolyExp_const hwe 1, unifPolyExp_const hwr 1, unifPolyExp_const hw 1]
  rw [h1, hqcRingExp_signBit hw hwr hwe i, krawtchoukNorm_one hn hwe]

/-! ### Part 4: Theorem 3.4 (Exact Radon-Nikodym Reduction to I.I.D. Shifts) -/

/-- Exact Radon-Nikodym factor `RN(r1, r2) = (n^wr / (n)_wr)^2`. -/
noncomputable def rnFactor (n wr : ℕ) : ℝ :=
  ((n : ℝ) ^ wr / (Nat.descFactorial n wr : ℝ)) ^ 2

private lemma sum_polySphere_le_sum_iidShifts {n wr : ℕ} [NeZero n] (hwr : wr ≤ n)
    (G : PolyRing n → ℝ) (hG : ∀ r, 0 ≤ G r) :
    unifPolyExp n wr G ≤
      ((n : ℝ) ^ wr / (Nat.descFactorial n wr : ℝ)) *
        ((∑ v : Fin wr → ZMod n, G (iidShiftPoly v)) / (n : ℝ) ^ wr) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdesc_eq : (Nat.descFactorial n wr : ℝ) = (Nat.factorial wr : ℝ) * (Nat.choose n wr : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n wr
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial n wr : ℝ) := by
    rw [hdesc_eq]; exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.choose_pos hwr))
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ wr := pow_pos (Nat.cast_pos.mpr hn) wr
  have hfac_ne : (Nat.factorial wr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero wr)
  -- Step 1: Drop non-injective tuples `v : Fin wr → ZMod n`
  have hsub_le : (∑ v ∈ (Finset.univ : Finset (Fin wr → ZMod n)).filter Function.Injective,
      G (iidShiftPoly v)) ≤ ∑ v : Fin wr → ZMod n, G (iidShiftPoly v) :=
    Finset.sum_le_univ_sum_of_nonneg fun v => hG (iidShiftPoly v)
  -- Step 2: Every injective `v` maps into `polySphere n wr` with fiber size `wr!`
  have hinj_mem : ∀ v : Fin wr → ZMod n, Function.Injective v → iidShiftPoly v ∈ polySphere n wr := by
    intro v hv
    have hsupp : polySupp (iidShiftPoly v) = Finset.univ.image v := by
      ext i
      rw [polySupp, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_image]
      by_cases hi : ∃ a : Fin wr, v a = i
      · obtain ⟨a, rfl⟩ := hi
        have hsum : iidShiftPoly v (v a) = 1 := by
          unfold iidShiftPoly
          have h1 : ∀ b : Fin wr, (if v b = v a then (1 : ZMod 2) else 0) = if b = a then 1 else 0 := by
            intro b; by_cases hba : b = a
            · simp [hba]
            · have : v b ≠ v a := fun h => hba (hv h)
              simp [hba, this]
          simp [h1]
        rw [hsum]
        exact ⟨fun _ => ⟨a, rfl⟩, fun _ => one_ne_zero⟩
      · push Not at hi
        have hsum : iidShiftPoly v i = 0 := by
          unfold iidShiftPoly
          exact Finset.sum_eq_zero fun b _ => by simp [hi b]
        rw [hsum]
        exact ⟨fun h => absurd rfl h, fun ⟨a, ha⟩ => absurd ha (hi a)⟩
    rw [polySphere, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [polyWeight, hsupp, Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hfib_card : ∀ r ∈ polySphere n wr,
      ((Finset.univ.filter Function.Injective).filter (fun v : Fin wr → ZMod n => iidShiftPoly v = r)).card =
      Nat.factorial wr := by
    intro r hr
    have hwr_r : (polySupp r).card = wr := (Finset.mem_filter.mp hr).2
    have hbij : ((Finset.univ.filter Function.Injective).filter
        (fun v : Fin wr → ZMod n => iidShiftPoly v = r)).card = Fintype.card (Fin wr ≃ polySupp r) := by
      refine Finset.card_bij
        (fun v hv => Equiv.ofBijective
          (fun a : Fin wr => ⟨v a, by
            have hv1 := Finset.mem_filter.mp hv
            have hinv : Function.Injective v := (Finset.mem_filter.mp hv1.1).2
            rw [← hv1.2]
            have hsum : iidShiftPoly v (v a) = 1 := by
              unfold iidShiftPoly
              have h1 : ∀ b : Fin wr, (if v b = v a then (1 : ZMod 2) else 0) = if b = a then 1 else 0 := by
                intro b; by_cases hba : b = a
                · simp [hba]
                · have hne : v b ≠ v a := fun h => hba (hinv h)
                  simp [hba, hne]
              simp [h1]
            simp [polySupp, hsum]⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a₁ a₂ h => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2 (congrArg Subtype.val h), by
              rw [Fintype.card_fin, Fintype.card_coe, hwr_r]⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro v₁ _ v₂ _ h; funext a; exact congrArg Subtype.val (Equiv.congr_fun h a)
      · intro e _
        refine ⟨fun a => (e a).1, ?_, ?_⟩
        · have he_inj : Function.Injective (fun a => (e a).1) := fun a₁ a₂ h => e.injective (Subtype.ext h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_inj⟩, ?_⟩
          funext i
          unfold iidShiftPoly
          by_cases hi : i ∈ polySupp r
          · have hsum : (∑ a : Fin wr, if (e a).1 = i then (1 : ZMod 2) else 0) = 1 := by
              have h1 : ∀ a : Fin wr, (if (e a).1 = i then (1 : ZMod 2) else 0) =
                  if a = e.symm ⟨i, hi⟩ then 1 else 0 := by
                intro a; by_cases ha : a = e.symm ⟨i, hi⟩
                · subst ha; simp
                · have hne : (e a).1 ≠ i := fun h => ha (by
                    have : e a = ⟨i, hi⟩ := Subtype.ext h
                    rw [← this, e.symm_apply_apply])
                  simp [ha, hne]
              simp [h1]
            rw [hsum]
            have hne := (Finset.mem_filter.mp hi).2
            rcases zmod2_cases (r i) with hr0 | hr1
            · exact absurd hr0 hne
            · exact hr1.symm
          · have hsum : (∑ a : Fin wr, if (e a).1 = i then (1 : ZMod 2) else 0) = 0 :=
              Finset.sum_eq_zero fun a _ => by
                have hne : (e a).1 ≠ i := fun h => hi (h ▸ (e a).2)
                simp [hne]
            rw [hsum]
            simp only [polySupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            exact hi.symm
        · ext a; rfl
    have e_id : Fin wr ≃ polySupp r := Fintype.equivOfCardEq (by simp [hwr_r])
    rw [hbij, Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin wr)) e_id.symm),
      Fintype.card_perm, Fintype.card_fin]
  have hsum_inj : (∑ v ∈ (Finset.univ : Finset (Fin wr → ZMod n)).filter Function.Injective,
      G (iidShiftPoly v)) = (Nat.factorial wr : ℝ) * ∑ r ∈ polySphere n wr, G r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := iidShiftPoly)
      (fun v hv => hinj_mem v (Finset.mem_filter.mp hv).2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hconst : ∀ v ∈ ((Finset.univ : Finset (Fin wr → ZMod n)).filter Function.Injective).filter
          (fun v => iidShiftPoly v = r),
        G (iidShiftPoly v) = G r := fun v hv => by rw [(Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card r hr]
  unfold unifPolyExp
  have hrew : ((n : ℝ) ^ wr / (Nat.descFactorial n wr : ℝ)) *
      ((∑ v : Fin wr → ZMod n, G (iidShiftPoly v)) / (n : ℝ) ^ wr) =
      (∑ v : Fin wr → ZMod n, G (iidShiftPoly v)) / (Nat.descFactorial n wr : ℝ) := by
    field_simp [hn_pos.ne', hdesc_pos.ne']
  rw [hrew, hdesc_eq]
  have h1 : (∑ r ∈ polySphere n wr, G r) / (Nat.choose n wr : ℝ) =
      ((Nat.factorial wr : ℝ) * ∑ r ∈ polySphere n wr, G r) /
        ((Nat.factorial wr : ℝ) * (Nat.choose n wr : ℝ)) := by
    rw [mul_div_mul_left _ _ hfac_ne]
  rw [h1, ← hsum_inj]
  exact div_le_div_of_nonneg_right hsub_le (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.choose_pos hwr))).le

/-- **Theorem 3.4 (Exact Radon-Nikodym Without-Replacement to I.I.D. Shifts Reduction):**
For ANY nonnegative observable `f : PolyRing n → ℝ`:
`hqcRingExp n w wr we f ≤ rnFactor n wr * hqcIidShiftExp n w wr we f`. -/
theorem rn_without_to_iid {n w wr we : ℕ} [NeZero n] (hwr : wr ≤ n)
    {f : PolyRing n → ℝ} (hf : ∀ z, 0 ≤ f z) :
    hqcRingExp n w wr we f ≤ rnFactor n wr * hqcIidShiftExp n w wr we f := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial n wr : ℝ) := by
    rw [show (Nat.descFactorial n wr : ℝ) = (Nat.factorial wr : ℝ) * (Nat.choose n wr : ℝ) by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n wr]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.choose_pos hwr))
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ wr := pow_pos (Nat.cast_pos.mpr hn) wr
  have hrat_nn : 0 ≤ (n : ℝ) ^ wr / (Nat.descFactorial n wr : ℝ) := div_nonneg hn_pos.le hdesc_pos.le
  unfold hqcRingExp hqcIidShiftExp rnFactor
  rw [← unifPolyExp_const_mul]
  refine unifPolyExp_mono fun x => ?_
  rw [← unifPolyExp_const_mul]
  refine unifPolyExp_mono fun y => ?_
  have hstep1 : unifPolyExp n wr (fun r1 =>
      unifPolyExp n wr (fun r2 =>
        unifPolyExp n we (fun e => f (hqcRingError x y r1 r2 e)))) ≤
      ((n : ℝ) ^ wr / (Nat.descFactorial n wr : ℝ)) *
        ((∑ v1 : Fin wr → ZMod n,
          unifPolyExp n wr (fun r2 =>
            unifPolyExp n we (fun e => f (hqcRingError x y (iidShiftPoly v1) r2 e)))) /
          (n : ℝ) ^ wr) :=
    sum_polySphere_le_sum_iidShifts hwr _
      (fun _ => unifPolyExp_nonneg fun _ => unifPolyExp_nonneg fun _ => hf _)
  refine hstep1.trans ?_
  have hstep2 : ∀ v1 : Fin wr → ZMod n,
      unifPolyExp n wr (fun r2 =>
        unifPolyExp n we (fun e => f (hqcRingError x y (iidShiftPoly v1) r2 e))) ≤
      ((n : ℝ) ^ wr / (Nat.descFactorial n wr : ℝ)) *
        ((∑ v2 : Fin wr → ZMod n,
          unifPolyExp n we (fun e => f (hqcRingError x y (iidShiftPoly v1) (iidShiftPoly v2) e))) /
          (n : ℝ) ^ wr) := fun v1 =>
    sum_polySphere_le_sum_iidShifts hwr _ (fun _ => unifPolyExp_nonneg fun _ => hf _)
  have hsum2 : (∑ v1 : Fin wr → ZMod n,
      unifPolyExp n wr (fun r2 =>
        unifPolyExp n we (fun e => f (hqcRingError x y (iidShiftPoly v1) r2 e)))) ≤
      ((n : ℝ) ^ wr / (Nat.descFactorial n wr : ℝ)) *
        ((∑ v1 : Fin wr → ZMod n, ∑ v2 : Fin wr → ZMod n,
          unifPolyExp n we (fun e => f (hqcRingError x y (iidShiftPoly v1) (iidShiftPoly v2) e))) /
          (n : ℝ) ^ wr) := by
    calc
      ∑ v1 : Fin wr → ZMod n,
          unifPolyExp n wr (fun r2 =>
            unifPolyExp n we (fun e => f (hqcRingError x y (iidShiftPoly v1) r2 e)))
          ≤ ∑ v1 : Fin wr → ZMod n,
              ((n : ℝ) ^ wr / (Nat.descFactorial n wr : ℝ)) *
                ((∑ v2 : Fin wr → ZMod n,
                  unifPolyExp n we (fun e => f (hqcRingError x y (iidShiftPoly v1) (iidShiftPoly v2) e))) /
                  (n : ℝ) ^ wr) := Finset.sum_le_sum fun v1 _ => hstep2 v1
      _ = ((n : ℝ) ^ wr / (Nat.descFactorial n wr : ℝ)) *
            ((∑ v1 : Fin wr → ZMod n, ∑ v2 : Fin wr → ZMod n,
              unifPolyExp n we (fun e => f (hqcRingError x y (iidShiftPoly v1) (iidShiftPoly v2) e))) /
              (n : ℝ) ^ wr) := by rw [← Finset.mul_sum, ← Finset.sum_div]
  have hcomb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum2 hn_pos.le) hrat_nn
  refine hcomb.trans (le_of_eq ?_)
  field_simp [hn_pos.ne', hdesc_pos.ne']

/-- **Theorem 3.4 (Part B: Exact I.I.D.-Shift Marginal `p_wr`):**
Matches the exact marginal of the `S_n`-symmetric model `Z_{S_n} = U_1 + ... + U_{2*wr} + E`! -/
theorem exact_marginal_iid_shifts {n w wr we : ℕ} [NeZero n]
    (hw : w ≤ n) (hwe : we ≤ n) (i : ZMod n) :
    hqcIidShiftExp n w wr we (fun e' => if e' i = 1 then 1 else 0) =
      (1 - (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) ^ (2 * wr) *
        (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ))) / 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hshift_single : ∀ x ∈ polySphere n w,
      (∑ v : Fin wr → ZMod n, signBit ((cyclicMul x (iidShiftPoly v)) i)) =
      ((n : ℝ) - 2 * (w : ℝ)) ^ wr := by
    intro x hx
    have hwx : (polySupp x).card = w := (Finset.mem_filter.mp hx).2
    have hval : ∀ v : Fin wr → ZMod n,
        (cyclicMul x (iidShiftPoly v)) i = ∑ a : Fin wr, x (i - v a) := by
      intro v; unfold cyclicMul iidShiftPoly
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    simp_rw [hval, signBit_sum]
    rw [(Fintype.prod_sum (fun (_ : Fin wr) (u : ZMod n) => signBit (x (i - u)))).symm,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hrew : ∀ u : ZMod n, signBit (x (i - u)) = 1 - 2 * (if x (i - u) ≠ 0 then (1 : ℝ) else 0) := by
      intro u; rcases zmod2_cases (x (i - u)) with h | h <;> simp [h, signBit]; norm_num
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
    have hcnt : (Finset.univ.filter (fun u : ZMod n => x (i - u) ≠ 0)).card = w := by
      rw [← hwx]; exact polyWeight_shift_rev x i
    rw [hcnt]
  have hsign_exp : hqcIidShiftExp n w wr we (fun e' => signBit (e' i)) =
      (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) ^ (2 * wr) * (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ)) := by
    unfold hqcIidShiftExp hqcRingError
    have he_eval : ∀ x y r1 r2 : PolyRing n,
        unifPolyExp n we (fun e => signBit ((cyclicMul x r2 + cyclicMul y r1 + e) i)) =
        signBit ((cyclicMul x r2) i) * signBit ((cyclicMul y r1) i) *
          (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ)) := by
      intro x y r1 r2
      have hrew : ∀ e : PolyRing n,
          signBit ((cyclicMul x r2 + cyclicMul y r1 + e) i) =
          (signBit ((cyclicMul x r2) i) * signBit ((cyclicMul y r1) i)) * signBit (e i) := by
        intro e
        change signBit ((cyclicMul x r2) i + (cyclicMul y r1) i + e i) = _
        rw [signBit_add, signBit_add]
      simp_rw [hrew, unifPolyExp_const_mul]
      congr 1
      let ei : PolyRing n := fun j => if j = i then 1 else 0
      have hei_wt : polyWeight ei = 1 := by
        unfold polyWeight polySupp ei
        have : Finset.univ.filter (fun j : ZMod n => (if j = i then (1 : ZMod 2) else 0) ≠ 0) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hji : j = i <;> simp [hji]
        rw [this, Finset.card_singleton]
      have hei_ip : ∀ e : PolyRing n, e i = ∑ j : ZMod n, ei j * e j := by intro e; simp [ei]
      simp_rw [hei_ip, unifPolyExp_innerProd_signBit, hei_wt, krawtchoukNorm_one hn hwe]
    simp_rw [he_eval]
    have hxy : ∀ x ∈ polySphere n w, ∀ y ∈ polySphere n w,
        (∑ v1 : Fin wr → ZMod n, ∑ v2 : Fin wr → ZMod n,
          signBit ((cyclicMul x (iidShiftPoly v2)) i) *
          signBit ((cyclicMul y (iidShiftPoly v1)) i) *
          (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ))) / ((n : ℝ) ^ wr * (n : ℝ) ^ wr) =
        (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) ^ (2 * wr) *
          (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ)) := by
      intro x hx y hy
      have hsum : (∑ v1 : Fin wr → ZMod n, ∑ v2 : Fin wr → ZMod n,
          signBit ((cyclicMul x (iidShiftPoly v2)) i) *
          signBit ((cyclicMul y (iidShiftPoly v1)) i) *
          (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ))) =
          ((∑ v2 : Fin wr → ZMod n, signBit ((cyclicMul x (iidShiftPoly v2)) i)) *
           (∑ v1 : Fin wr → ZMod n, signBit ((cyclicMul y (iidShiftPoly v1)) i))) *
            (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ)) := by
        have h1 : ∀ v1 : Fin wr → ZMod n,
            (∑ v2 : Fin wr → ZMod n,
              signBit ((cyclicMul x (iidShiftPoly v2)) i) *
              signBit ((cyclicMul y (iidShiftPoly v1)) i) *
              (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ))) =
            (∑ v2 : Fin wr → ZMod n, signBit ((cyclicMul x (iidShiftPoly v2)) i)) *
              (signBit ((cyclicMul y (iidShiftPoly v1)) i) *
              (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ))) := fun v1 => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [hsum, hshift_single x hx, hshift_single y hy, div_pow, show 2 * wr = wr + wr by omega,
        pow_add, pow_add]
      field_simp [hnR.ne']
    have hx_eq : ∀ x ∈ polySphere n w,
        unifPolyExp n w (fun y =>
          (∑ v1 : Fin wr → ZMod n, ∑ v2 : Fin wr → ZMod n,
            signBit ((cyclicMul x (iidShiftPoly v2)) i) *
            signBit ((cyclicMul y (iidShiftPoly v1)) i) *
            (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ))) / ((n : ℝ) ^ wr * (n : ℝ) ^ wr)) =
        (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) ^ (2 * wr) * (((n : ℝ) - 2 * (we : ℝ)) / (n : ℝ)) := by
      intro x hx
      rw [unifPolyExp, Finset.sum_congr rfl (fun y hy => hxy x hx y hy), Finset.sum_const,
        polySphere_card, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hw).ne')]
    rw [unifPolyExp, Finset.sum_congr rfl hx_eq, Finset.sum_const, polySphere_card, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hw).ne')]
  have h1 : hqcIidShiftExp n w wr we (fun e' => if e' i = 1 then 1 else 0) =
      (1 - hqcIidShiftExp n w wr we (fun e' => signBit (e' i))) / 2 := by
    have hn_pow : ((n : ℝ) ^ wr * (n : ℝ) ^ wr) ≠ 0 := by positivity
    have hcard_fn : (∑ _v1 : Fin wr → ZMod n, ∑ _v2 : Fin wr → ZMod n, (1 : ℝ)) =
        (n : ℝ) ^ wr * (n : ℝ) ^ wr := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul, mul_one]
      norm_cast
    have hinner : ∀ x y : PolyRing n,
        (∑ v1 : Fin wr → ZMod n, ∑ v2 : Fin wr → ZMod n,
          unifPolyExp n we fun e =>
            if (hqcRingError x y (iidShiftPoly v1) (iidShiftPoly v2) e) i = 1 then (1 : ℝ) else 0) /
          ((n : ℝ) ^ wr * (n : ℝ) ^ wr) =
        (1 - (∑ v1 : Fin wr → ZMod n, ∑ v2 : Fin wr → ZMod n,
          unifPolyExp n we fun e =>
            signBit ((hqcRingError x y (iidShiftPoly v1) (iidShiftPoly v2) e) i)) /
          ((n : ℝ) ^ wr * (n : ℝ) ^ wr)) / 2 := by
      intro x y
      simp_rw [indicator_eq_one_sub_signBit, unifPolyExp_div_const, unifPolyExp_sub,
        unifPolyExp_const hwe 1, ← Finset.sum_div, Finset.sum_sub_distrib, hcard_fn]
      field_simp [hn_pow]
    unfold hqcIidShiftExp
    simp_rw [hinner, unifPolyExp_div_const, unifPolyExp_sub, unifPolyExp_const hw 1,
      unifPolyExp_div_const]
  rw [h1, hsign_exp]

/-- Exact rational upper bound helper for `rnFactor n wr < num / den`. -/
lemma rnFactor_lt_rat {n wr num den : ℕ} (hwr : wr ≤ n) (hden : 0 < den)
    (hchk : (n ^ wr) ^ 2 * den < (Nat.descFactorial n wr) ^ 2 * num) :
    rnFactor n wr < (num : ℝ) / (den : ℝ) := by
  unfold rnFactor
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial n wr : ℝ) := by
    rw [show (Nat.descFactorial n wr : ℝ) = (Nat.factorial wr : ℝ) * (Nat.choose n wr : ℝ) by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n wr]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.choose_pos hwr))
  rw [div_pow, div_lt_div_iff₀ (pow_pos hdesc_pos 2) (Nat.cast_pos.mpr hden)]
  have hchk' : (n ^ wr) ^ 2 * den < num * (Nat.descFactorial n wr) ^ 2 := by
    rw [Nat.mul_comm num]; exact hchk
  exact_mod_cast hchk'

set_option maxRecDepth 2048 in
/-- Certified exact Radon-Nikodym bound for HQC-128 (`RN = 1.3696... < 137 / 100`, `+0.454` bits). -/
theorem rn_hqc128_lt : rnFactor 17669 75 < (137 : ℝ) / 100 :=
  rnFactor_lt_rat (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
/-- Certified exact Radon-Nikodym bound for HQC-192 (`RN = 1.4329... < 144 / 100`, `+0.519` bits). -/
theorem rn_hqc192_lt : rnFactor 35851 114 < (144 : ℝ) / 100 :=
  rnFactor_lt_rat (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
/-- Certified exact Radon-Nikodym bound for HQC-256 (`RN = 1.4666... < 147 / 100`, `+0.552` bits). -/
theorem rn_hqc256_lt : rnFactor 57637 149 < (147 : ℝ) / 100 :=
  rnFactor_lt_rat (by decide) (by decide) (by decide)

end HqcDfr
