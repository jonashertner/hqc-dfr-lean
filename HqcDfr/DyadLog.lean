module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import HqcDfr.Interval
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HqcDfr.DyadLog: Pure-Kernel Verified Exponential & Natural Logarithm (`dExpPt`, `dLogPt`, `dLn2`)

Provides unconditional arbitrary-precision dyadic enclosures for `Real.exp` (adapted from
`DyadCert.Transcendental`) and `Real.log` via the odd atanh Taylor series on `[2/3, 4/3]`
(`|t| <= 1/5`), plus binary-shift reduction via `Nat.log2` and certified `ln(2) = 3 ln(5/4) + ln(128/125)`.
Also provides `dExpUpperDyad` for converting large negative log upper bounds into exact dyadic
rational bounds `num / 2^shift` without underflow.
-/

@[expose] public section

namespace HqcDfr

open scoped BigOperators

/-! ### Part 1: Verified Arbitrary-Precision Exponential (`dExpPt`, `DInt.exp`) -/

/-- Recursive Taylor term and partial sum evaluator for `exp(r)` up to degree `N`. -/
def dExpPolyAux (r : DInt) : ℕ → DInt × DInt
  | 0 => (DInt.one r.prec, DInt.one r.prec)
  | m + 1 =>
    let (term, acc) := dExpPolyAux r m
    let nextTerm := (DInt.mul term r).divNat (m + 1)
    (nextTerm, DInt.add acc nextTerm)

lemma dExpPolyAux_prec (r : DInt) : ∀ m : ℕ,
    (dExpPolyAux r m).1.prec = r.prec ∧ (dExpPolyAux r m).2.prec = r.prec
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := dExpPolyAux_prec r m
    simp [dExpPolyAux, h1, h2]

lemma dExpPolyAux_mem {r : DInt} {t : ℝ} (hr : r.mem t) : ∀ m : ℕ,
    (dExpPolyAux r m).1.mem (t ^ m / (Nat.factorial m : ℝ)) ∧
    (dExpPolyAux r m).2.mem (∑ j ∈ Finset.range (m + 1), t ^ j / (Nat.factorial j : ℝ))
  | 0 => by
    have hsum : (∑ j ∈ Finset.range 1, t ^ j / (Nat.factorial j : ℝ)) = 1 := by simp
    rw [hsum]
    simpa [dExpPolyAux] using And.intro (DInt.one_mem r.prec) (DInt.one_mem r.prec)
  | m + 1 => by
    obtain ⟨hterm, hacc⟩ := dExpPolyAux_mem hr m
    have hnext_eq : (t ^ m / (Nat.factorial m : ℝ)) * t / ((m + 1 : ℕ) : ℝ) =
        t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]
      have h1 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [h1]
    have hnext : ((DInt.mul (dExpPolyAux r m).1 r).divNat (m + 1)).mem
        (t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
      rw [← hnext_eq]
      exact DInt.divNat_mem (DInt.mul_mem hterm hr) (Nat.succ_pos m)
    have hsum : (DInt.add (dExpPolyAux r m).2
        ((DInt.mul (dExpPolyAux r m).1 r).divNat (m + 1))).mem
        (∑ j ∈ Finset.range (m + 2), t ^ j / (Nat.factorial j : ℝ)) := by
      rw [Finset.sum_range_succ]
      exact DInt.add_mem hacc hnext
    exact ⟨hnext, hsum⟩

/-- Certified `exp(t)` for `|t| <= 1/4` at degree `N` and precision `r.prec`. -/
def dExpSmall (N : ℕ) (r : DInt) : DInt :=
  let poly := (dExpPolyAux r N).2
  let denom : ℤ := Int.ofNat (4 ^ (N + 1) * Nat.factorial (N + 1))
  let u : ℤ := cdiv (2 * pow2Z r.prec) denom
  poly.widen u

@[simp] lemma dExpSmall_prec (N : ℕ) (r : DInt) : (dExpSmall N r).prec = r.prec := by
  unfold dExpSmall
  simp [(dExpPolyAux_prec r N).2]

lemma dExpSmall_mem (N : ℕ) {r : DInt} {t : ℝ} (hr : r.mem t) (ht : |t| ≤ 1 / 4) :
    (dExpSmall N r).mem (Real.exp t) := by
  have hpoly := (dExpPolyAux_mem hr N).2
  have hpoly_prec : (dExpPolyAux r N).2.prec = r.prec := (dExpPolyAux_prec r N).2
  have h1 : |t| ≤ 1 := by linarith
  have hbd := Real.exp_bound h1 (n := N + 1) (Nat.succ_pos N)
  have hpow : |t| ^ (N + 1) ≤ (1 / 4 : ℝ) ^ (N + 1) := pow_le_pow_left₀ (abs_nonneg t) ht (N + 1)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (N + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hcoeff_le : (((N + 1 : ℕ).succ : ℝ) / ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ))) ≤
      2 / (Nat.factorial (N + 1) : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hfac_pos hN1_pos) hfac_pos]
    have h2 : (((N + 1 : ℕ).succ : ℝ)) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    nlinarith [hfac_pos]
  have hdenZ_pos : (0 : ℤ) < Int.ofNat (4 ^ (N + 1) * Nat.factorial (N + 1)) :=
    Int.natCast_pos.mpr (Nat.mul_pos (by positivity) (Nat.factorial_pos _))
  have hcd := real_le_cdiv (a := 2 * pow2Z r.prec) hdenZ_pos
  have hrem : |Real.exp t - ∑ j ∈ Finset.range (N + 1), t ^ j / (Nat.factorial j : ℝ)| ≤
      ((cdiv (2 * pow2Z r.prec) (Int.ofNat (4 ^ (N + 1) * Nat.factorial (N + 1))) : ℤ) : ℝ) /
        (2 : ℝ) ^ (dExpPolyAux r N).2.prec := by
    rw [hpoly_prec]
    refine hbd.trans ?_
    have hcoeff_nn : (0 : ℝ) ≤ ((N + 1 : ℕ).succ : ℝ) /
        ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ)) := by positivity
    calc
      |t| ^ (N + 1) * (((N + 1 : ℕ).succ : ℝ) /
          ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ)))
          ≤ (1 / 4 : ℝ) ^ (N + 1) * (((N + 1 : ℕ).succ : ℝ) /
              ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow hcoeff_nn
      _ ≤ (1 / 4 : ℝ) ^ (N + 1) * (2 / (Nat.factorial (N + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoeff_le (by positivity)
      _ = (2 * (2 : ℝ) ^ r.prec / ((4 : ℝ) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ))) /
            (2 : ℝ) ^ r.prec := by
            rw [one_div_pow]
            field_simp [(pow2R_pos r.prec).ne', hfac_pos.ne']
      _ ≤ ((cdiv (2 * pow2Z r.prec) (Int.ofNat (4 ^ (N + 1) * Nat.factorial (N + 1))) : ℤ) : ℝ) /
            (2 : ℝ) ^ r.prec := by
            refine div_le_div_of_nonneg_right ?_ (pow2R_pos r.prec).le
            simpa [pow2Z_eq_pow] using hcd
  exact DInt.widen_mem hpoly hrem

/-- Repeated squaring `I -> I^(2^k)` via tight `DInt.sq`. -/
def dSquarePow : ℕ → DInt → DInt
  | 0, I => I
  | k + 1, I => dSquarePow k I.sq

@[simp] lemma dSquarePow_prec (k : ℕ) : ∀ I : DInt, (dSquarePow k I).prec = I.prec := by
  induction k with
  | zero => intro I; rfl
  | succ k ih => intro I; unfold dSquarePow; rw [ih, DInt.sq_prec]

lemma dSquarePow_mem (k : ℕ) : ∀ {I : DInt} {x : ℝ}, I.mem x →
    (dSquarePow k I).mem (x ^ (2 ^ k)) := by
  induction k with
  | zero => intro I x hI; simpa [dSquarePow] using hI
  | succ k ih =>
    intro I x hI
    have hsq : I.sq.mem (x ^ 2) := DInt.sq_mem hI
    have hpow : (x ^ 2) ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ']
    simpa [dSquarePow, hpow] using ih hsq

/-- Heuristic Taylor order for `exp` at precision `p` (sound for any order). -/
def expOrder (p : ℕ) : ℕ :=
  if p ≤ 24 then 9 else if p ≤ 40 then 10 else if p ≤ 48 then 12 else if p ≤ 64 then 14 else p / 4 + 6

/-- Automatic range-reduction halvings ensuring `|m / 2^p| / 2^halves <= 1/4`. -/
def expHalves (p : ℕ) (m : ℤ) : ℕ :=
  let a := 4 * m.natAbs
  if a ≤ 2 ^ p then 0 else Nat.log2 a + 1 - p

/-- Unconditional certified point evaluation of `exp(m / 2^p)` at precision `p`. -/
def dExpPt (p : ℕ) (m : ℤ) : DInt :=
  let h := expHalves p m
  let r := (DInt.ofDyad m p).divNat (2 ^ h)
  let e := dSquarePow h (dExpSmall (expOrder p) r)
  ⟨Max.max 0 e.lo, e.hi, e.prec⟩

@[simp] lemma dExpPt_prec (p : ℕ) (m : ℤ) : (dExpPt p m).prec = p := by
  unfold dExpPt; simp

lemma dExpPt_lo_nonneg (p : ℕ) (m : ℤ) : 0 ≤ (dExpPt p m).lo := by
  unfold dExpPt; exact le_max_left 0 _

lemma dExpPt_mem (p : ℕ) (m : ℤ) :
    (dExpPt p m).mem (Real.exp ((m : ℝ) / (2 : ℝ) ^ p)) := by
  set h := expHalves p m
  have hp2_pos : 0 < 2 ^ h := by positivity
  have hr : ((DInt.ofDyad m p).divNat (2 ^ h)).mem
      (((m : ℝ) / (2 : ℝ) ^ p) / ((2 ^ h : ℕ) : ℝ)) :=
    DInt.divNat_mem (DInt.ofDyad_mem m p) hp2_pos
  have h4_le : 4 * m.natAbs ≤ 2 ^ (h + p) := by
    dsimp only [h, expHalves]
    split_ifs with hle
    · simpa using hle
    · have hne : 4 * m.natAbs ≠ 0 := by intro hz; have : 0 ≤ 2 ^ p := Nat.zero_le _; omega
      have hlt : 4 * m.natAbs < 2 ^ (Nat.log2 (4 * m.natAbs) + 1) :=
        (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
      have hp_le : p ≤ Nat.log2 (4 * m.natAbs) + 1 := by
        by_contra hgt
        push Not at hgt
        have h1 : 2 ^ (Nat.log2 (4 * m.natAbs) + 1) ≤ 2 ^ p :=
          Nat.pow_le_pow_right (by norm_num) hgt.le
        omega
      rw [Nat.sub_add_cancel hp_le]
      exact hlt.le
  have hsmall : |((m : ℝ) / (2 : ℝ) ^ p) / ((2 ^ h : ℕ) : ℝ)| ≤ 1 / 4 := by
    have hp2R : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) := Nat.cast_pos.mpr hp2_pos
    rw [abs_div, abs_div, abs_of_pos (pow2R_pos p), abs_of_pos hp2R, div_div,
      div_le_div_iff₀ (mul_pos (pow2R_pos p) hp2R) (by norm_num)]
    have h4R : (4 : ℝ) * (m.natAbs : ℝ) ≤ (2 : ℝ) ^ (h + p) := by exact_mod_cast h4_le
    have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← habs, pow_add] at h4R
    push_cast; linarith
  have hstep := dSquarePow_mem h (dExpSmall_mem (expOrder p) hr hsmall)
  have hexp_eq : (Real.exp (((m : ℝ) / (2 : ℝ) ^ p) / ((2 ^ h : ℕ) : ℝ))) ^ (2 ^ h) =
      Real.exp ((m : ℝ) / (2 : ℝ) ^ p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hp2R : ((2 ^ h : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp2_pos.ne'
    field_simp [hp2R]
  rw [hexp_eq] at hstep
  unfold DInt.mem dExpPt at *
  constructor
  · rw [Int.cast_max, Int.cast_zero, max_div_of_pos (pow2R_pos _), zero_div]
    exact max_le (Real.exp_pos _).le hstep.1
  · exact hstep.2

/-- Unconditional certified `Real.exp` on any dyadic interval `I`. -/
def DInt.exp (I : DInt) : DInt :=
  ⟨(dExpPt I.prec I.lo).lo, (dExpPt I.prec I.hi).hi, I.prec⟩

@[simp] lemma DInt.exp_prec (I : DInt) : I.exp.prec = I.prec := rfl

theorem DInt.exp_mem {x : ℝ} {I : DInt} (hI : I.mem x) :
    I.exp.mem (Real.exp x) := by
  have h1 := dExpPt_mem I.prec I.lo
  have h2 := dExpPt_mem I.prec I.hi
  unfold DInt.mem at h1 h2 ⊢
  rw [dExpPt_prec] at h1 h2
  exact ⟨h1.1.trans (Real.exp_le_exp.mpr hI.1), (Real.exp_le_exp.mpr hI.2).trans h2.2⟩

/-! ### Part 2: Analytic Atanh Remainder Bound for `Real.log` on `[2/3, 4/3]` -/

/-- Odd atanh polynomial `2 * sum_{j=0}^{N-1} t^(2j+1) / (2j+1)`. -/
noncomputable def atanhPoly (N : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range N, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

lemma atanhPoly_zero (N : ℕ) : atanhPoly N 0 = 0 := by
  unfold atanhPoly
  have h0 : ∑ j ∈ Finset.range N, (0 : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  rw [h0, mul_zero]

lemma atanhPoly_neg (N : ℕ) (t : ℝ) : atanhPoly N (-t) = -atanhPoly N t := by
  unfold atanhPoly
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow, show (-1 : ℝ) ^ (2 * j + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
  ring

lemma hasDerivAt_atanhPoly (N : ℕ) (t : ℝ) :
    HasDerivAt (atanhPoly N) (2 * ∑ j ∈ Finset.range N, (t ^ 2) ^ j) t := by
  unfold atanhPoly
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (∑ j ∈ Finset.range N, (t ^ 2) ^ j) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hd := (hasDerivAt_pow (2 * j + 1) t).div_const ((2 * j + 1 : ℕ) : ℝ)
    convert hd using 1
    have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, pow_mul]
    field_simp [hne]
  exact hsum.const_mul 2

lemma geom_sum_sq_eq (N : ℕ) {t : ℝ} (ht : t ^ 2 ≠ 1) :
    (∑ j ∈ Finset.range N, (t ^ 2) ^ j) = (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
  have h := geom_sum_mul (t ^ 2) N
  have hne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [pow_mul]
  field_simp [hne]
  linarith

lemma hasDerivAt_log_atanh {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
  have habs := abs_lt.mp ht
  have h1 : 1 + t ≠ 0 := by linarith
  have h2 : 1 - t ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h2
  have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith
  convert hd1.sub hd2 using 1
  field_simp [h1, h2, h12]
  ring

lemma log_atanh_remainder_nonneg (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 5) :
    0 ≤ Real.log (1 + t) - Real.log (1 - t) - atanhPoly N t ∧
    Real.log (1 + t) - Real.log (1 - t) - atanhPoly N t ≤
      (25 / 12 : ℝ) * t ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) := by
  set g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - atanhPoly N x
  set h : ℝ → ℝ := fun x => (25 / 12 : ℝ) * x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) - g x
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt g (2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
    intro x hx
    have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx2 : x ^ 2 ≠ 1 := by nlinarith [hx.1, hx.2]
    have hd := (hasDerivAt_log_atanh habs).sub (hasDerivAt_atanhPoly N x)
    convert hd using 1
    rw [geom_sum_sq_eq N hx2]
    have hne : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hx2.symm
    field_simp [hne]
    ring
  have hg0 : g 0 = 0 := by simp [g, atanhPoly_zero]
  have hmono_g : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 5)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5))
      (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hg_deriv x hx').deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        have hx0 : 0 ≤ x := hx'.1
        positivity)
  have hlo : 0 ≤ g t := by
    have := hmono_g ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    rwa [hg0] at this
  have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt h ((25 / 12 : ℝ) * x ^ (2 * N) - 2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y : ℝ => (25 / 12 : ℝ) * y ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ))
        ((25 / 12 : ℝ) * x ^ (2 * N)) x := by
      have hp := (hasDerivAt_pow (2 * N + 1) x).const_mul (25 / 12 : ℝ) |>.div_const
        ((2 * N + 1 : ℕ) : ℝ)
      convert hp using 1
      have hne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel]
      field_simp [hne]
    exact hd1.sub (hg_deriv x hx)
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hmono_h : MonotoneOn h (Set.Icc (0 : ℝ) (1 / 5)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5))
      (fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hh_deriv x hx').deriv]
        have hden : (24 / 25 : ℝ) ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        have hden_pos : 0 < 1 - x ^ 2 := by linarith
        have hfrac : 2 / (1 - x ^ 2) ≤ 25 / 12 := by
          rw [div_le_iff₀ hden_pos]; linarith
        have hx0 : 0 ≤ x := hx'.1
        have hxpow : 0 ≤ x ^ (2 * N) := pow_nonneg hx0 (2 * N)
        have hmul : 2 * x ^ (2 * N) / (1 - x ^ 2) ≤ (25 / 12 : ℝ) * x ^ (2 * N) := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right hfrac hxpow
        linarith)
  have hhi : 0 ≤ h t := by
    have := hmono_h ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    rwa [hh0] at this
  exact ⟨hlo, by dsimp only [h] at hhi; linarith⟩

theorem log_atanh_bound (N : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 5) :
    |Real.log (1 + t) - Real.log (1 - t) - atanhPoly N t| ≤
      25 / (12 * ((2 * N + 1 : ℕ) : ℝ) * (5 : ℝ) ^ (2 * N + 1)) := by
  have hpow_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 / 5 →
      (25 / 12 : ℝ) * s ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) ≤
        25 / (12 * ((2 * N + 1 : ℕ) : ℝ) * (5 : ℝ) ^ (2 * N + 1)) := by
    intro s hs0 hs1
    have hp : s ^ (2 * N + 1) ≤ (1 / 5 : ℝ) ^ (2 * N + 1) :=
      pow_le_pow_left₀ hs0 hs1 (2 * N + 1)
    have h1 : (25 / 12 : ℝ) * s ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) ≤
        (25 / 12 : ℝ) * (1 / 5 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) := by
      gcongr
    refine h1.trans (le_of_eq ?_)
    rw [one_div_pow]
    have hne1 : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (5 : ℝ) ^ (2 * N + 1) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  rcases le_total 0 t with ht0 | ht0
  · have ht1 : t ≤ 1 / 5 := (abs_le.mp ht).2
    obtain ⟨hlo, hhi⟩ := log_atanh_remainder_nonneg N ht0 ht1
    rw [abs_of_nonneg hlo]
    exact hhi.trans (hpow_le ht0 ht1)
  · set s := -t
    have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 / 5 := by linarith [(abs_le.mp ht).1]
    obtain ⟨hlo, hhi⟩ := log_atanh_remainder_nonneg N hs0 hs1
    have hodd : Real.log (1 + t) - Real.log (1 - t) - atanhPoly N t =
        -(Real.log (1 + s) - Real.log (1 - s) - atanhPoly N s) := by
      have h1 : 1 + s = 1 - t := by dsimp only [s]; ring
      have h2 : 1 - s = 1 + t := by dsimp only [s]; ring
      have h3 : atanhPoly N s = -atanhPoly N t := atanhPoly_neg N t
      rw [h1, h2, h3]; ring
    rw [hodd, abs_neg, abs_of_nonneg hlo]
    exact hhi.trans (hpow_le hs0 hs1)

/-! ### Part 3: Pure-Kernel Verified `Real.log` (`dLogNearOne`, `dLn2`, `dLogPt`, `DInt.log`) -/

/-- Recursive odd-power evaluator for `sum_{j=0}^{N-1} t^(2j+1) / (2j+1)` from `(t, t^2)`. -/
def dAtanhAux (t t2 : DInt) : ℕ → DInt × DInt
  | 0 => (t, DInt.zero t.prec)
  | j + 1 =>
    let (tp, acc) := dAtanhAux t t2 j
    let nextAcc := DInt.add acc (tp.divNat (2 * j + 1))
    let nextTp := DInt.mul tp t2
    (nextTp, nextAcc)

lemma dAtanhAux_prec {t t2 : DInt} (hp : t2.prec = t.prec) : ∀ n : ℕ,
    (dAtanhAux t t2 n).1.prec = t.prec ∧ (dAtanhAux t t2 n).2.prec = t.prec
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := dAtanhAux_prec hp n
    simp [dAtanhAux, h1, h2, hp]

lemma dAtanhAux_mem {t t2 : DInt} {x : ℝ} (ht : t.mem x) (ht2 : t2.mem (x ^ 2)) : ∀ n : ℕ,
    (dAtanhAux t t2 n).1.mem (x ^ (2 * n + 1)) ∧
    (dAtanhAux t t2 n).2.mem (∑ j ∈ Finset.range n, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
  | 0 => ⟨by simpa [dAtanhAux] using ht, by simpa [dAtanhAux] using DInt.zero_mem t.prec⟩
  | n + 1 => by
    obtain ⟨htp, hacc⟩ := dAtanhAux_mem ht ht2 n
    have hdiv : (dAtanhAux t t2 n).1.divNat (2 * n + 1) |>.mem
        (x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)) :=
      DInt.divNat_mem htp (Nat.succ_pos _)
    have hnextAcc : (DInt.add (dAtanhAux t t2 n).2
        ((dAtanhAux t t2 n).1.divNat (2 * n + 1))).mem
        (∑ j ∈ Finset.range (n + 1), x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      exact DInt.add_mem hacc hdiv
    have hnextTp : (DInt.mul (dAtanhAux t t2 n).1 t2).mem (x ^ (2 * (n + 1) + 1)) := by
      have hpow : x ^ (2 * n + 1) * x ^ 2 = x ^ (2 * (n + 1) + 1) := by
        rw [← pow_add, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega]
      rw [← hpow]
      exact DInt.mul_mem htp ht2
    exact ⟨hnextTp, hnextAcc⟩

/-- Heuristic atanh Taylor order for `log` at precision `p` (sound for any order). -/
def logOrder (p : ℕ) : ℕ :=
  if p ≤ 32 then 9 else if p ≤ 40 then 10 else if p ≤ 48 then 12 else if p ≤ 56 then 14 else if p ≤ 64 then 16 else p / 4 + 6

/-- Certified `Real.log v` for `v ∈ [2/3, 4/3]` (`|t| <= 1/5`, `0 < v.lo + 2^p`). -/
def dLogNearOne (N : ℕ) (v : DInt) : DInt :=
  let S := pow2Z v.prec
  let t : DInt := ⟨fdiv ((v.lo - S) * S) (v.lo + S), cdiv ((v.hi - S) * S) (v.hi + S), v.prec⟩
  let t2 := t.sq
  let poly := ((dAtanhAux t t2 N).2).scaleInt 2
  let denom : ℤ := Int.ofNat (12 * (2 * N + 1) * 5 ^ (2 * N + 1))
  let u : ℤ := cdiv (25 * S) denom
  poly.widen u

@[simp] lemma dLogNearOne_prec (N : ℕ) (v : DInt) : (dLogNearOne N v).prec = v.prec := by
  unfold dLogNearOne
  simp [(dAtanhAux_prec (DInt.sq_prec _) N).2]

lemma atanh_param_mem {v : DInt} {x : ℝ} (hv : v.mem x) (hlo : 0 < v.lo + pow2Z v.prec) :
    (DInt.mk (fdiv ((v.lo - pow2Z v.prec) * pow2Z v.prec) (v.lo + pow2Z v.prec))
      (cdiv ((v.hi - pow2Z v.prec) * pow2Z v.prec) (v.hi + pow2Z v.prec)) v.prec).mem
      ((x - 1) / (x + 1)) := by
  set S : ℝ := (2 : ℝ) ^ v.prec
  have hS : 0 < S := pow2R_pos v.prec
  have hvalid : v.lo ≤ v.hi := DInt.valid_of_mem hv
  have hhi : 0 < v.hi + pow2Z v.prec := by omega
  have hloR : (0 : ℝ) < (v.lo : ℝ) + S := by
    have : (0 : ℝ) < ((v.lo + pow2Z v.prec : ℤ) : ℝ) := Int.cast_pos.mpr hlo
    push_cast at this; rwa [pow2Z_eq_pow] at this
  have hhiR : (0 : ℝ) < (v.hi : ℝ) + S := by
    have : (0 : ℝ) < ((v.hi + pow2Z v.prec : ℤ) : ℝ) := Int.cast_pos.mpr hhi
    push_cast at this; rwa [pow2Z_eq_pow] at this
  have hx1 : (v.lo : ℝ) / S ≤ x := hv.1
  have hx2 : x ≤ (v.hi : ℝ) / S := hv.2
  have hxp : 0 < x + 1 := by
    have h1 : (v.lo : ℝ) / S + 1 = ((v.lo : ℝ) + S) / S := by field_simp [hS.ne']
    have : 0 < (v.lo : ℝ) / S + 1 := by rw [h1]; exact div_pos hloR hS
    linarith
  have hmono : ∀ {a b : ℝ}, -1 < a → a ≤ b → (a - 1) / (a + 1) ≤ (b - 1) / (b + 1) := by
    intro a b ha hab
    have ha1 : 0 < a + 1 := by linarith
    have hb1 : 0 < b + 1 := by linarith
    rw [div_le_div_iff₀ ha1 hb1]
    nlinarith
  have hfd := fdiv_le_real (a := (v.lo - pow2Z v.prec) * pow2Z v.prec) hlo
  have hcd := real_le_cdiv (a := (v.hi - pow2Z v.prec) * pow2Z v.prec) hhi
  unfold DInt.mem
  constructor
  · have hstep1 : ((fdiv ((v.lo - pow2Z v.prec) * pow2Z v.prec) (v.lo + pow2Z v.prec) : ℤ) : ℝ) / S
        ≤ ((v.lo : ℝ) / S - 1) / ((v.lo : ℝ) / S + 1) := by
      have heq : (((v.lo - pow2Z v.prec) * pow2Z v.prec : ℤ) : ℝ) /
          ((v.lo + pow2Z v.prec : ℤ) : ℝ) / S =
          ((v.lo : ℝ) / S - 1) / ((v.lo : ℝ) / S + 1) := by
        push_cast; rw [pow2Z_eq_pow]; dsimp only [S] at hS hloR ⊢; field_simp [hS.ne', hloR.ne']
      rw [← heq]
      exact div_le_div_of_nonneg_right hfd hS.le
    refine hstep1.trans (hmono ?_ hx1)
    have : 0 < ((v.lo : ℝ) + S) / S := div_pos hloR hS
    have h2 : ((v.lo : ℝ) + S) / S = (v.lo : ℝ) / S + 1 := by field_simp [hS.ne']
    linarith
  · have hstep2 : ((v.hi : ℝ) / S - 1) / ((v.hi : ℝ) / S + 1) ≤
        ((cdiv ((v.hi - pow2Z v.prec) * pow2Z v.prec) (v.hi + pow2Z v.prec) : ℤ) : ℝ) / S := by
      have heq : (((v.hi - pow2Z v.prec) * pow2Z v.prec : ℤ) : ℝ) /
          ((v.hi + pow2Z v.prec : ℤ) : ℝ) / S =
          ((v.hi : ℝ) / S - 1) / ((v.hi : ℝ) / S + 1) := by
        push_cast; rw [pow2Z_eq_pow]; dsimp only [S] at hS hhiR ⊢; field_simp [hS.ne', hhiR.ne']
      rw [← heq]
      exact div_le_div_of_nonneg_right hcd hS.le
    exact (hmono (by linarith) hx2).trans hstep2

lemma dLogNearOne_mem (N : ℕ) {v : DInt} {x : ℝ} (hv : v.mem x)
    (hx_lo : (2 / 3 : ℝ) ≤ x) (hx_hi : x ≤ (4 / 3 : ℝ)) (hlo : 0 < v.lo + pow2Z v.prec) :
    (dLogNearOne N v).mem (Real.log x) := by
  set t : ℝ := (x - 1) / (x + 1)
  have hx_pos : 0 < x := by linarith
  have hxp : 0 < x + 1 := by linarith
  have ht_abs : |t| ≤ 1 / 5 := by
    rw [abs_le]
    constructor
    · dsimp only [t]; rw [le_div_iff₀ hxp]; linarith
    · dsimp only [t]; rw [div_le_iff₀ hxp]; linarith
  have hlog_eq : Real.log x = Real.log (1 + t) - Real.log (1 - t) := by
    have h1 : 1 + t = 2 * x / (x + 1) := by dsimp only [t]; field_simp [hxp.ne']; ring
    have h2 : 1 - t = 2 / (x + 1) := by dsimp only [t]; field_simp [hxp.ne']; ring
    have h1p : 0 < 1 + t := by rw [h1]; positivity
    have h2p : 0 < 1 - t := by rw [h2]; positivity
    rw [← Real.log_div h1p.ne' h2p.ne', h1, h2]
    congr 1
    field_simp [hxp.ne']
  set tD : DInt := ⟨fdiv ((v.lo - pow2Z v.prec) * pow2Z v.prec) (v.lo + pow2Z v.prec),
    cdiv ((v.hi - pow2Z v.prec) * pow2Z v.prec) (v.hi + pow2Z v.prec), v.prec⟩
  have htD : tD.mem t := atanh_param_mem hv hlo
  have hpoly : ((dAtanhAux tD tD.sq N).2.scaleInt 2).mem (atanhPoly N t) := by
    have h1 := (dAtanhAux_mem htD (DInt.sq_mem htD) N).2
    simpa [atanhPoly] using DInt.scaleInt_mem 2 h1
  have hprec : ((dAtanhAux tD tD.sq N).2.scaleInt 2).prec = v.prec := by
    rw [DInt.scaleInt_prec, (dAtanhAux_prec (DInt.sq_prec tD) N).2]
  have hdenZ : (0 : ℤ) < Int.ofNat (12 * (2 * N + 1) * 5 ^ (2 * N + 1)) :=
    Int.natCast_pos.mpr (by positivity)
  have hcd := real_le_cdiv (a := 25 * pow2Z v.prec) hdenZ
  have hbd := log_atanh_bound N ht_abs
  rw [← hlog_eq] at hbd
  have hrem : |Real.log x - atanhPoly N t| ≤
      ((cdiv (25 * pow2Z v.prec) (Int.ofNat (12 * (2 * N + 1) * 5 ^ (2 * N + 1))) : ℤ) : ℝ) /
        (2 : ℝ) ^ ((dAtanhAux tD tD.sq N).2.scaleInt 2).prec := by
    rw [hprec]
    refine hbd.trans ?_
    have hne : ((12 * (2 * N + 1) * 5 ^ (2 * N + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : 25 / (12 * ((2 * N + 1 : ℕ) : ℝ) * (5 : ℝ) ^ (2 * N + 1)) =
        (((25 * pow2Z v.prec : ℤ) : ℝ) /
          ((Int.ofNat (12 * (2 * N + 1) * 5 ^ (2 * N + 1)) : ℤ) : ℝ)) /
          (2 : ℝ) ^ v.prec := by
      have hcastN : ((Int.ofNat (12 * (2 * N + 1) * 5 ^ (2 * N + 1)) : ℤ) : ℝ) =
          12 * ((2 * N + 1 : ℕ) : ℝ) * (5 : ℝ) ^ (2 * N + 1) := by
        rw [Int.ofNat_eq_natCast, Int.cast_natCast]; push_cast; rfl
      rw [hcastN]
      push_cast; rw [pow2Z_eq_pow]; field_simp [(pow2R_pos v.prec).ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hcd (pow2R_pos v.prec).le
  exact DInt.widen_mem hpoly hrem

/-- Certified outward-rounded `Real.log 2 = 3 * Real.log (5/4) + Real.log (128/125)`. -/
def dLn2 (p : ℕ) : DInt :=
  let N := logOrder p
  let l1 := dLogNearOne N (DInt.ofRat 5 4 p)
  let l2 := dLogNearOne N (DInt.ofRat 128 125 p)
  DInt.add (l1.scaleInt 3) l2

@[simp] lemma dLn2_prec (p : ℕ) : (dLn2 p).prec = p := by
  unfold dLn2; simp

lemma dLn2_mem (p : ℕ) : (dLn2 p).mem (Real.log 2) := by
  have hlog2 : Real.log 2 = 3 * Real.log (5 / 4 : ℝ) + Real.log (128 / 125 : ℝ) := by
    have h1 : (3 : ℝ) * Real.log (5 / 4 : ℝ) = Real.log ((5 / 4 : ℝ) ^ 3) := by
      rw [Real.log_pow]; norm_num
    rw [h1, ← Real.log_mul (by positivity) (by positivity)]
    norm_num
  rw [hlog2]
  have hp2 : (0 : ℤ) < pow2Z p := pow2Z_pos p
  have h54_lo : 0 < (DInt.ofRat 5 4 p).lo + pow2Z p := by
    change 0 < (5 * pow2Z p) / (4 : ℤ) + pow2Z p
    have : 0 ≤ (5 * pow2Z p) / (4 : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    omega
  have h128_lo : 0 < (DInt.ofRat 128 125 p).lo + pow2Z p := by
    change 0 < (128 * pow2Z p) / (125 : ℤ) + pow2Z p
    have : 0 ≤ (128 * pow2Z p) / (125 : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    omega
  have hl1 := dLogNearOne_mem (logOrder p)
    (DInt.ofRat_mem 5 (by decide : 0 < 4) p) (by norm_num) (by norm_num) h54_lo
  have hl2 := dLogNearOne_mem (logOrder p)
    (DInt.ofRat_mem 128 (by decide : 0 < 125) p) (by norm_num) (by norm_num) h128_lo
  have h3l1 : ((dLogNearOne (logOrder p) (DInt.ofRat 5 4 p)).scaleInt 3).mem
      ((3 : ℝ) * Real.log ((5 : ℤ) / (4 : ℕ))) := by
    simpa using DInt.scaleInt_mem 3 hl1
  have hadd := DInt.add_mem h3l1 hl2
  simpa [dLn2] using hadd

/-- Certified `Real.log (m / 2^p)` for positive `m : ℕ` using a precomputed `ln2` enclosure
and 1-branch `Nat.log2` reduction (avoids recomputing `dLn2 p` inside tight loops). -/
def dLogPtWith (p : ℕ) (ln2 : DInt) (m : ℕ) : DInt :=
  let b := Nat.log2 m
  let N := logOrder p
  if 3 * m ≤ 4 * 2 ^ b then
    let v := DInt.ofRat (m : ℤ) (2 ^ b) p
    let k : ℤ := (b : ℤ) - (p : ℤ)
    DInt.add (dLogNearOne N v) (ln2.scaleInt k)
  else
    let v := DInt.ofRat (m : ℤ) (2 ^ (b + 1)) p
    let k : ℤ := (b : ℤ) + 1 - (p : ℤ)
    DInt.add (dLogNearOne N v) (ln2.scaleInt k)

@[simp] lemma dLogPtWith_prec (p : ℕ) {ln2 : DInt} (hln2 : ln2.prec = p) (m : ℕ) :
    (dLogPtWith p ln2 m).prec = p := by
  unfold dLogPtWith; dsimp only; split_ifs <;> simp [hln2]

lemma dLogPtWith_mem (p : ℕ) {ln2 : DInt} (hln2 : ln2.mem (Real.log 2)) {m : ℕ} (hm : 0 < m) :
    (dLogPtWith p ln2 m).mem (Real.log ((m : ℝ) / (2 : ℝ) ^ p)) := by
  set b := Nat.log2 m
  have hmne : m ≠ 0 := hm.ne'
  have hb_lo : 2 ^ b ≤ m := Nat.log2_self_le hmne
  have hb_hi : m < 2 ^ (b + 1) := (Nat.log2_lt hmne).mp (Nat.lt_succ_self _)
  have hb_loR : (2 : ℝ) ^ b ≤ (m : ℝ) := by exact_mod_cast hb_lo
  have hb_hiR : (m : ℝ) < (2 : ℝ) ^ (b + 1) := by exact_mod_cast hb_hi
  have hp2 : (0 : ℤ) < pow2Z p := pow2Z_pos p
  unfold dLogPtWith
  dsimp only
  split_ifs with hle
  · have hleR : 3 * (m : ℝ) ≤ 4 * (2 : ℝ) ^ b := by exact_mod_cast hle
    have hv_lo : (2 / 3 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ b := by
      rw [div_le_div_iff₀ (by norm_num) (pow2R_pos b)]; linarith
    have hv_hi : (m : ℝ) / (2 : ℝ) ^ b ≤ (4 / 3 : ℝ) := by
      rw [div_le_div_iff₀ (pow2R_pos b) (by norm_num)]; linarith
    have hv_mem : (DInt.ofRat (m : ℤ) (2 ^ b) p).mem ((m : ℝ) / (2 : ℝ) ^ b) := by
      simpa using DInt.ofRat_mem (m : ℤ) (by positivity : 0 < 2 ^ b) p
    have hv_pos : 0 < (DInt.ofRat (m : ℤ) (2 ^ b) p).lo + pow2Z p := by
      change 0 < ((m : ℤ) * pow2Z p) / ((2 ^ b : ℕ) : ℤ) + pow2Z p
      have h0 : 0 ≤ ((m : ℤ) * pow2Z p) / ((2 ^ b : ℕ) : ℤ) :=
        Int.ediv_nonneg (by positivity) (by positivity)
      omega
    have hlogv := dLogNearOne_mem (logOrder p) hv_mem hv_lo hv_hi hv_pos
    have hlogk := DInt.scaleInt_mem ((b : ℤ) - (p : ℤ)) hln2
    have hsplit : Real.log ((m : ℝ) / (2 : ℝ) ^ p) =
        Real.log ((m : ℝ) / (2 : ℝ) ^ b) + (((b : ℤ) - (p : ℤ) : ℤ) : ℝ) * Real.log 2 := by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [Real.log_div hmR.ne' (pow2R_pos p).ne', Real.log_div hmR.ne' (pow2R_pos b).ne',
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hsplit]
    exact DInt.add_mem hlogv hlogk
  · have hgt : 4 * 2 ^ b < 3 * m := Nat.lt_of_not_ge hle
    have hgtR : 4 * (2 : ℝ) ^ b < 3 * (m : ℝ) := by exact_mod_cast hgt
    have hv_lo : (2 / 3 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ (b + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (pow2R_pos (b + 1)), pow_succ]; linarith
    have hv_hi : (m : ℝ) / (2 : ℝ) ^ (b + 1) ≤ (4 / 3 : ℝ) := by
      rw [div_le_div_iff₀ (pow2R_pos (b + 1)) (by norm_num)]; linarith
    have hv_mem : (DInt.ofRat (m : ℤ) (2 ^ (b + 1)) p).mem ((m : ℝ) / (2 : ℝ) ^ (b + 1)) := by
      simpa using DInt.ofRat_mem (m : ℤ) (by positivity : 0 < 2 ^ (b + 1)) p
    have hv_pos : 0 < (DInt.ofRat (m : ℤ) (2 ^ (b + 1)) p).lo + pow2Z p := by
      change 0 < ((m : ℤ) * pow2Z p) / ((2 ^ (b + 1) : ℕ) : ℤ) + pow2Z p
      have h0 : 0 ≤ ((m : ℤ) * pow2Z p) / ((2 ^ (b + 1) : ℕ) : ℤ) :=
        Int.ediv_nonneg (by positivity) (by positivity)
      omega
    have hlogv := dLogNearOne_mem (logOrder p) hv_mem hv_lo hv_hi hv_pos
    have hlogk := DInt.scaleInt_mem ((b : ℤ) + 1 - (p : ℤ)) hln2
    have hsplit : Real.log ((m : ℝ) / (2 : ℝ) ^ p) =
        Real.log ((m : ℝ) / (2 : ℝ) ^ (b + 1)) + (((b : ℤ) + 1 - (p : ℤ) : ℤ) : ℝ) * Real.log 2 := by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [Real.log_div hmR.ne' (pow2R_pos p).ne', Real.log_div hmR.ne' (pow2R_pos (b + 1)).ne',
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hsplit]
    exact DInt.add_mem hlogv hlogk

/-- Certified `Real.log (m / 2^p)` for positive `m : ℕ` using 1-branch `Nat.log2` reduction. -/
def dLogPt (p : ℕ) (m : ℕ) : DInt := dLogPtWith p (dLn2 p) m

@[simp] lemma dLogPt_prec (p m : ℕ) : (dLogPt p m).prec = p :=
  dLogPtWith_prec p (dLn2_prec p) m

lemma dLogPt_mem (p : ℕ) {m : ℕ} (hm : 0 < m) :
    (dLogPt p m).mem (Real.log ((m : ℝ) / (2 : ℝ) ^ p)) :=
  dLogPtWith_mem p (dLn2_mem p) hm

/-- Certified `Real.log (m : ℝ)` for positive natural `m`. -/
def dLogNat (p : ℕ) (m : ℕ) : DInt := dLogPt p (m * 2 ^ p)

@[simp] lemma dLogNat_prec (p m : ℕ) : (dLogNat p m).prec = p := dLogPt_prec p (m * 2 ^ p)

lemma dLogNat_mem (p : ℕ) {m : ℕ} (hm : 0 < m) : (dLogNat p m).mem (Real.log (m : ℝ)) := by
  have h := dLogPt_mem p (Nat.mul_pos hm (by positivity : 0 < 2 ^ p))
  have heq : ((m * 2 ^ p : ℕ) : ℝ) / (2 : ℝ) ^ p = (m : ℝ) := by
    push_cast; exact mul_div_cancel_right₀ _ (pow2R_pos p).ne'
  rwa [heq] at h

/-- Certified `Real.log` on any strictly positive dyadic interval `I` (`0 < I.lo`). -/
def DInt.log (I : DInt) : DInt :=
  ⟨(dLogPt I.prec I.lo.toNat).lo, (dLogPt I.prec I.hi.toNat).hi, I.prec⟩

@[simp] lemma DInt.log_prec (I : DInt) : I.log.prec = I.prec := rfl

theorem DInt.log_mem {x : ℝ} {I : DInt} (hI : I.mem x) (hpos : 0 < I.lo) :
    I.log.mem (Real.log x) := by
  have hle : I.lo ≤ I.hi := DInt.valid_of_mem hI
  have hhi_pos : 0 < I.hi := lt_of_lt_of_le hpos hle
  have hloN : 0 < I.lo.toNat := by omega
  have hhiN : 0 < I.hi.toNat := by omega
  have h1 := dLogPt_mem I.prec hloN
  have h2 := dLogPt_mem I.prec hhiN
  have hlo_eq : ((I.lo.toNat : ℕ) : ℝ) = (I.lo : ℝ) := by
    have : (I.lo.toNat : ℤ) = I.lo := Int.toNat_of_nonneg hpos.le
    exact_mod_cast this
  have hhi_eq : ((I.hi.toNat : ℕ) : ℝ) = (I.hi : ℝ) := by
    have : (I.hi.toNat : ℤ) = I.hi := Int.toNat_of_nonneg hhi_pos.le
    exact_mod_cast this
  rw [hlo_eq] at h1
  rw [hhi_eq] at h2
  have hloR_pos : 0 < (I.lo : ℝ) / (2 : ℝ) ^ I.prec :=
    div_pos (Int.cast_pos.mpr hpos) (pow2R_pos I.prec)
  have hx_pos : 0 < x := lt_of_lt_of_le hloR_pos hI.1
  unfold DInt.mem at h1 h2 ⊢
  rw [dLogPt_prec] at h1 h2
  exact ⟨h1.1.trans (Real.log_le_log hloR_pos hI.1),
    (Real.log_le_log hx_pos hI.2).trans h2.2⟩

/-! ### Part 4: Overflow-Free Dyadic Rational Upper Bound for `exp(logHi / 2^p)` -/

/-- Exact dyadic rational `(num, shift)` representing `num / 2^shift`, upper-bounding
`Real.exp (logHi / 2^p)` for `logHi <= 0` without underflow even at `logHi ~ -200 * 2^p`. -/
def dExpUpperDyad (p : ℕ) (logHi : ℤ) : ℕ × ℕ :=
  if 0 ≤ logHi then (1, 0)
  else
    let ln2Hi := (dLn2 p).hi
    if ln2Hi ≤ 0 then (1, 0)
    else
      let K : ℕ := (-logHi).toNat / ln2Hi.toNat
      let rHi : ℤ := logHi + (K : ℤ) * ln2Hi
      let er := dExpPt p rHi
      (er.hi.toNat, p + K)

lemma dExpUpperDyad_sound (p : ℕ) (logHi : ℤ) (hle : logHi ≤ 0) :
    Real.exp ((logHi : ℝ) / (2 : ℝ) ^ p) ≤
      ((dExpUpperDyad p logHi).1 : ℝ) / (2 : ℝ) ^ (dExpUpperDyad p logHi).2 := by
  unfold dExpUpperDyad
  dsimp only
  split_ifs with h0 hln
  · have heq : logHi = 0 := le_antisymm hle h0
    simp [heq]
  · have hln2 := (dLn2_mem p).2
    have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hhi_pos : (0 : ℝ) < ((dLn2 p).hi : ℝ) / (2 : ℝ) ^ p :=
      lt_of_lt_of_le hpos (by simpa [DInt.mem] using hln2)
    have hhiZ : (0 : ℤ) < (dLn2 p).hi := by
      have : (0 : ℝ) < ((dLn2 p).hi : ℝ) := (div_pos_iff_of_pos_right (pow2R_pos p)).mp hhi_pos
      exact Int.cast_pos.mp this
    omega
  · set ln2Hi := (dLn2 p).hi
    set K : ℕ := (-logHi).toNat / ln2Hi.toNat
    set rHi : ℤ := logHi + (K : ℤ) * ln2Hi
    have hln2_le : Real.log 2 ≤ (ln2Hi : ℝ) / (2 : ℝ) ^ p := by
      simpa [DInt.mem, dLn2_prec] using (dLn2_mem p).2
    have harg : (logHi : ℝ) / (2 : ℝ) ^ p + (K : ℝ) * Real.log 2 ≤ (rHi : ℝ) / (2 : ℝ) ^ p := by
      have h1 : (K : ℝ) * Real.log 2 ≤ (K : ℝ) * ((ln2Hi : ℝ) / (2 : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_left hln2_le (Nat.cast_nonneg K)
      have h2 : (rHi : ℝ) / (2 : ℝ) ^ p =
          (logHi : ℝ) / (2 : ℝ) ^ p + (K : ℝ) * ((ln2Hi : ℝ) / (2 : ℝ) ^ p) := by
        dsimp only [rHi]; push_cast; ring
      linarith
    have her := (dExpPt_mem p rHi).2
    rw [dExpPt_prec] at her
    have her_hi_nn : 0 ≤ (dExpPt p rHi).hi := by
      have h0p : (0 : ℝ) ≤ ((dExpPt p rHi).hi : ℝ) / (2 : ℝ) ^ p :=
        (Real.exp_pos _).le.trans her
      have : (0 : ℝ) ≤ ((dExpPt p rHi).hi : ℝ) :=
        (div_nonneg_iff.mp h0p).resolve_right (fun h => not_le.mpr (pow2R_pos p) h.2) |>.1
      exact_mod_cast this
    have htoNat : (((dExpPt p rHi).hi.toNat : ℕ) : ℝ) = ((dExpPt p rHi).hi : ℝ) := by
      have : ((dExpPt p rHi).hi.toNat : ℤ) = (dExpPt p rHi).hi := Int.toNat_of_nonneg her_hi_nn
      exact_mod_cast this
    have hsplit : Real.exp ((logHi : ℝ) / (2 : ℝ) ^ p) =
        Real.exp ((logHi : ℝ) / (2 : ℝ) ^ p + (K : ℝ) * Real.log 2) / (2 : ℝ) ^ K := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel_right₀ _ (pow2R_pos K).ne']
    rw [hsplit, htoNat, pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr harg).trans her) (pow2R_pos K).le

end HqcDfr
