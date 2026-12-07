module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import HqcDfr.Params
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HqcDfr.CodeGeometry: Layer 1 Unconditional Theorems 3.1 & 3.2 (RM(1,7)^m & MDS Tie-Breaking)

Proves two 100% unconditional theorems valid for ANY arbitrarily correlated error vector `e'`
and ANY deterministic ML tie-breaking total order on `RM(1, 7)^m`:
1. **Theorem 3.1 (`all_ones_elim_odd_m`):** For odd `m` (in HQC, `m ∈ {3, 5}`), if
   `wt(z) >= 64 * m`, then there exists a weight-`64 * m` codeword `c ∈ RM_{64m}(1, 7)^m`
   with strictly `wt(z|_c) > 32 * m` (via folding + Parseval's identity on `F_2^7`).
2. **Theorem 3.2 (`dfr_le_worst_case`, `dfr_le_mds_unif_tie`):** Worst-case message and
   MDS uniform-message (`delta + 1 <= k`) exact tie-breaking bounds, proving the exact `1/2`
   tie factor per block via the fixed-point-free involution `c0 ↦ c0 + d` on `RM(1, 7)^m`.
-/

@[expose] public section

namespace HqcDfr

open scoped BigOperators

/-! ### Part 1: Hamming Weight & Restricted Weight Identities over `ZMod 2` -/

/-- Hamming weight of a binary vector `v : α → ZMod 2`. -/
def hammingWeight {α : Type*} [Fintype α] (v : α → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

/-- Hamming distance between two binary vectors over `ZMod 2`. -/
def hammingDist {α : Type*} [Fintype α] (u v : α → ZMod 2) : ℕ :=
  hammingWeight (u + v)

/-- Restricted Hamming weight `wt(z|_c) = |{i | z i ≠ 0 ∧ c i ≠ 0}|`. -/
def restrictedWeight {α : Type*} [Fintype α] (z c : α → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => z i ≠ 0 ∧ c i ≠ 0)).card

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma hammingWeight_add_eq {α : Type*} [Fintype α] (z c : α → ZMod 2) :
    hammingWeight (z + c) + 2 * restrictedWeight z c = hammingWeight z + hammingWeight c := by
  unfold hammingWeight restrictedWeight
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz := zmod2_cases (z i)
  have hc := zmod2_cases (c i)
  rcases hz with hz | hz <;> rcases hc with hc | hc <;> simp [hz, hc]
  decide

lemma hammingWeight_add_lt_iff {α : Type*} [Fintype α] (z c : α → ZMod 2) :
    hammingWeight (z + c) < hammingWeight z ↔ hammingWeight c < 2 * restrictedWeight z c := by
  have h := hammingWeight_add_eq z c
  omega

lemma hammingWeight_add_eq_iff {α : Type*} [Fintype α] (z c : α → ZMod 2) :
    hammingWeight (z + c) = hammingWeight z ↔ hammingWeight c = 2 * restrictedWeight z c := by
  have h := hammingWeight_add_eq z c
  omega

lemma hammingWeight_add_le_iff {α : Type*} [Fintype α] (z c : α → ZMod 2) :
    hammingWeight (z + c) ≤ hammingWeight z ↔ hammingWeight c ≤ 2 * restrictedWeight z c := by
  have h := hammingWeight_add_eq z c
  omega

lemma restrictedWeight_compl_add {α : Type*} [Fintype α] (z c : α → ZMod 2) :
    restrictedWeight z c + restrictedWeight z (fun i => 1 + c i) = hammingWeight z := by
  unfold restrictedWeight hammingWeight
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (z i) with hz | hz <;> rcases zmod2_cases (c i) with hc | hc <;>
    simp [hz, hc]
  decide

/-! ### Part 2: Duplicated Reed-Muller Code `RM(1, 7)^m` & Walsh-Hadamard Transform -/

/-- Domain `F_2^7` of `RM(1, 7)` (cardinality `128`). -/
abbrev RM7Domain := Fin 7 → ZMod 2

/-- Message space `ZMod 2 × F_2^7` of `RM(1, 7)^m` (cardinality `256`). -/
abbrev RMBlockMsg := ZMod 2 × RM7Domain

/-- Binary vector on one duplicated `RM(1, 7)^m` block (length `128 * m`). -/
abbrev RMBlockVec (m : ℕ) := Fin m × RM7Domain → ZMod 2

/-- Inner product on `F_2^7`. -/
def dotRM7 (u x : RM7Domain) : ZMod 2 := ∑ i : Fin 7, u i * x i

lemma dotRM7_add_left (u₁ u₂ x : RM7Domain) :
    dotRM7 (u₁ + u₂) x = dotRM7 u₁ x + dotRM7 u₂ x := by
  unfold dotRM7
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotRM7_add_right (u x₁ x₂ : RM7Domain) :
    dotRM7 u (x₁ + x₂) = dotRM7 u x₁ + dotRM7 u x₂ := by
  unfold dotRM7
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotRM7_zero_left (x : RM7Domain) : dotRM7 0 x = 0 := by
  simp [dotRM7]

lemma dotRM7_zero_right (u : RM7Domain) : dotRM7 u 0 = 0 := by
  simp [dotRM7]

/-- Duplicated `RM(1, 7)^m` codeword for message `(a, u) ∈ ZMod 2 × F_2^7`. -/
def rmCodeword (m : ℕ) (msg : RMBlockMsg) : RMBlockVec m :=
  fun p => msg.1 + dotRM7 msg.2 p.2

lemma rmCodeword_add (m : ℕ) (msg₁ msg₂ : RMBlockMsg) :
    rmCodeword m (msg₁ + msg₂) = rmCodeword m msg₁ + rmCodeword m msg₂ := by
  funext p
  simp only [rmCodeword, Prod.fst_add, Prod.snd_add, Pi.add_apply, dotRM7_add_left]
  ring

lemma rmCodeword_zero (m : ℕ) : rmCodeword m 0 = 0 := by
  funext p; simp [rmCodeword, dotRM7_zero_left]

lemma rmCodeword_all_ones (m : ℕ) : rmCodeword m (1, 0) = fun _ => 1 := by
  funext p; simp [rmCodeword, dotRM7_zero_left]

lemma card_rm7Domain : Fintype.card RM7Domain = 128 := by
  simp [RM7Domain]

lemma card_rmBlockMsg : Fintype.card RMBlockMsg = 256 := by
  simp [RMBlockMsg, RM7Domain]

/-- The `254` messages giving weight-`64 * m` codewords in `RM(1, 7)^m` (all `(a, u)` with `u ≠ 0`). -/
def rmWeight64Msgs : Finset RMBlockMsg :=
  Finset.univ.filter (fun msg => msg.2 ≠ 0)

lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma rmWeight64Msgs_card : rmWeight64Msgs.card = 254 := by
  have hcompl : (Finset.univ.filter (fun msg : RMBlockMsg => msg.2 = 0)).card = 2 := by
    have heq : Finset.univ.filter (fun msg : RMBlockMsg => msg.2 = 0) =
        ({(0, 0), (1, 0)} : Finset RMBlockMsg) := by
      ext ⟨a, u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      rcases zmod2_cases a with rfl | rfl <;> simp
    rw [heq]
    decide
  have hsum := card_filter_add_card_filter_not
    (Finset.univ : Finset RMBlockMsg) (fun msg => msg.2 = 0)
  have huniv : (Finset.univ : Finset RMBlockMsg).card = 256 := card_rmBlockMsg
  have hneq : Finset.univ.filter (fun msg : RMBlockMsg => ¬ msg.2 = 0) = rmWeight64Msgs := by
    ext x; simp [rmWeight64Msgs]
  rw [hneq] at hsum
  omega

lemma card_affine_rm7_nonzero (a : ZMod 2) {u : RM7Domain} (hu : u ≠ 0) :
    (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x ≠ 0)).card = 64 := by
  have hex : ∃ i₀ : Fin 7, u i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hui₀ : u i₀ = 1 := by
    rcases zmod2_cases (u i₀) with h | h
    · exact absurd h hi₀
    · exact h
  let flip : RM7Domain → RM7Domain := fun x => x + Pi.single i₀ 1
  have hflip_inv : Function.Involutive flip := by
    intro x; funext j; dsimp only [flip]
    rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
  have hflip_dot : ∀ x : RM7Domain, dotRM7 u (flip x) = dotRM7 u x + 1 := by
    intro x
    dsimp only [flip]
    rw [dotRM7_add_right]
    congr 1
    unfold dotRM7
    rw [Finset.sum_eq_single i₀]
    · simp [hui₀]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hbij : (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x ≠ 0)).card =
      (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x = 0)).card := by
    refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hflip_dot]
      rcases zmod2_cases (a + dotRM7 u x) with h | h
      · exact absurd h hx
      · rw [← add_assoc, h]; decide
    · intro x₁ _ x₂ _ h
      have := congrArg flip h
      rwa [hflip_inv x₁, hflip_inv x₂] at this
    · intro y hy
      refine ⟨flip y, ?_, hflip_inv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hflip_dot, ← add_assoc, hy]
      decide
  have hsum := card_filter_add_card_filter_not
    (Finset.univ : Finset RM7Domain) (fun x => a + dotRM7 u x = 0)
  have huniv : (Finset.univ : Finset RM7Domain).card = 128 := card_rm7Domain
  change (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x = 0)).card +
    (Finset.univ.filter (fun x : RM7Domain => a + dotRM7 u x ≠ 0)).card =
      (Finset.univ : Finset RM7Domain).card at hsum
  omega

lemma hammingWeight_rmCodeword_nonzero (m : ℕ) {msg : RMBlockMsg} (hmsg : msg ∈ rmWeight64Msgs) :
    hammingWeight (rmCodeword m msg) = 64 * m := by
  have hu : msg.2 ≠ 0 := (Finset.mem_filter.mp hmsg).2
  unfold hammingWeight rmCodeword
  have hprod : (Finset.univ : Finset (Fin m × RM7Domain)).filter
      (fun p => msg.1 + dotRM7 msg.2 p.2 ≠ 0) =
      (Finset.univ : Finset (Fin m)) ×ˢ
        ((Finset.univ : Finset RM7Domain).filter (fun x => msg.1 + dotRM7 msg.2 x ≠ 0)) := by
    ext ⟨r, x⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_affine_rm7_nonzero msg.1 hu, Nat.mul_comm]

lemma hammingWeight_rmCodeword_all_ones (m : ℕ) :
    hammingWeight (rmCodeword m (1, 0)) = 128 * m := by
  unfold hammingWeight
  rw [rmCodeword_all_ones]
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  simp [hne, Fintype.card_prod, Nat.mul_comm]

/-! ### Part 3: Walsh-Hadamard Transform, Parseval's Identity & Theorem 3.1 -/

/-- Multiplicative character `(-1)^<u, x>` on `F_2^7`. -/
def rmChar (u x : RM7Domain) : ℤ := if dotRM7 u x = 0 then 1 else -1

lemma rmChar_zero_left (x : RM7Domain) : rmChar 0 x = 1 := by
  simp [rmChar, dotRM7_zero_left]

lemma rmChar_mul (u x y : RM7Domain) : rmChar u x * rmChar u y = rmChar u (x + y) := by
  unfold rmChar
  rw [dotRM7_add_right]
  rcases zmod2_cases (dotRM7 u x) with hx | hx <;>
    rcases zmod2_cases (dotRM7 u y) with hy | hy <;>
    simp [hx, hy]
  decide

lemma rmChar_comm (u x : RM7Domain) : rmChar u x = rmChar x u := by
  unfold rmChar dotRM7
  have h : (∑ i : Fin 7, u i * x i) = ∑ i : Fin 7, x i * u i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h]

lemma sum_rmChar (x : RM7Domain) :
    (∑ u : RM7Domain, rmChar u x) = if x = 0 then 128 else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [rmChar, dotRM7_zero_right]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i₀ : Fin 7, x i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have hxi₀ : x i₀ = 1 := by
      rcases zmod2_cases (x i₀) with h | h
      · exact absurd h hi₀
      · exact h
    let flip : RM7Domain → RM7Domain := fun u => u + Pi.single i₀ 1
    have hflip_inv : Function.Involutive flip := by
      intro u; funext j; dsimp only [flip]
      rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
    have hflip_char : ∀ u : RM7Domain, rmChar (flip u) x = -rmChar u x := by
      intro u
      have hdot : dotRM7 (flip u) x = dotRM7 u x + 1 := by
        dsimp only [flip]
        rw [dotRM7_add_left]
        congr 1
        unfold dotRM7
        rw [Finset.sum_eq_single i₀]
        · simp [hxi₀]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      unfold rmChar
      rw [hdot]
      rcases zmod2_cases (dotRM7 u x) with h | h <;> simp [h]
      decide
    have hsum_neg : (∑ u : RM7Domain, rmChar u x) = -(∑ u : RM7Domain, rmChar u x) := by
      calc
        ∑ u : RM7Domain, rmChar u x
            = ∑ u : RM7Domain, rmChar (flip u) x :=
              (Equiv.sum_comp (Equiv.ofBijective flip hflip_inv.bijective) (fun u => rmChar u x)).symm
        _ = ∑ u : RM7Domain, (-rmChar u x) := Finset.sum_congr rfl fun u _ => hflip_char u
        _ = -(∑ u : RM7Domain, rmChar u x) := by rw [Finset.sum_neg_distrib]
    omega

/-- Walsh-Hadamard transform on `F_2^7`. -/
def wht (Z : RM7Domain → ℤ) (u : RM7Domain) : ℤ :=
  ∑ x : RM7Domain, rmChar u x * Z x

/-- **Parseval's Identity on `F_2^7`:** `∑ u, (wht Z u)^2 = 128 * ∑ x, (Z x)^2`. -/
theorem parseval_rm7 (Z : RM7Domain → ℤ) :
    (∑ u : RM7Domain, (wht Z u) ^ 2) = 128 * ∑ x : RM7Domain, (Z x) ^ 2 := by
  calc
    ∑ u : RM7Domain, (wht Z u) ^ 2
        = ∑ u : RM7Domain, (∑ x : RM7Domain, rmChar u x * Z x) *
            (∑ y : RM7Domain, rmChar u y * Z y) := by
          refine Finset.sum_congr rfl fun u _ => by rw [sq]; rfl
    _ = ∑ u : RM7Domain, ∑ x : RM7Domain, ∑ y : RM7Domain,
          (rmChar u (x + y) * (Z x * Z y)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← rmChar_mul]; ring
    _ = ∑ x : RM7Domain, ∑ y : RM7Domain,
          ((∑ u : RM7Domain, rmChar u (x + y)) * (Z x * Z y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
    _ = ∑ x : RM7Domain, (128 * (Z x) ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · have hx0 : x + x = 0 := funext fun i => zmod2_add_self (x i)
            rw [hx0, sum_rmChar]; simp [sq]
          · intro y _ hyx
            have hne : x + y ≠ 0 := by
              intro h
              have hxy : y = x := by
                funext i
                have hi := congrFun h i
                simp only [Pi.add_apply, Pi.zero_apply] at hi
                rcases zmod2_cases (x i) with hxi | hxi <;>
                  rcases zmod2_cases (y i) with hyi | hyi <;>
                  simp_all
              exact hyx hxy
            rw [sum_rmChar]; simp [hne]
          · intro h; exact absurd (Finset.mem_univ x) h
    _ = 128 * ∑ x : RM7Domain, (Z x) ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Folded integer vector `Z_x = m - 2 * ∑_{r=0}^{m-1} z_{r, x}` for ML decoding of `RM(1, 7)^m`. -/
def foldZ {m : ℕ} (z : RMBlockVec m) (x : RM7Domain) : ℤ :=
  (m : ℤ) - 2 * ∑ r : Fin m, if z (r, x) = 0 then (0 : ℤ) else 1

lemma foldZ_eq_sum {m : ℕ} (z : RMBlockVec m) (x : RM7Domain) :
    foldZ z x = ∑ r : Fin m, if z (r, x) = 0 then (1 : ℤ) else -1 := by
  unfold foldZ
  have h1 : (m : ℤ) = ∑ _r : Fin m, (1 : ℤ) := by simp
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> norm_num

lemma foldZ_sq_ge_one_of_odd {m : ℕ} (hm : Odd m) (z : RMBlockVec m) (x : RM7Domain) :
    1 ≤ (foldZ z x) ^ 2 := by
  rcases hm with ⟨k, rfl⟩
  unfold foldZ
  set s : ℤ := ∑ r : Fin (2 * k + 1), if z (r, x) = 0 then (0 : ℤ) else 1
  have hne : ((2 * k + 1 : ℕ) : ℤ) - 2 * s ≠ 0 := by
    push_cast; omega
  have habs : 1 ≤ |((2 * k + 1 : ℕ) : ℤ) - 2 * s| := Int.one_le_abs hne
  have hsq : (1 : ℤ) ^ 2 ≤ |((2 * k + 1 : ℕ) : ℤ) - 2 * s| ^ 2 :=
    pow_le_pow_left₀ (by decide) habs 2
  simpa [sq_abs] using hsq

lemma sum_pm_eq_card_sub_two_wt {α : Type*} [Fintype α] (v : α → ZMod 2) :
    (∑ i : α, if v i = 0 then (1 : ℤ) else -1) =
      (Fintype.card α : ℤ) - 2 * (hammingWeight v : ℤ) := by
  unfold hammingWeight
  have h1 : (Fintype.card α : ℤ) = ∑ _i : α, (1 : ℤ) := by simp
  have h2 : (Finset.univ.filter (fun i => v i ≠ 0)).card =
      ∑ i : α, if v i ≠ 0 then (1 : ℕ) else 0 := by rw [Finset.card_filter]
  rw [h1, h2]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hv : v i = 0 <;> simp [hv]

lemma wht_foldZ_eq_zero_msg {m : ℕ} (z : RMBlockVec m) (u : RM7Domain) :
    wht (foldZ z) u = 128 * (m : ℤ) - 2 * (hammingWeight (z + rmCodeword m (0, u)) : ℤ) := by
  unfold wht
  have hcard : (Fintype.card (Fin m × RM7Domain) : ℤ) = 128 * (m : ℤ) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_rm7Domain]; push_cast; ring
  rw [← hcard, ← sum_pm_eq_card_sub_two_wt (z + rmCodeword m (0, u))]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [foldZ_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [rmChar, Pi.add_apply, rmCodeword, zero_add]
  rcases zmod2_cases (z (r, x)) with hz | hz <;>
    rcases zmod2_cases (dotRM7 u x) with hd | hd <;>
    simp [hz, hd]
  decide

lemma neg_wht_foldZ_eq_one_msg {m : ℕ} (z : RMBlockVec m) (u : RM7Domain) :
    -wht (foldZ z) u = 128 * (m : ℤ) - 2 * (hammingWeight (z + rmCodeword m (1, u)) : ℤ) := by
  unfold wht
  have hcard : (Fintype.card (Fin m × RM7Domain) : ℤ) = 128 * (m : ℤ) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_rm7Domain]; push_cast; ring
  rw [← hcard, ← sum_pm_eq_card_sub_two_wt (z + rmCodeword m (1, u))]
  rw [Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [foldZ_eq_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [rmChar, Pi.add_apply, rmCodeword]
  rcases zmod2_cases (z (r, x)) with hz | hz <;>
    rcases zmod2_cases (dotRM7 u x) with hd | hd <;>
    simp [hz, hd] <;> decide

/-- **Theorem 3.1 (Odd-`m` Parseval All-Ones Elimination, 100% Unconditional):**
For odd `m` (e.g. `m = 3` in HQC-128, `m = 5` in HQC-192/256) and ANY block error `z`,
if `wt(z) >= 64 * m` (i.e., the all-ones codeword ties or beats `0`), then there exists a
weight-`64 * m` codeword `c ∈ RM_{64m}(1, 7)^m` with STRICTLY `wt(z|_c) > 32 * m`! -/
theorem all_ones_elim_odd_m {m : ℕ} (hm : Odd m) (z : RMBlockVec m)
    (hwt : 64 * m ≤ hammingWeight z) :
    ∃ msg ∈ rmWeight64Msgs, 32 * m < restrictedWeight z (rmCodeword m msg) := by
  by_cases hgt : 64 * m < hammingWeight z
  · let u0 : RM7Domain := Pi.single 0 1
    have hu0 : u0 ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp only [u0, Pi.single_eq_same, Pi.zero_apply] at h0
      exact (by decide : (1 : ZMod 2) ≠ 0) h0
    have hmem0 : ((0 : ZMod 2), u0) ∈ rmWeight64Msgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
    have hmem1 : ((1 : ZMod 2), u0) ∈ rmWeight64Msgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
    have hcompl : rmCodeword m (1, u0) = fun p => 1 + rmCodeword m (0, u0) p := by
      funext p; simp [rmCodeword]
    have hsum := restrictedWeight_compl_add z (rmCodeword m (0, u0))
    rw [← hcompl] at hsum
    by_cases h1 : 32 * m < restrictedWeight z (rmCodeword m (0, u0))
    · exact ⟨(0, u0), hmem0, h1⟩
    · exact ⟨(1, u0), hmem1, by omega⟩
  · have heq : hammingWeight z = 64 * m := by omega
    have hS0 : wht (foldZ z) 0 = 0 := by
      have h := wht_foldZ_eq_zero_msg z 0
      change wht (foldZ z) 0 = 128 * (m : ℤ) - 2 * (hammingWeight (z + rmCodeword m 0) : ℤ) at h
      rw [rmCodeword_zero, add_zero, heq] at h
      omega
    have hpars := parseval_rm7 (foldZ z)
    have hsum_ge : 128 * 128 ≤ ∑ u : RM7Domain, (wht (foldZ z) u) ^ 2 := by
      rw [hpars]
      have hge1 : (128 : ℤ) ≤ ∑ x : RM7Domain, (foldZ z x) ^ 2 := by
        have h1 : (128 : ℤ) = ∑ _x : RM7Domain, (1 : ℤ) := by simp
        rw [h1]
        exact Finset.sum_le_sum fun x _ => foldZ_sq_ge_one_of_odd hm z x
      omega
    have hex_u : ∃ u : RM7Domain, u ≠ 0 ∧ wht (foldZ z) u ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ u : RM7Domain, (wht (foldZ z) u) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u = 0
        · subst hu; simp [hS0]
        · simp [hall u hu]
      omega
    obtain ⟨u, hu_ne, hSu_ne⟩ := hex_u
    have hmem0 : ((0 : ZMod 2), u) ∈ rmWeight64Msgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ne⟩
    have hmem1 : ((1 : ZMod 2), u) ∈ rmWeight64Msgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ne⟩
    rcases lt_or_gt_of_ne hSu_ne with hneg | hpos
    · refine ⟨(1, u), hmem1, ?_⟩
      have h1 := neg_wht_foldZ_eq_one_msg z u
      have hlt : hammingWeight (z + rmCodeword m (1, u)) < hammingWeight z := by omega
      rw [hammingWeight_add_lt_iff, hammingWeight_rmCodeword_nonzero m hmem1] at hlt
      omega
    · refine ⟨(0, u), hmem0, ?_⟩
      have h1 := wht_foldZ_eq_zero_msg z u
      have hlt : hammingWeight (z + rmCodeword m (0, u)) < hammingWeight z := by omega
      rw [hammingWeight_add_lt_iff, hammingWeight_rmCodeword_nonzero m hmem0] at hlt
      omega

/-! ### Part 4: Theorem 3.2 (Unconditional Worst-Case & MDS Uniform-Message Tie-Breaking) -/

/-- Exact ML block decoding failure event on transmitted message `c0` and block error `z`
under an arbitrary deterministic tie-breaking rank `tieRank : RMBlockMsg → ℕ`. -/
def blockMLFail (m : ℕ) (tieRank : RMBlockMsg → ℕ) (c0 : RMBlockMsg) (z : RMBlockVec m) : Prop :=
  ∃ c1 : RMBlockMsg, c1 ≠ c0 ∧
    (hammingDist (rmCodeword m c0 + z) (rmCodeword m c1) < hammingWeight z ∨
      (hammingDist (rmCodeword m c0 + z) (rmCodeword m c1) = hammingWeight z ∧
        tieRank c1 < tieRank c0))

instance instDecidableBlockMLFail (m : ℕ) (tieRank : RMBlockMsg → ℕ)
    (c0 : RMBlockMsg) (z : RMBlockVec m) : Decidable (blockMLFail m tieRank c0 z) :=
  Fintype.decidableExistsFintype

/-- Concrete non-degenerate witness for `blockMLFail` (all-ones error on `m = 1`). -/
theorem blockMLFail_witness :
    blockMLFail 1 (fun _ => 0) 0 (fun _ => 1) := by
  refine ⟨(1, 0), by decide, Or.inl ?_⟩
  unfold hammingDist
  rw [rmCodeword_zero, zero_add, rmCodeword_all_ones]
  have h0 : (fun _ : Fin 1 × RM7Domain => (1 : ZMod 2)) + (fun _ => 1) = 0 := by
    funext p; exact zmod2_add_self 1
  rw [h0]
  have hw0 : hammingWeight (0 : RMBlockVec 1) = 0 := by simp [hammingWeight]
  have hw1 : hammingWeight (fun _ : Fin 1 × RM7Domain => (1 : ZMod 2)) = 128 := by
    simpa [rmCodeword_all_ones] using hammingWeight_rmCodeword_all_ones 1
  omega

lemma hammingDist_trans_eq (m : ℕ) (c0 c1 : RMBlockMsg) (z : RMBlockVec m) :
    hammingDist (rmCodeword m c0 + z) (rmCodeword m c1) =
      hammingWeight (z + rmCodeword m (c1 + c0)) := by
  unfold hammingDist
  congr 1
  rw [rmCodeword_add]
  funext p
  simp only [Pi.add_apply]
  ring

/-- Worst-case per-block failure indicator upper bound `f_blk^(1)(z)`. -/
noncomputable def fBlkVecWorst (m : ℕ) (z : RMBlockVec m) : ℝ :=
  Min.min 1 (∑ msg ∈ rmWeight64Msgs,
    if 32 * m ≤ restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0)

/-- MDS uniform-message per-block failure upper bound `f_blk^(1/2)(z)`. -/
noncomputable def fBlkVecHalf (m : ℕ) (z : RMBlockVec m) : ℝ :=
  Min.min 1 (∑ msg ∈ rmWeight64Msgs,
    ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
      (if restrictedWeight z (rmCodeword m msg) = 32 * m then (1 / 2 : ℝ) else 0)))

lemma fBlkVecWorst_nonneg (m : ℕ) (z : RMBlockVec m) : 0 ≤ fBlkVecWorst m z := by
  unfold fBlkVecWorst
  refine le_min zero_le_one (Finset.sum_nonneg fun _ _ => ?_)
  split_ifs <;> norm_num

lemma fBlkVecHalf_nonneg (m : ℕ) (z : RMBlockVec m) : 0 ≤ fBlkVecHalf m z := by
  unfold fBlkVecHalf
  refine le_min zero_le_one (Finset.sum_nonneg fun _ _ => ?_)
  split_ifs <;> norm_num

/-- For odd `m`, any ML block failure implies either some weight-`64m` codeword strictly wins
or ties `c0` with smaller `tieRank` (all-ones codeword `(1, 0)` eliminated by Theorem 3.1!). -/
lemma blockMLFail_imp_weight64 {m : ℕ} (hm : Odd m) (tieRank : RMBlockMsg → ℕ)
    (c0 : RMBlockMsg) (z : RMBlockVec m) (hfail : blockMLFail m tieRank c0 z) :
    ∃ d ∈ rmWeight64Msgs,
      32 * m < restrictedWeight z (rmCodeword m d) ∨
      (restrictedWeight z (rmCodeword m d) = 32 * m ∧ tieRank (c0 + d) < tieRank c0) := by
  obtain ⟨c1, hne, hcmp⟩ := hfail
  rw [hammingDist_trans_eq] at hcmp
  set d : RMBlockMsg := c1 + c0
  have hd_add : c0 + d = c1 := by
    ext i
    · change c0.1 + (c1.1 + c0.1) = c1.1
      rw [add_comm c1.1 c0.1, ← add_assoc, zmod2_add_self, zero_add]
    · change c0.2 i + (c1.2 i + c0.2 i) = c1.2 i
      rw [add_comm (c1.2 i) (c0.2 i), ← add_assoc, zmod2_add_self, zero_add]
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hd_add
    exact hne hd_add.symm
  by_cases hu : d.2 = 0
  · have ha : d.1 = 1 := by
      rcases zmod2_cases d.1 with h0 | h1
      · exact absurd (Prod.ext h0 hu) hd_ne
      · exact h1
    have hd_eq : d = (1, 0) := Prod.ext ha hu
    have hle : hammingWeight (z + rmCodeword m (1, 0)) ≤ hammingWeight z := by
      rw [← hd_eq]
      rcases hcmp with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    rw [hammingWeight_add_le_iff, hammingWeight_rmCodeword_all_ones] at hle
    have hrest : restrictedWeight z (rmCodeword m (1, 0)) = hammingWeight z := by
      unfold restrictedWeight hammingWeight
      rw [rmCodeword_all_ones]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h10]
    rw [hrest] at hle
    obtain ⟨d', hd'_mem, hd'_gt⟩ := all_ones_elim_odd_m hm z (by omega)
    exact ⟨d', hd'_mem, Or.inl hd'_gt⟩
  · have hd_mem : d ∈ rmWeight64Msgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hwd : hammingWeight (rmCodeword m d) = 64 * m :=
      hammingWeight_rmCodeword_nonzero m hd_mem
    rcases hcmp with hlt | ⟨heq, hrank⟩
    · rw [hammingWeight_add_lt_iff, hwd] at hlt
      exact ⟨d, hd_mem, Or.inl (by omega)⟩
    · rw [hammingWeight_add_eq_iff, hwd] at heq
      rw [← hd_add] at hrank
      exact ⟨d, hd_mem, Or.inr ⟨by omega, hrank⟩⟩

lemma blockMLFail_le_fBlkVecWorst {m : ℕ} (hm : Odd m) (tieRank : RMBlockMsg → ℕ)
    (c0 : RMBlockMsg) (z : RMBlockVec m) :
    (if blockMLFail m tieRank c0 z then (1 : ℝ) else 0) ≤ fBlkVecWorst m z := by
  by_cases hfail : blockMLFail m tieRank c0 z
  · simp only [hfail, ↓reduceIte]
    unfold fBlkVecWorst
    refine le_min le_rfl ?_
    obtain ⟨d, hd_mem, hcase⟩ := blockMLFail_imp_weight64 hm tieRank c0 z hfail
    have hge : 32 * m ≤ restrictedWeight z (rmCodeword m d) := by
      rcases hcase with h | ⟨h, _⟩ <;> omega
    have hterm : (1 : ℝ) = (if 32 * m ≤ restrictedWeight z (rmCodeword m d) then 1 else 0) := by
      simp [hge]
    calc
      (1 : ℝ) = (if 32 * m ≤ restrictedWeight z (rmCodeword m d) then 1 else 0) := hterm
      _ ≤ ∑ msg ∈ rmWeight64Msgs,
            if 32 * m ≤ restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0 := by
          refine Finset.single_le_sum (f := fun msg =>
            if 32 * m ≤ restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0)
            (fun msg _ => ?_) hd_mem
          split_ifs <;> norm_num
  · simp only [hfail, ↓reduceIte]
    exact fBlkVecWorst_nonneg m z

/-- Fixed-point-free involution lemma: for ANY injective `tieRank` and ANY nonzero `d : RMBlockMsg`,
exactly `128` of the `256` messages `c0` satisfy `tieRank (c0 + d) < tieRank c0`! -/
lemma card_tie_loss_eq_half {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {d : RMBlockMsg} (hd : d ≠ 0) :
    (Finset.univ.filter (fun c0 : RMBlockMsg => tieRank (c0 + d) < tieRank c0)).card = 128 := by
  let inv : RMBlockMsg → RMBlockMsg := fun c0 => c0 + d
  have hinv_invol : Function.Involutive inv := by
    intro c0
    ext i
    · change (c0.1 + d.1) + d.1 = c0.1; rw [add_assoc, zmod2_add_self, add_zero]
    · change (c0.2 i + d.2 i) + d.2 i = c0.2 i; rw [add_assoc, zmod2_add_self, add_zero]
  have hne : ∀ c0 : RMBlockMsg, c0 + d ≠ c0 := by
    intro c0 h
    have h0 : d = 0 := by
      have := congrArg (fun x => x + c0) h
      ext i
      · have h1 := congrArg Prod.fst this
        simp only [Prod.fst_add] at h1
        have hl : c0.1 + d.1 + c0.1 = d.1 := by
          rw [add_comm c0.1 d.1, add_assoc, zmod2_add_self, add_zero]
        have hr : c0.1 + c0.1 = 0 := zmod2_add_self c0.1
        rw [hl, hr] at h1; exact h1
      · have h2 := congrFun (congrArg Prod.snd this) i
        simp only [Prod.snd_add, Pi.add_apply] at h2
        have hl : c0.2 i + d.2 i + c0.2 i = d.2 i := by
          rw [add_comm (c0.2 i) (d.2 i), add_assoc, zmod2_add_self, add_zero]
        have hr : c0.2 i + c0.2 i = 0 := zmod2_add_self (c0.2 i)
        rw [hl, hr] at h2; exact h2
    exact hd h0
  have hbij : (Finset.univ.filter (fun c0 : RMBlockMsg => tieRank (c0 + d) < tieRank c0)).card =
      (Finset.univ.filter (fun c0 : RMBlockMsg => ¬ tieRank (c0 + d) < tieRank c0)).card := by
    refine Finset.card_bij (fun c0 _ => inv c0) ?_ ?_ ?_
    · intro c0 hc0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc0 ⊢
      have heq : inv c0 + d = c0 := hinv_invol c0
      rw [heq]
      change ¬ tieRank c0 < tieRank (c0 + d)
      omega
    · intro x₁ _ x₂ _ h
      have := congrArg inv h
      rwa [hinv_invol x₁, hinv_invol x₂] at this
    · intro y hy
      refine ⟨inv y, ?_, hinv_invol y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have heq : inv y + d = y := hinv_invol y
      have hneq : tieRank y ≠ tieRank (inv y) := fun h => hne y (hinj h).symm
      rw [heq]
      change tieRank y < tieRank (y + d)
      change tieRank y ≠ tieRank (y + d) at hneq
      omega
  have hsum := card_filter_add_card_filter_not
    (Finset.univ : Finset RMBlockMsg) (fun c0 => tieRank (c0 + d) < tieRank c0)
  have huniv : (Finset.univ : Finset RMBlockMsg).card = 256 := card_rmBlockMsg
  omega

/-- Single-block uniform-message tie-breaking bound (exact `1/2` per tied codeword!). -/
theorem avg_blockMLFail_le_fBlkVecHalf {m : ℕ} (hm : Odd m) {tieRank : RMBlockMsg → ℕ}
    (hinj : Function.Injective tieRank) (z : RMBlockVec m) :
    (∑ c0 : RMBlockMsg, if blockMLFail m tieRank c0 z then (1 : ℝ) else 0) / 256 ≤
      fBlkVecHalf m z := by
  unfold fBlkVecHalf
  refine le_min ?_ ?_
  · rw [div_le_one (by norm_num)]
    calc
      (∑ c0 : RMBlockMsg, if blockMLFail m tieRank c0 z then (1 : ℝ) else 0)
          ≤ ∑ _c0 : RMBlockMsg, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = 256 := by simp
  · have hpt : ∀ c0 : RMBlockMsg,
        (if blockMLFail m tieRank c0 z then (1 : ℝ) else 0) ≤
          ∑ d ∈ rmWeight64Msgs,
            ((if 32 * m < restrictedWeight z (rmCodeword m d) then (1 : ℝ) else 0) +
             (if restrictedWeight z (rmCodeword m d) = 32 * m ∧ tieRank (c0 + d) < tieRank c0
              then (1 : ℝ) else 0)) := by
      intro c0
      by_cases hfail : blockMLFail m tieRank c0 z
      · simp only [hfail, ↓reduceIte]
        obtain ⟨d, hd_mem, hcase⟩ := blockMLFail_imp_weight64 hm tieRank c0 z hfail
        have h1 : (1 : ℝ) ≤
            (if 32 * m < restrictedWeight z (rmCodeword m d) then (1 : ℝ) else 0) +
            (if restrictedWeight z (rmCodeword m d) = 32 * m ∧ tieRank (c0 + d) < tieRank c0
              then (1 : ℝ) else 0) := by
          rcases hcase with hgt | ⟨heq, hrk⟩
          · simp only [hgt, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [heq, hrk, and_self, ↓reduceIte]; split_ifs <;> norm_num
        refine h1.trans (Finset.single_le_sum (f := fun d' =>
          (if 32 * m < restrictedWeight z (rmCodeword m d') then (1 : ℝ) else 0) +
          (if restrictedWeight z (rmCodeword m d') = 32 * m ∧ tieRank (c0 + d') < tieRank c0
            then (1 : ℝ) else 0)) (fun d' _ => ?_) hd_mem)
        split_ifs <;> norm_num
      · simp only [hfail, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc
      (∑ c0 : RMBlockMsg, if blockMLFail m tieRank c0 z then (1 : ℝ) else 0) / 256
          ≤ (∑ c0 : RMBlockMsg, ∑ d ∈ rmWeight64Msgs,
              ((if 32 * m < restrictedWeight z (rmCodeword m d) then (1 : ℝ) else 0) +
               (if restrictedWeight z (rmCodeword m d) = 32 * m ∧ tieRank (c0 + d) < tieRank c0
                then (1 : ℝ) else 0))) / 256 :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun c0 _ => hpt c0) (by norm_num)
      _ = ∑ d ∈ rmWeight64Msgs,
            ((∑ c0 : RMBlockMsg,
                ((if 32 * m < restrictedWeight z (rmCodeword m d) then (1 : ℝ) else 0) +
                 (if restrictedWeight z (rmCodeword m d) = 32 * m ∧ tieRank (c0 + d) < tieRank c0
                  then (1 : ℝ) else 0))) / 256) := by
            rw [Finset.sum_comm, Finset.sum_div]
      _ = ∑ d ∈ rmWeight64Msgs,
            ((if 32 * m < restrictedWeight z (rmCodeword m d) then (1 : ℝ) else 0) +
             (if restrictedWeight z (rmCodeword m d) = 32 * m then (1 / 2 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_ne : d ≠ 0 := by
              have hu : d.2 ≠ 0 := (Finset.mem_filter.mp hd).2
              intro h0; exact hu (congrArg Prod.snd h0)
            rw [Finset.sum_add_distrib, add_div]
            congr 1
            · rw [Finset.sum_const, Finset.card_univ, card_rmBlockMsg]
              split_ifs <;> norm_num
            · by_cases heq : restrictedWeight z (rmCodeword m d) = 32 * m
              · simp only [heq, true_and, ↓reduceIte]
                have hcnt : (∑ c0 : RMBlockMsg, if tieRank (c0 + d) < tieRank c0 then (1 : ℝ) else 0) =
                    ((Finset.univ.filter (fun c0 : RMBlockMsg =>
                      tieRank (c0 + d) < tieRank c0)).card : ℝ) := by
                  simp [Finset.sum_boole]
                rw [hcnt, card_tie_loss_eq_half hinj hd_ne]
                norm_num
              · simp [heq]

/-! ### Part 5: Concatenated Outer RS + Inner `RM(1, 7)^m` Decoder Bounds (Theorem 3.2) -/

/-- Bounded-distance outer RS decoding failure: strictly more than `delta` inner blocks fail. -/
def outerDecodeFail {n n1 m : ℕ} (blkSlice : Fin n1 → (Fin n → ZMod 2) → RMBlockVec m)
    (delta : ℕ) (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg)
    (e : Fin n → ZMod 2) : Prop :=
  delta + 1 ≤ (Finset.univ.filter (fun j : Fin n1 => blockMLFail m tieRank (cw j) (blkSlice j e))).card

instance instDecidableOuterDecodeFail {n n1 m : ℕ}
    (blkSlice : Fin n1 → (Fin n → ZMod 2) → RMBlockVec m)
    (delta : ℕ) (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg)
    (e : Fin n → ZMod 2) : Decidable (outerDecodeFail blkSlice delta tieRank cw e) :=
  Nat.decLe _ _

/-- Concrete non-degenerate witness for `outerDecodeFail`. -/
theorem outerDecodeFail_witness :
    outerDecodeFail (fun (_ : Fin 1) (_ : Fin 1 → ZMod 2) => (fun _ : Fin 1 × RM7Domain => (1 : ZMod 2)))
      0 (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  unfold outerDecodeFail
  have h1 : (0 : Fin 1) ∈ Finset.univ.filter
      (fun j : Fin 1 => blockMLFail 1 (fun _ => 0) 0 (fun _ => 1)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact blockMLFail_witness
  exact Finset.one_le_card.mpr ⟨0, h1⟩

/-- Combinatorial union bound: `1[|S| >= t] <= sum_{J ∈ powersetCard t} prod_{j ∈ J} 1[j ∈ S]`. -/
lemma indicator_card_ge_le_powersetCard {α : Type*} [DecidableEq α] [Fintype α]
    (P : α → Prop) [DecidablePred P] (t : ℕ) :
    (if t ≤ (Finset.univ.filter P).card then (1 : ℝ) else 0) ≤
      ∑ J ∈ Finset.powersetCard t (Finset.univ : Finset α),
        ∏ j ∈ J, if P j then (1 : ℝ) else 0 := by
  by_cases hge : t ≤ (Finset.univ.filter P).card
  · simp only [hge, ↓reduceIte]
    obtain ⟨J0, hJ0_sub, hJ0_card⟩ := Finset.exists_subset_card_eq hge
    have hJ0_mem : J0 ∈ Finset.powersetCard t (Finset.univ : Finset α) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ0_card⟩
    have hprod1 : (∏ j ∈ J0, if P j then (1 : ℝ) else 0) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hPj : P j := (Finset.mem_filter.mp (hJ0_sub hj)).2
      simp [hPj]
    calc
      (1 : ℝ) = ∏ j ∈ J0, if P j then (1 : ℝ) else 0 := hprod1.symm
      _ ≤ ∑ J ∈ Finset.powersetCard t (Finset.univ : Finset α),
            ∏ j ∈ J, if P j then (1 : ℝ) else 0 := by
          refine Finset.single_le_sum (f := fun J => ∏ j ∈ J, if P j then (1 : ℝ) else 0)
            (fun J _ => ?_) hJ0_mem
          refine Finset.prod_nonneg fun _ _ => ?_
          split_ifs <;> norm_num
  · simp only [hge, ↓reduceIte]
    exact Finset.sum_nonneg fun J _ =>
      Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num

/-- **Theorem 3.2(1) (Unconditional Worst-Case Message Bound):**
Valid for ANY odd `m`, ANY deterministic tie-breaker `tieRank`, ANY fixed outer codeword `cw`,
and ANY arbitrarily correlated non-negative distribution `w` on `e' ∈ F_2^n`. -/
theorem dfr_le_worst_case {n n1 m : ℕ} (hm : Odd m)
    (blkSlice : Fin n1 → (Fin n → ZMod 2) → RMBlockVec m)
    (delta : ℕ) (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg)
    (w : (Fin n → ZMod 2) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ e : Fin n → ZMod 2, w e * if outerDecodeFail blkSlice delta tieRank cw e then 1 else 0) ≤
      ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
        ∑ e : Fin n → ZMod 2, w e * ∏ j ∈ J, fBlkVecWorst m (blkSlice j e) := by
  calc
    (∑ e : Fin n → ZMod 2, w e * if outerDecodeFail blkSlice delta tieRank cw e then 1 else 0)
        ≤ ∑ e : Fin n → ZMod 2, w e *
            ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
              ∏ j ∈ J, if blockMLFail m tieRank (cw j) (blkSlice j e) then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e)
          exact indicator_card_ge_le_powersetCard
            (fun j : Fin n1 => blockMLFail m tieRank (cw j) (blkSlice j e)) (delta + 1)
    _ ≤ ∑ e : Fin n → ZMod 2, w e *
            ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
              ∏ j ∈ J, fBlkVecWorst m (blkSlice j e) := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e)
          refine Finset.sum_le_sum fun J _ => ?_
          refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
          · split_ifs <;> norm_num
          · exact blockMLFail_le_fBlkVecWorst hm tieRank (cw j) (blkSlice j e)
    _ = ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
          ∑ e : Fin n → ZMod 2, w e * ∏ j ∈ J, fBlkVecWorst m (blkSlice j e) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm

/-- Exact MDS projection property of an outer `[n1, k]` code over `RMBlockMsg` (`F_{2^8}`):
projecting `enc msg` onto any subset `J` of at most `k` coordinates is uniform over `RMBlockMsg^J`. -/
def IsMDSProjection {n1 k : ℕ} (enc : (Fin k → RMBlockMsg) → (Fin n1 → RMBlockMsg)) : Prop :=
  ∀ (J : Finset (Fin n1)), J.card ≤ k → ∀ (y : J → RMBlockMsg),
    (Finset.univ.filter (fun msg : Fin k → RMBlockMsg => ∀ j : J, enc msg j = y j)).card =
      256 ^ (k - J.card)

/-- Concrete non-degenerate witness for `IsMDSProjection`: the `[3, 2]` parity-check MDS code
`enc (m0, m1) = (m0, m1, m0 + m1)` over `RMBlockMsg`. -/
def mds32Enc (msg : Fin 2 → RMBlockMsg) (j : Fin 3) : RMBlockMsg :=
  match j with
  | ⟨0, _⟩ => msg 0
  | ⟨1, _⟩ => msg 1
  | ⟨2, _⟩ => msg 0 + msg 1

private lemma rmBlockMsg_add_cancel (a b : RMBlockMsg) : a + (a + b) = b := by
  ext i
  · change a.1 + (a.1 + b.1) = b.1; rw [← add_assoc, zmod2_add_self, zero_add]
  · change a.2 i + (a.2 i + b.2 i) = b.2 i; rw [← add_assoc, zmod2_add_self, zero_add]

private lemma mds32_pair_card {J : Finset (Fin 3)} (hcard : J.card = 2)
    (y : J → RMBlockMsg) :
    (Finset.univ.filter (fun msg : Fin 2 → RMBlockMsg => ∀ j : J, mds32Enc msg j = y j)).card = 1 := by
  have hnot_all : ¬ ((0 : Fin 3) ∈ J ∧ (1 : Fin 3) ∈ J ∧ (2 : Fin 3) ∈ J) := by
    rintro ⟨h0, h1, h2⟩
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ J := by
      intro x _; fin_cases x <;> assumption
    have hle := Finset.card_le_card hsub
    simp at hle; omega
  by_cases h0 : (0 : Fin 3) ∈ J
  · by_cases h1 : (1 : Fin 3) ∈ J
    · have h2 : (2 : Fin 3) ∉ J := fun h2 => hnot_all ⟨h0, h1, h2⟩
      have hJeq : J = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      let msg0 : Fin 2 → RMBlockMsg := fun i => if i = 0 then y ⟨0, h0⟩ else y ⟨1, h1⟩
      have hfilt : Finset.univ.filter (fun msg => ∀ j : J, mds32Enc msg j = y j) = {msg0} := by
        ext msg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext i; fin_cases i
          · simpa [msg0, mds32Enc] using h ⟨0, h0⟩
          · simpa [msg0, mds32Enc] using h ⟨1, h1⟩
        · rintro rfl ⟨j, hj⟩
          rw [hJeq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [msg0, mds32Enc]
      rw [hfilt, Finset.card_singleton]
    · have h2 : (2 : Fin 3) ∈ J := by
        by_contra h2
        have : J = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2]
        rw [this] at hcard; norm_num at hcard
      have hJeq : J = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      let msg0 : Fin 2 → RMBlockMsg := fun i => if i = 0 then y ⟨0, h0⟩ else y ⟨0, h0⟩ + y ⟨2, h2⟩
      have hfilt : Finset.univ.filter (fun msg => ∀ j : J, mds32Enc msg j = y j) = {msg0} := by
        ext msg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext i; fin_cases i
          · simpa [msg0, mds32Enc] using h ⟨0, h0⟩
          · have h0' : msg 0 = y ⟨0, h0⟩ := by simpa [mds32Enc] using h ⟨0, h0⟩
            have h2' : msg 0 + msg 1 = y ⟨2, h2⟩ := by simpa [mds32Enc] using h ⟨2, h2⟩
            change msg 1 = y ⟨0, h0⟩ + y ⟨2, h2⟩
            rw [← h0', ← h2']
            exact (rmBlockMsg_add_cancel (msg 0) (msg 1)).symm
        · rintro rfl ⟨j, hj⟩
          rw [hJeq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp [msg0, mds32Enc]
          · simpa [msg0, mds32Enc] using rmBlockMsg_add_cancel (y ⟨0, h0⟩) (y ⟨2, h2⟩)
      rw [hfilt, Finset.card_singleton]
  · have h12 : (1 : Fin 3) ∈ J ∧ (2 : Fin 3) ∈ J := by
      by_contra h
      have hsub : J.card ≤ 1 := by
        by_cases h1 : (1 : Fin 3) ∈ J
        · have h2 : (2 : Fin 3) ∉ J := fun h2 => h ⟨h1, h2⟩
          have : J = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
          rw [this]; decide
        · by_cases h2 : (2 : Fin 3) ∈ J
          · have : J = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
            rw [this]; decide
          · have : J = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2]
            rw [this]; decide
      omega
    obtain ⟨h1, h2⟩ := h12
    have hJeq : J = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    let msg0 : Fin 2 → RMBlockMsg := fun i => if i = 0 then y ⟨1, h1⟩ + y ⟨2, h2⟩ else y ⟨1, h1⟩
    have hfilt : Finset.univ.filter (fun msg => ∀ j : J, mds32Enc msg j = y j) = {msg0} := by
      ext msg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; funext i; fin_cases i
        · have h1' : msg 1 = y ⟨1, h1⟩ := by simpa [mds32Enc] using h ⟨1, h1⟩
          have h2' : msg 0 + msg 1 = y ⟨2, h2⟩ := by simpa [mds32Enc] using h ⟨2, h2⟩
          change msg 0 = y ⟨1, h1⟩ + y ⟨2, h2⟩
          rw [← h1', ← h2', add_comm (msg 0) (msg 1)]
          exact (rmBlockMsg_add_cancel (msg 1) (msg 0)).symm
        · simpa [msg0, mds32Enc] using h ⟨1, h1⟩
      · rintro rfl ⟨j, hj⟩
        rw [hJeq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp [msg0, mds32Enc]
        · change (y ⟨1, h1⟩ + y ⟨2, h2⟩) + y ⟨1, h1⟩ = y ⟨2, h2⟩
          rw [add_comm _ (y ⟨1, h1⟩)]
          exact rmBlockMsg_add_cancel (y ⟨1, h1⟩) (y ⟨2, h2⟩)
    rw [hfilt, Finset.card_singleton]

private lemma mds32_single_card_poly {α : Type*} [Fintype α] [DecidableEq α] [AddCommGroup α]
    (hchar2 : ∀ a : α, a + a = 0) (j0 : Fin 3) (v : α) :
    (Finset.univ.filter (fun msg : Fin 2 → α =>
      (match j0 with | ⟨0, _⟩ => msg 0 | ⟨1, _⟩ => msg 1 | ⟨2, _⟩ => msg 0 + msg 1) = v)).card =
      Fintype.card α := by
  have hcancel : ∀ a b : α, a + (a + b) = b := fun a b => by rw [← add_assoc, hchar2, zero_add]
  rw [← Finset.card_univ]
  fin_cases j0
  · refine Finset.card_bij (fun msg _ => msg 1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro m₁ hm₁ m₂ hm₂ heq1
      have h1 : m₁ 0 = v := (Finset.mem_filter.mp hm₁).2
      have h2 : m₂ 0 = v := (Finset.mem_filter.mp hm₂).2
      funext i; fin_cases i
      · exact h1.trans h2.symm
      · exact heq1
    · intro b _
      refine ⟨fun i => if i = 0 then v else b, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  · refine Finset.card_bij (fun msg _ => msg 0) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro m₁ hm₁ m₂ hm₂ heq0
      have h1 : m₁ 1 = v := (Finset.mem_filter.mp hm₁).2
      have h2 : m₂ 1 = v := (Finset.mem_filter.mp hm₂).2
      funext i; fin_cases i
      · exact heq0
      · exact h1.trans h2.symm
    · intro a _
      refine ⟨fun i => if i = 0 then a else v, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  · refine Finset.card_bij (fun msg _ => msg 0) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro m₁ hm₁ m₂ hm₂ heq0
      have h1 : m₁ 0 + m₁ 1 = v := (Finset.mem_filter.mp hm₁).2
      have h2 : m₂ 0 + m₂ 1 = v := (Finset.mem_filter.mp hm₂).2
      funext i; fin_cases i
      · exact heq0
      · rw [← heq0] at h2
        have h12 := congrArg (fun z => m₁ 0 + z) (h1.trans h2.symm)
        rwa [hcancel, hcancel] at h12
    · intro a _
      refine ⟨fun i => if i = 0 then a else a + v, ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (if (0 : Fin 2) = 0 then a else a + v) + (if (1 : Fin 2) = 0 then a else a + v) = v
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      exact hcancel a v

private lemma mds32_single_card_eq (j0 : Fin 3) (v : RMBlockMsg) :
    (Finset.univ.filter (fun msg : Fin 2 → RMBlockMsg => mds32Enc msg j0 = v)).card = 256 := by
  have hchar2 : ∀ a : RMBlockMsg, a + a = 0 := fun a => by
    ext i
    · exact zmod2_add_self a.1
    · exact zmod2_add_self (a.2 i)
  exact (mds32_single_card_poly hchar2 j0 v).trans card_rmBlockMsg

private lemma mds32_single_card {J : Finset (Fin 3)} (hcard : J.card = 1)
    (y : J → RMBlockMsg) :
    (Finset.univ.filter (fun msg : Fin 2 → RMBlockMsg => ∀ j : J, mds32Enc msg j = y j)).card = 256 := by
  obtain ⟨j0, rfl⟩ := Finset.card_eq_one.mp hcard
  have hfilt : Finset.univ.filter (fun msg : Fin 2 → RMBlockMsg =>
      ∀ j : ({j0} : Finset (Fin 3)), mds32Enc msg j = y j) =
      Finset.univ.filter (fun msg : Fin 2 → RMBlockMsg =>
        mds32Enc msg j0 = y ⟨j0, Finset.mem_singleton_self j0⟩) := by
    ext msg; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact h ⟨j0, Finset.mem_singleton_self j0⟩
    · rintro h ⟨j, hj⟩; simp only [Finset.mem_singleton] at hj; subst hj; exact h
  rw [hfilt]
  exact mds32_single_card_eq j0 (y ⟨j0, Finset.mem_singleton_self j0⟩)

/-- Concrete non-degenerate witness for `IsMDSProjection`. -/
theorem isMDSProjection_witness : IsMDSProjection mds32Enc := by
  intro J hJ y
  have hcases : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [h0, Nat.sub_zero]
    have hJeq : J = ∅ := Finset.card_eq_zero.mp h0
    have hfilt : Finset.univ.filter (fun msg : Fin 2 → RMBlockMsg => ∀ j : J, mds32Enc msg j = y j) =
        Finset.univ := by ext msg; simp [hJeq]
    rw [hfilt, Finset.card_univ, Fintype.card_pi]
    simp
  · rw [h1]; simpa using mds32_single_card h1 y
  · rw [h2]; simpa using mds32_pair_card h2 y

/-- Exact MDS projection factorization lemma: for `|J| <= k`, averaging a product over `J`
over uniform `msg : Fin k → RMBlockMsg` factors into the product of single-block averages! -/
lemma mds_avg_prod_factor {n1 k : ℕ} {enc : (Fin k → RMBlockMsg) → (Fin n1 → RMBlockMsg)}
    (hmds : IsMDSProjection enc) {J : Finset (Fin n1)} (hJ : J.card ≤ k)
    (g : Fin n1 → RMBlockMsg → ℝ) :
    (∑ msg : Fin k → RMBlockMsg, ∏ j ∈ J, g j (enc msg j)) / (256 : ℝ) ^ k =
      ∏ j ∈ J, ((∑ c : RMBlockMsg, g j c) / 256) := by
  let proj : (Fin k → RMBlockMsg) → (J → RMBlockMsg) := fun msg j => enc msg j.1
  have hfiber : (∑ msg : Fin k → RMBlockMsg, ∏ j ∈ J, g j (enc msg j)) =
      ∑ y : J → RMBlockMsg,
        ((Finset.univ.filter (fun msg : Fin k → RMBlockMsg => proj msg = y)).card : ℝ) *
          (∏ j : J, g j.1 (y j)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hconst : ∀ msg ∈ Finset.univ.filter (fun msg : Fin k → RMBlockMsg => proj msg = y),
        (∏ j ∈ J, g j (enc msg j)) = ∏ j : J, g j.1 (y j) := by
      intro msg hmsg
      have hp : proj msg = y := (Finset.mem_filter.mp hmsg).2
      rw [← Finset.prod_coe_sort J (fun j => g j (enc msg j))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← congrFun hp j]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  have hcard : ∀ y : J → RMBlockMsg,
      (Finset.univ.filter (fun msg : Fin k → RMBlockMsg => proj msg = y)).card =
        256 ^ (k - J.card) := by
    intro y
    convert hmds J hJ y using 2
    ext msg
    simp [proj, funext_iff]
  simp_rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have hprod_sum : (∑ y : J → RMBlockMsg, ∏ j : J, g j.1 (y j)) =
      ∏ j : J, ∑ c : RMBlockMsg, g j.1 c :=
    (Fintype.prod_sum (fun (j : J) (c : RMBlockMsg) => g j.1 c)).symm
  rw [hprod_sum, Finset.prod_coe_sort J (fun j => ∑ c : RMBlockMsg, g j c)]
  have hpow : (256 : ℝ) ^ k = (256 : ℝ) ^ (k - J.card) * (256 : ℝ) ^ J.card := by
    rw [← pow_add, Nat.sub_add_cancel hJ]
  rw [hpow, mul_div_mul_left _ _ (by positivity)]
  rw [Finset.prod_div_distrib, Finset.prod_const]

/-- **Theorem 3.2(2) (Unconditional MDS Uniform-Message Tie-Breaking Theorem):**
For ANY odd `m`, ANY `delta + 1 <= k` (satisfied by HQC-128/192/256), ANY injective
deterministic tie-breaker `tieRank`, ANY MDS outer encoder `enc`, and ANY arbitrarily
correlated error distribution `w` on `e' ∈ F_2^n`, the average DFR over uniform messages
satisfies the exact `1/2`-tie bound! -/
theorem dfr_le_mds_unif_tie {n n1 k m : ℕ} (hm : Odd m) {delta : ℕ} (hdk : delta + 1 ≤ k)
    (blkSlice : Fin n1 → (Fin n → ZMod 2) → RMBlockVec m)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin k → RMBlockMsg) → (Fin n1 → RMBlockMsg)} (hmds : IsMDSProjection enc)
    (w : (Fin n → ZMod 2) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ msg : Fin k → RMBlockMsg, ∑ e : Fin n → ZMod 2,
        w e * if outerDecodeFail blkSlice delta tieRank (enc msg) e then 1 else 0) /
        (256 : ℝ) ^ k ≤
      ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
        ∑ e : Fin n → ZMod 2, w e * ∏ j ∈ J, fBlkVecHalf m (blkSlice j e) := by
  have h1 : (∑ msg : Fin k → RMBlockMsg, ∑ e : Fin n → ZMod 2,
      w e * if outerDecodeFail blkSlice delta tieRank (enc msg) e then 1 else 0) ≤
      ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
        ∑ e : Fin n → ZMod 2, w e *
          ∑ msg : Fin k → RMBlockMsg,
            ∏ j ∈ J, if blockMLFail m tieRank (enc msg j) (blkSlice j e) then (1 : ℝ) else 0 := by
    calc
      (∑ msg : Fin k → RMBlockMsg, ∑ e : Fin n → ZMod 2,
          w e * if outerDecodeFail blkSlice delta tieRank (enc msg) e then 1 else 0)
          ≤ ∑ msg : Fin k → RMBlockMsg, ∑ e : Fin n → ZMod 2, w e *
              ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
                ∏ j ∈ J, if blockMLFail m tieRank (enc msg j) (blkSlice j e) then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun msg _ => Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_left ?_ (hw e)
            exact indicator_card_ge_le_powersetCard
              (fun j : Fin n1 => blockMLFail m tieRank (enc msg j) (blkSlice j e)) (delta + 1)
      _ = ∑ e : Fin n → ZMod 2, ∑ msg : Fin k → RMBlockMsg,
            ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
              w e * ∏ j ∈ J, if blockMLFail m tieRank (enc msg j) (blkSlice j e) then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun msg _ =>
              Finset.mul_sum _ _ _
      _ = ∑ e : Fin n → ZMod 2,
            ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
              w e * ∑ msg : Fin k → RMBlockMsg,
                ∏ j ∈ J, if blockMLFail m tieRank (enc msg j) (blkSlice j e) then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ => (Finset.mul_sum _ _ _).symm
      _ = _ := Finset.sum_comm
  calc
    (∑ msg : Fin k → RMBlockMsg, ∑ e : Fin n → ZMod 2,
        w e * if outerDecodeFail blkSlice delta tieRank (enc msg) e then 1 else 0) /
        (256 : ℝ) ^ k
        ≤ (∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
            ∑ e : Fin n → ZMod 2, w e *
              ∑ msg : Fin k → RMBlockMsg,
                ∏ j ∈ J, if blockMLFail m tieRank (enc msg j) (blkSlice j e) then (1 : ℝ) else 0) /
            (256 : ℝ) ^ k :=
          div_le_div_of_nonneg_right h1 (by positivity)
    _ = ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
          ∑ e : Fin n → ZMod 2, w e *
            ((∑ msg : Fin k → RMBlockMsg,
                ∏ j ∈ J, if blockMLFail m tieRank (enc msg j) (blkSlice j e) then (1 : ℝ) else 0) /
              (256 : ℝ) ^ k) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun e _ => mul_div_assoc _ _ _
    _ = ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
          ∑ e : Fin n → ZMod 2, w e *
            ∏ j ∈ J, ((∑ c : RMBlockMsg,
              if blockMLFail m tieRank c (blkSlice j e) then (1 : ℝ) else 0) / 256) := by
          refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun e _ => ?_
          have hJle : J.card ≤ k := by
            rw [(Finset.mem_powersetCard.mp hJ).2]; exact hdk
          rw [mds_avg_prod_factor hmds hJle
            (fun j c => if blockMLFail m tieRank c (blkSlice j e) then (1 : ℝ) else 0)]
    _ ≤ ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
          ∑ e : Fin n → ZMod 2, w e * ∏ j ∈ J, fBlkVecHalf m (blkSlice j e) := by
          refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left ?_ (hw e)
          refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
          · refine div_nonneg (Finset.sum_nonneg fun _ _ => ?_) (by norm_num)
            split_ifs <;> norm_num
          · exact avg_blockMLFail_le_fBlkVecHalf hm hinj (blkSlice j e)

end HqcDfr
