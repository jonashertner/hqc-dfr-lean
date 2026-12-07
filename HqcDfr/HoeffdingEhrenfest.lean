module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import HqcDfr.CodeGeometry
public import HqcDfr.DyadLog
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HqcDfr.HoeffdingEhrenfest: Exact `S_n`-Symmetric Model & Theorems 4.2 + 4.3

Formalizes:
1. The exact `S_n`-symmetric correlated-weight model `Z = U_1 + ... + U_S + E` via exact
   finite uniform expectations (`unifSphereExp`, `snWalkExp`, `snWalkProb`), proving
   `S_n`-invariance, exact weight conditioning (`snWalkExp_eq_weight_decomp`), and exact
   Hypergeometric XOR step transition (`unifSphereExp_xor_weight`).
2. **Theorem 4.2 (`hypExp_convex_le_binomExp`):** Hoeffding (1963) Theorem 4 via an
   elementary finite-Jensen + partition-conditioning proof (zero measure theory!).
3. **Theorem 4.3 (`he_step_mgf_le`, `he_chain_tail_le`):** Tangent-exponential
   Hoeffding-Ehrenfest supermartingale induction + point-rounded pure-kernel dyadic
   certifier `certifyHeTail` with unconditional soundness `certifyHeTail_sound`.
-/

@[expose] public section

namespace HqcDfr

open scoped BigOperators

/-! ### Part 1: Uniform Weight Spheres & Exact `S_n`-Symmetric Correlated-Weight Model -/

/-- Binary vectors of length `n`. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- Support of a binary vector `v : Vec n` as a `Finset (Fin n)`. -/
def vecSupp {n : ℕ} (v : Vec n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Indicator vector of a subset `S ⊆ Fin n`. -/
def indVec {n : ℕ} (S : Finset (Fin n)) : Vec n :=
  fun i => if i ∈ S then 1 else 0

lemma vecSupp_card {n : ℕ} (v : Vec n) : (vecSupp v).card = hammingWeight v := rfl

lemma vecSupp_indVec {n : ℕ} (S : Finset (Fin n)) : vecSupp (indVec S) = S := by
  ext i
  rw [vecSupp, Finset.mem_filter]
  by_cases hi : i ∈ S <;> simp [indVec, hi]

lemma indVec_vecSupp {n : ℕ} (v : Vec n) : indVec (vecSupp v) = v := by
  funext i
  simp only [indVec, vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_cases (v i) with h | h <;> simp [h]

/-- Exact sphere of binary vectors of length `n` and Hamming weight `k`. -/
def weightSphere (n k : ℕ) : Finset (Vec n) :=
  Finset.univ.filter (fun v => hammingWeight v = k)

lemma weightSphere_card (n k : ℕ) : (weightSphere n k).card = Nat.choose n k := by
  have hbij : (weightSphere n k).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun v _ => vecSupp v) ?_ ?_ ?_
    · intro v hv
      simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
    · intro v₁ _ v₂ _ h
      rw [← indVec_vecSupp v₁, ← indVec_vecSupp v₂, h]
    · intro S hS
      refine ⟨indVec S, ?_, vecSupp_indVec S⟩
      rw [weightSphere, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← vecSupp_card, vecSupp_indVec]
      exact (Finset.mem_powersetCard.mp hS).2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact uniform expectation over `weightSphere n k`. -/
noncomputable def unifSphereExp (n k : ℕ) (f : Vec n → ℝ) : ℝ :=
  (∑ v ∈ weightSphere n k, f v) / (Nat.choose n k : ℝ)

lemma unifSphereExp_nonneg {n k : ℕ} {f : Vec n → ℝ} (hf : ∀ v, 0 ≤ f v) :
    0 ≤ unifSphereExp n k f :=
  div_nonneg (Finset.sum_nonneg fun v _ => hf v) (Nat.cast_nonneg _)

lemma unifSphereExp_mono {n k : ℕ} {f g : Vec n → ℝ} (hfg : ∀ v, f v ≤ g v) :
    unifSphereExp n k f ≤ unifSphereExp n k g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => hfg v) (Nat.cast_nonneg _)

lemma unifSphereExp_const {n k : ℕ} (hk : k ≤ n) (c : ℝ) :
    unifSphereExp n k (fun _ => c) = c := by
  unfold unifSphereExp
  rw [Finset.sum_const, weightSphere_card, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  exact mul_div_cancel_left₀ c hpos.ne'

lemma unifSphereExp_const_mul (n k : ℕ) (c : ℝ) (f : Vec n → ℝ) :
    unifSphereExp n k (fun v => c * f v) = c * unifSphereExp n k f := by
  unfold unifSphereExp
  rw [← Finset.mul_sum, mul_div_assoc]

lemma unifSphereExp_add (n k : ℕ) (f g : Vec n → ℝ) :
    unifSphereExp n k (fun v => f v + g v) = unifSphereExp n k f + unifSphereExp n k g := by
  unfold unifSphereExp
  rw [Finset.sum_add_distrib, add_div]

lemma unifSphereExp_sum {ι : Type*} (n k : ℕ) (s : Finset ι) (f : ι → Vec n → ℝ) :
    unifSphereExp n k (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, unifSphereExp n k (f i) := by
  unfold unifSphereExp
  rw [Finset.sum_comm, Finset.sum_div]

lemma hammingWeight_comp_perm {n : ℕ} (v : Vec n) (π : Equiv.Perm (Fin n)) :
    hammingWeight (v ∘ π) = hammingWeight v := by
  unfold hammingWeight
  refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h; exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

lemma unifSphereExp_perm_inv (n k : ℕ) (π : Equiv.Perm (Fin n)) (f : Vec n → ℝ) :
    unifSphereExp n k (fun v => f (v ∘ π)) = unifSphereExp n k f := by
  unfold unifSphereExp
  congr 1
  refine Finset.sum_bij (fun v _ => v ∘ π) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hammingWeight_comp_perm, hv]
  · intro v₁ _ v₂ _ h
    funext i
    have := congrFun h (π.symm i)
    simpa [Function.comp_apply] using this
  · intro w hw
    refine ⟨w ∘ π.symm, ?_, by funext i; simp⟩
    simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [hammingWeight_comp_perm, hw]

/-- Exact expectation of `f(E + U_1 + ... + U_s)` in the `S_n`-symmetric correlated-weight
model where `E ~ Unif(S_we)` and `U_1, ..., U_s ~ i.i.d. Unif(S_w)`. -/
noncomputable def snWalkExp (n w we : ℕ) : ℕ → (Vec n → ℝ) → ℝ
  | 0, f => unifSphereExp n we f
  | s + 1, f => snWalkExp n w we s (fun z => unifSphereExp n w (fun u => f (z + u)))

/-- Exact probability mass function of the `s`-step `S_n`-symmetric correlated-weight walk. -/
noncomputable def snWalkProb (n w we s : ℕ) (v : Vec n) : ℝ :=
  snWalkExp n w we s (fun z => if z = v then 1 else 0)

/-- Exact total-weight distribution `Pr[wt(Z_s) = T]` of the `S_n`-symmetric walk. -/
noncomputable def snWalkWeightProb (n w we s T : ℕ) : ℝ :=
  snWalkExp n w we s (fun z => if hammingWeight z = T then 1 else 0)

/-- Exact upper tail probability `Pr[wt(Z_s) >= T]` of the `S_n`-symmetric walk. -/
noncomputable def snWalkTailProb (n w we s T : ℕ) : ℝ :=
  snWalkExp n w we s (fun z => if T ≤ hammingWeight z then 1 else 0)

lemma snWalkExp_nonneg {n w we : ℕ} : ∀ (s : ℕ) {f : Vec n → ℝ}, (∀ v, 0 ≤ f v) →
    0 ≤ snWalkExp n w we s f
  | 0, _, hf => unifSphereExp_nonneg hf
  | s + 1, _, hf => snWalkExp_nonneg s (fun _ => unifSphereExp_nonneg fun _ => hf _)

lemma snWalkExp_mono {n w we : ℕ} : ∀ (s : ℕ) {f g : Vec n → ℝ}, (∀ v, f v ≤ g v) →
    snWalkExp n w we s f ≤ snWalkExp n w we s g
  | 0, _, _, hfg => unifSphereExp_mono hfg
  | s + 1, _, _, hfg => snWalkExp_mono s (fun _ => unifSphereExp_mono fun _ => hfg _)

lemma snWalkExp_const_mul {n w we : ℕ} : ∀ (s : ℕ) (c : ℝ) (f : Vec n → ℝ),
    snWalkExp n w we s (fun v => c * f v) = c * snWalkExp n w we s f
  | 0, c, f => unifSphereExp_const_mul n we c f
  | s + 1, c, f => by
    unfold snWalkExp
    have h : (fun z => unifSphereExp n w (fun u => c * f (z + u))) =
        fun z => c * unifSphereExp n w (fun u => f (z + u)) :=
      funext fun z => unifSphereExp_const_mul n w c (fun u => f (z + u))
    rw [h, snWalkExp_const_mul s]

lemma snWalkExp_sum {ι : Type*} {n w we : ℕ} : ∀ (s : ℕ) (t : Finset ι) (f : ι → Vec n → ℝ),
    snWalkExp n w we s (fun v => ∑ i ∈ t, f i v) = ∑ i ∈ t, snWalkExp n w we s (f i)
  | 0, t, f => unifSphereExp_sum n we t f
  | s + 1, t, f => by
    unfold snWalkExp
    have h : (fun z => unifSphereExp n w (fun u => ∑ i ∈ t, f i (z + u))) =
        fun z => ∑ i ∈ t, unifSphereExp n w (fun u => f i (z + u)) :=
      funext fun z => unifSphereExp_sum n w t (fun i u => f i (z + u))
    rw [h, snWalkExp_sum s]

lemma snWalkProb_nonneg (n w we s : ℕ) (v : Vec n) : 0 ≤ snWalkProb n w we s v :=
  snWalkExp_nonneg s (fun _ => by split_ifs <;> norm_num)

lemma snWalkExp_eq_sum_prob (n w we s : ℕ) (f : Vec n → ℝ) :
    snWalkExp n w we s f = ∑ v : Vec n, snWalkProb n w we s v * f v := by
  have hrep : f = fun z => ∑ v : Vec n, f v * (if z = v then (1 : ℝ) else 0) := by
    funext z
    rw [Finset.sum_eq_single z]
    · simp
    · intro v _ hvz; simp [Ne.symm hvz]
    · intro h; exact absurd (Finset.mem_univ z) h
  conv_lhs => rw [hrep]
  rw [snWalkExp_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [snWalkExp_const_mul, mul_comm]; rfl

lemma snWalkExp_perm_inv (n w we : ℕ) (π : Equiv.Perm (Fin n)) : ∀ (s : ℕ) (f : Vec n → ℝ),
    snWalkExp n w we s (fun v => f (v ∘ π)) = snWalkExp n w we s f
  | 0, f => unifSphereExp_perm_inv n we π f
  | s + 1, f => by
    unfold snWalkExp
    have h1 : (fun z : Vec n => unifSphereExp n w (fun u => f ((z + u) ∘ π))) =
        fun z : Vec n => unifSphereExp n w (fun u => f (z ∘ π + u)) := by
      funext z
      have hcomp : (fun u : Vec n => f ((z + u) ∘ π)) = fun u => f (z ∘ π + u ∘ π) := by
        funext u; congr 1
      rw [hcomp]
      exact unifSphereExp_perm_inv n w π (fun u => f (z ∘ π + u))
    rw [h1]
    exact snWalkExp_perm_inv n w we π s (fun z => unifSphereExp n w (fun u => f (z + u)))

/-- Orbit-stabilizer averaging: averaging `f(z ∘ π)` over `π ∈ S_n` yields `unifSphereExp n (wt z) f`. -/
lemma avg_perm_eq_unifSphereExp {n : ℕ} (z : Vec n) (f : Vec n → ℝ) :
    (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) / (Nat.factorial n : ℝ) =
      unifSphereExp n (hammingWeight z) f := by
  set T := hammingWeight z
  have hmaps : ∀ π : Equiv.Perm (Fin n), z ∘ π ∈ weightSphere n T := fun π => by
    simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and,
      hammingWeight_comp_perm, T]
  let stab : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => z ∘ σ = z)
  have hfiber_eq : ∀ v ∈ weightSphere n T,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => z ∘ π = v)).card = stab.card := by
    intro v hv
    have hv_wt : (vecSupp v).card = (vecSupp z).card := by
      simpa [weightSphere, vecSupp_card, T] using hv
    have hcompl_wt : (vecSupp v)ᶜ.card = (vecSupp z)ᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, hv_wt]
    let e1 : vecSupp v ≃ vecSupp z := Fintype.equivOfCardEq (by simp [hv_wt])
    let e2 : ↥((vecSupp v)ᶜ) ≃ ↥((vecSupp z)ᶜ) := Fintype.equivOfCardEq (by simp [hv_wt])
    let π0 : Equiv.Perm (Fin n) :=
      Equiv.ofBijective
        (fun i => if hi : i ∈ vecSupp v then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1)
        (by
          refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
          intro i j hij
          dsimp only at hij
          split_ifs at hij with hi hj hj
          · have : (⟨i, hi⟩ : vecSupp v) = ⟨j, hj⟩ := e1.injective (Subtype.ext hij)
            exact congrArg Subtype.val this
          · exfalso
            have hm1 : (e1 ⟨i, hi⟩).1 ∈ vecSupp z := (e1 ⟨i, hi⟩).2
            have hm2 : (e2 ⟨j, Finset.mem_compl.mpr hj⟩).1 ∈ (vecSupp z)ᶜ :=
              (e2 ⟨j, Finset.mem_compl.mpr hj⟩).2
            rw [hij] at hm1
            exact (Finset.mem_compl.mp hm2) hm1
          · exfalso
            have hm1 : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∈ (vecSupp z)ᶜ :=
              (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
            have hm2 : (e1 ⟨j, hj⟩).1 ∈ vecSupp z := (e1 ⟨j, hj⟩).2
            rw [hij] at hm1
            exact (Finset.mem_compl.mp hm1) hm2
          · have : (⟨i, Finset.mem_compl.mpr hi⟩ : ↥((vecSupp v)ᶜ)) =
                ⟨j, Finset.mem_compl.mpr hj⟩ := e2.injective (Subtype.ext hij)
            exact congrArg Subtype.val this)
    have hπ0 : z ∘ π0 = v := by
      funext i
      change z (if hi : i ∈ vecSupp v then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1) = v i
      split_ifs with hi
      · have hz1 : z (e1 ⟨i, hi⟩).1 ≠ 0 := (Finset.mem_filter.mp (e1 ⟨i, hi⟩).2).2
        have hv1 : v i ≠ 0 := (Finset.mem_filter.mp hi).2
        rcases zmod2_cases (z (e1 ⟨i, hi⟩).1) with h1 | h1 <;>
          rcases zmod2_cases (v i) with h2 | h2 <;> simp_all
      · have hz0 : ¬ z (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ≠ 0 := by
          have := Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
          simpa [vecSupp] using this
        have hv0 : ¬ v i ≠ 0 := by simpa [vecSupp] using hi
        push Not at hz0 hv0
        rw [hz0, hv0]
    refine Finset.card_bij (fun π _ => π * π0⁻¹) ?_ ?_ ?_
    · intro π hπ
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      funext i
      have h1 : z (π (π0.symm i)) = v (π0.symm i) := congrFun hπ (π0.symm i)
      have h2 : z (π0 (π0.symm i)) = v (π0.symm i) := congrFun hπ0 (π0.symm i)
      simpa [Equiv.Perm.mul_apply, Function.comp_apply] using h1.trans h2.symm
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * π0, ?_, by simp⟩
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext i
      have h1 : z (σ (π0 i)) = z (π0 i) := congrFun hσ (π0 i)
      have h2 : z (π0 i) = v i := congrFun hπ0 i
      simpa [Equiv.Perm.mul_apply, Function.comp_apply] using h1.trans h2
  have hsum_perm : (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) =
      (stab.card : ℝ) * ∑ v ∈ weightSphere n T, f v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) => z ∘ π)
      (fun π _ => hmaps π)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => z ∘ π = v),
        f (z ∘ π) = f v := fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber_eq v hv]
  have hcard_eq : (Nat.factorial n : ℝ) = (stab.card : ℝ) * (Nat.choose n T : ℝ) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) => z ∘ π)
      (s := Finset.univ) (t := weightSphere n T) (fun π _ => hmaps π) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin] at h1
    rw [Finset.sum_congr rfl (fun v hv => hfiber_eq v hv), Finset.sum_const, smul_eq_mul,
      weightSphere_card, mul_comm] at h1
    exact_mod_cast h1.symm
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hstab_ne : (stab.card : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hcard_eq; linarith
  rw [hsum_perm, hcard_eq, mul_div_mul_left _ _ hstab_ne]
  rfl

/-- **Exact Weight Conditioning Theorem for `S_n`-Symmetric Walk:**
Conditioned on `wt(Z_s) = T`, `Z_s` is EXACTLY uniform on `weightSphere n T`! -/
theorem snWalkExp_eq_weight_decomp (n w we s : ℕ) (f : Vec n → ℝ) :
    snWalkExp n w we s f =
      ∑ T ∈ Finset.range (n + 1), snWalkWeightProb n w we s T * unifSphereExp n T f := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have havg : snWalkExp n w we s f =
      snWalkExp n w we s (fun z => (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) / (Nat.factorial n : ℝ)) := by
    have h1 : (∑ π : Equiv.Perm (Fin n), snWalkExp n w we s (fun z => f (z ∘ π))) =
        (Nat.factorial n : ℝ) * snWalkExp n w we s f := by
      simp_rw [snWalkExp_perm_inv]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_div_cancel_left₀ (snWalkExp n w we s f) hfac_pos.ne', ← h1, ← snWalkExp_sum]
    have hdiv : (fun z => (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) / (Nat.factorial n : ℝ)) =
        fun z => (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f (z ∘ π) := by
      funext z; ring
    rw [hdiv, snWalkExp_const_mul, div_eq_inv_mul]
  rw [havg]
  have hstep : (fun z : Vec n => (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) / (Nat.factorial n : ℝ)) =
      fun z : Vec n => ∑ T ∈ Finset.range (n + 1),
        unifSphereExp n T f * (if hammingWeight z = T then (1 : ℝ) else 0) := by
    funext z
    rw [avg_perm_eq_unifSphereExp]
    have hwt_lt : hammingWeight z < n + 1 := by
      have : hammingWeight z ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      simpa using Nat.lt_succ_of_le this
    rw [Finset.sum_eq_single (hammingWeight z)]
    · simp
    · intro T _ hT; simp [Ne.symm hT]
    · intro h; exact absurd (Finset.mem_range.mpr hwt_lt) h
  rw [hstep, snWalkExp_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [snWalkExp_const_mul, mul_comm]; rfl

/-! ### Part 2: Exact Hypergeometric Distribution & XOR Transition -/

/-- Exact Hypergeometric expectation `E[g(Hyp(n, k, w))]`. -/
noncomputable def hypExp (n k w : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (w + 1),
    ((Nat.choose k j * Nat.choose (n - k) (w - j) : ℕ) : ℝ) * g j) / (Nat.choose n w : ℝ)

/-- Exact Binomial PMF `C(w, j) * p^j * (1 - p)^(w - j)`. -/
noncomputable def binomPMF (w : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose w j : ℝ) * p ^ j * (1 - p) ^ (w - j)

/-- Exact Binomial expectation `E[g(Bin(w, p))]`. -/
noncomputable def binomExp (w : ℕ) (p : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (w + 1), binomPMF w p j * g j

lemma card_sphere_restrictedWeight {n k w j : ℕ} {z : Vec n} (hz : hammingWeight z = k)
    (hj : j ≤ w) :
    ((weightSphere n w).filter (fun u => restrictedWeight z u = j)).card =
      Nat.choose k j * Nat.choose (n - k) (w - j) := by
  have hbij : ((weightSphere n w).filter (fun u => restrictedWeight z u = j)).card =
      ((Finset.powersetCard j (vecSupp z)) ×ˢ (Finset.powersetCard (w - j) (vecSupp z)ᶜ)).card := by
    refine Finset.card_bij (fun u _ => (vecSupp u ∩ vecSupp z, vecSupp u \ vecSupp z)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, weightSphere, Finset.mem_univ, true_and] at hu
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      have hinter : (vecSupp u ∩ vecSupp z).card = j := by
        have : vecSupp u ∩ vecSupp z = Finset.univ.filter (fun i => z i ≠ 0 ∧ u i ≠ 0) := by
          ext i; simp only [Finset.mem_inter, vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [this]; exact hu.2
      have hsdiff : (vecSupp u \ vecSupp z).card = w - j := by
        have hadd := Finset.card_sdiff_add_card_inter (vecSupp u) (vecSupp z)
        have hwu : (vecSupp u).card = w := hu.1
        omega
      refine ⟨⟨Finset.inter_subset_right, hinter⟩, ⟨?_, hsdiff⟩⟩
      intro i hi; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    · intro u₁ _ u₂ _ h
      simp only [Prod.mk.injEq] at h
      have hsupp : vecSupp u₁ = vecSupp u₂ := by
        rw [← Finset.sdiff_union_inter (vecSupp u₁) (vecSupp z),
          ← Finset.sdiff_union_inter (vecSupp u₂) (vecSupp z), h.1, h.2]
      rw [← indVec_vecSupp u₁, ← indVec_vecSupp u₂, hsupp]
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      obtain ⟨⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩ := hAB
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hiA hiB; exact (Finset.mem_compl.mp (hBsub hiB)) (hAsub hiA)
      refine ⟨indVec (A ∪ B), ?_, ?_⟩
      · simp only [Finset.mem_filter, weightSphere, Finset.mem_univ, true_and]
        constructor
        · rw [← vecSupp_card, vecSupp_indVec, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
          omega
        · have hinter : Finset.univ.filter (fun i => z i ≠ 0 ∧ indVec (A ∪ B) i ≠ 0) = A := by
            ext i
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, indVec]
            constructor
            · rintro ⟨hzi, hABi⟩
              have hmem : i ∈ A ∪ B := by by_contra hc; simp [hc] at hABi
              rcases Finset.mem_union.mp hmem with hiA | hiB
              · exact hiA
              · exfalso
                have hiz : i ∈ vecSupp z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
                exact (Finset.mem_compl.mp (hBsub hiB)) hiz
            · intro hiA
              exact ⟨(Finset.mem_filter.mp (hAsub hiA)).2, by simp [Finset.mem_union_left B hiA]⟩
          unfold restrictedWeight; rw [hinter, hAcard]
      · rw [vecSupp_indVec]
        ext i <;> simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        · constructor
          · rintro ⟨hiA | hiB, hiz⟩
            · exact hiA
            · exact absurd hiz (Finset.mem_compl.mp (hBsub hiB))
          · intro hiA; exact ⟨Or.inl hiA, hAsub hiA⟩
        · constructor
          · rintro ⟨hiA | hiB, hniz⟩
            · exact absurd (hAsub hiA) hniz
            · exact hiB
          · intro hiB; exact ⟨Or.inr hiB, Finset.mem_compl.mp (hBsub hiB)⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    vecSupp_card, hz, Finset.card_compl, vecSupp_card, hz, Fintype.card_fin]

/-- Exact Hypergeometric XOR step identity: for fixed `z` of weight `k`,
`E_{u ~ Unif(S_w)}[φ(wt(z + u))] = E_{K ~ Hyp(n, k, w)}[φ(k + w - 2*K)]`. -/
theorem unifSphereExp_xor_weight {n k w : ℕ} {z : Vec n} (hz : hammingWeight z = k)
    (φ : ℕ → ℝ) :
    unifSphereExp n w (fun u => φ (hammingWeight (z + u))) =
      hypExp n k w (fun j => φ (k + w - 2 * j)) := by
  unfold unifSphereExp hypExp
  congr 1
  have hmaps : ∀ u ∈ weightSphere n w, restrictedWeight z u ∈ Finset.range (w + 1) := by
    intro u hu
    have hwu : hammingWeight u = w := (Finset.mem_filter.mp hu).2
    have hle : restrictedWeight z u ≤ hammingWeight u :=
      Finset.card_le_card (fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => restrictedWeight z u) hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hconst : ∀ u ∈ (weightSphere n w).filter (fun u => restrictedWeight z u = j),
      φ (hammingWeight (z + u)) = φ (k + w - 2 * j) := by
    intro u hu
    have hu1 := Finset.mem_filter.mp hu
    have hwu : hammingWeight u = w := (Finset.mem_filter.mp hu1.1).2
    have heq := hammingWeight_add_eq z u
    rw [hz, hwu, hu1.2] at heq
    congr 1; omega
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast card_sphere_restrictedWeight hz hj_le

/-! ### Part 3: Theorem 4.2 (Hoeffding 1963 Finite-Jensen Domination) -/

private lemma binomExp_eq_avg_tuples {n k w : ℕ} (hn : 0 < n) (hk : k ≤ n) (g : ℕ → ℝ) :
    binomExp w ((k : ℝ) / (n : ℝ)) g =
      (∑ f : Fin w → Fin n, g (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card) /
        (n : ℝ) ^ w := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1sub : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hk]; field_simp [hnR.ne']
  have hmaps : ∀ f : Fin w → Fin n,
      (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card ∈ Finset.range (w + 1) := by
    intro f
    have hle : (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card ≤ w := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun r : Fin w => (f r).1 < k))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin w → Fin n =>
    (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card) (fun f _ => hmaps f)]
  unfold binomExp binomPMF
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin w → Fin n =>
      (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card = j),
      g (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card = g j := fun f hf => by
    rw [(Finset.mem_filter.mp hf).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Count tuples f : Fin w → Fin n with exactly j indices r having (f r).1 < k
  have hcard : (Finset.univ.filter (fun f : Fin w → Fin n =>
      (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card = j)).card =
      Nat.choose w j * k ^ j * (n - k) ^ (w - j) := by
    let Smap : (Fin w → Fin n) → Finset (Fin w) := fun f =>
      Finset.univ.filter (fun r => (f r).1 < k)
    have hm2 : ∀ f ∈ Finset.univ.filter (fun f : Fin w → Fin n => (Smap f).card = j),
        Smap f ∈ Finset.powersetCard j (Finset.univ : Finset (Fin w)) := by
      intro f hf
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
    have hsum := Finset.card_eq_sum_card_fiberwise hm2
    rw [hsum]
    have hfib : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin w)),
        ((Finset.univ.filter (fun f : Fin w → Fin n => (Smap f).card = j)).filter
          (fun f => Smap f = S)).card = k ^ j * (n - k) ^ (w - j) := by
      intro S hS
      have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
      have hfilt : (Finset.univ.filter (fun f : Fin w → Fin n => (Smap f).card = j)).filter
          (fun f => Smap f = S) = Finset.univ.filter (fun f : Fin w → Fin n => Smap f = S) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h, hScard], h⟩⟩
      rw [hfilt]
      let A : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.1 < k)
      have hAcard : A.card = k := by
        refine (Finset.card_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
        · intro x₁ _ x₂ _ h
          exact Fin.ext (Fin.mk.inj h)
        · intro y _
          refine ⟨⟨y.1, lt_of_lt_of_le y.2 hk⟩, ?_, by ext; rfl⟩
          simp [y.2]
      have hAc_card : Aᶜ.card = n - k := by
        rw [Finset.card_compl, hAcard, Fintype.card_fin]
      have hbij : (Finset.univ.filter (fun f : Fin w → Fin n => Smap f = S)).card =
          Fintype.card ((S → A) × (↥(Sᶜ) → ↥(Aᶜ))) := by
        refine Finset.card_bij
          (fun f hf => (fun r : S => ⟨f r.1, by
            have hS' : Smap f = S := (Finset.mem_filter.mp hf).2
            have hr : r.1 ∈ Smap f := by rw [hS']; exact r.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩⟩,
            fun r : ↥(Sᶜ) => ⟨f r.1, by
              have hS' : Smap f = S := (Finset.mem_filter.mp hf).2
              have hr : r.1 ∉ Smap f := by rw [hS']; exact Finset.mem_compl.mp r.2
              exact Finset.mem_compl.mpr (by simpa [A, Smap] using hr)⟩))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro f₁ _ f₂ _ h
          simp only [Prod.mk.injEq] at h
          funext r
          by_cases hr : r ∈ S
          · exact congrArg Subtype.val (congrFun h.1 ⟨r, hr⟩)
          · exact congrArg Subtype.val (congrFun h.2 ⟨r, Finset.mem_compl.mpr hr⟩)
        · rintro ⟨g1, g2⟩ _
          refine ⟨fun r => if hr : r ∈ S then (g1 ⟨r, hr⟩).1 else (g2 ⟨r, Finset.mem_compl.mpr hr⟩).1,
            ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ext r; simp only [Smap, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hr
            · simp only [hr, iff_true]; exact (Finset.mem_filter.mp (g1 ⟨r, hr⟩).2).2
            · simp only [hr, iff_false]
              have := Finset.mem_compl.mp (g2 ⟨r, Finset.mem_compl.mpr hr⟩).2
              simpa [A] using this
          · ext ⟨r, hr⟩ <;> simp [hr, Finset.mem_compl.mp]
      rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hAcard, hAc_card,
        Finset.card_compl, Fintype.card_fin, hScard]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  rw [hcard, h1sub]
  push_cast
  have hpow : (n : ℝ) ^ w = (n : ℝ) ^ j * (n : ℝ) ^ (w - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj_le]
  rw [div_pow, div_pow, hpow]
  field_simp [hnR.ne']

private lemma hypExp_eq_avg_embeddings {n k w : ℕ} (hk : k ≤ n) (g : ℕ → ℝ) :
    hypExp n k w g =
      (∑ f : Fin w ↪ Fin n, g (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card) /
        (Nat.descFactorial n w : ℝ) := by
  let z0 : Vec n := fun i => if i.1 < k then 1 else 0
  have hz0 : hammingWeight z0 = k := by
    unfold hammingWeight z0
    refine (Finset.card_bij (fun i hi => (⟨i.1, by
      have h1 := (Finset.mem_filter.mp hi).2; by_contra hc; simp [hc] at h1⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro y _
      refine ⟨⟨y.1, lt_of_lt_of_le y.2 hk⟩, ?_, by ext; rfl⟩
      simp [y.2]
  have hhyp : hypExp n k w g = unifSphereExp n w (fun u => g (restrictedWeight z0 u)) := by
    unfold unifSphereExp hypExp
    congr 1
    have hmaps : ∀ u ∈ weightSphere n w, restrictedWeight z0 u ∈ Finset.range (w + 1) := by
      intro u hu
      have hwu : hammingWeight u = w := (Finset.mem_filter.mp hu).2
      have hle : restrictedWeight z0 u ≤ hammingWeight u :=
        Finset.card_le_card (fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => restrictedWeight z0 u) hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hconst : ∀ u ∈ (weightSphere n w).filter (fun u => restrictedWeight z0 u = j),
        g (restrictedWeight z0 u) = g j := fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (card_sphere_restrictedWeight hz0 hj_le).symm
  rw [hhyp]
  unfold unifSphereExp
  -- Map each embedding f : Fin w ↪ Fin n to indVec (univ.image f) ∈ weightSphere n w (fiber size w!)
  let toVec : (Fin w ↪ Fin n) → Vec n := fun f => indVec (Finset.univ.image f)
  have hmaps : ∀ f : Fin w ↪ Fin n, toVec f ∈ weightSphere n w := by
    intro f
    rw [weightSphere, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← vecSupp_card]
    dsimp only [toVec]
    rw [vecSupp_indVec, Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hrest_eq : ∀ f : Fin w ↪ Fin n,
      (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card = restrictedWeight z0 (toVec f) := by
    intro f
    refine Finset.card_bij (fun r _ => f r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨by simp [z0, hr], ?_⟩
      have hmem : f r ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ r)
      simp [toVec, indVec, hmem]
    · intro r₁ _ r₂ _ h; exact f.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hmem : x ∈ Finset.univ.image f := by
        by_contra hc; simp [toVec, indVec, hc] at hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hmem
      refine ⟨r, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hlt; simp [z0, hlt] at hx
  have hfib_card : ∀ u ∈ weightSphere n w,
      (Finset.univ.filter (fun f : Fin w ↪ Fin n => toVec f = u)).card = Nat.factorial w := by
    intro u hu
    have hwu : (vecSupp u).card = w := (Finset.mem_filter.mp hu).2
    have hbij : (Finset.univ.filter (fun f : Fin w ↪ Fin n => toVec f = u)).card =
        Fintype.card (Fin w ≃ vecSupp u) := by
      refine Finset.card_bij
        (fun f hf => Equiv.ofBijective
          (fun r : Fin w => ⟨f r, by
            have htf : toVec f = u := (Finset.mem_filter.mp hf).2
            rw [← htf]
            change f r ∈ vecSupp (indVec (Finset.univ.image f))
            rw [vecSupp_indVec]
            exact Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun r₁ r₂ h => f.injective (congrArg Subtype.val h), by
              rw [Fintype.card_fin, Fintype.card_coe, hwu]⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro f₁ _ f₂ _ h
        ext r
        have h1 : f₁ r = f₂ r := congrArg Subtype.val (Equiv.congr_fun h r)
        exact congrArg Fin.val h1
      · intro e _
        refine ⟨⟨fun r => (e r).1, fun r₁ r₂ h => e.injective (Subtype.ext h)⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsupp_eq : Finset.univ.image (fun r => (e r).1) = vecSupp u := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨r, rfl⟩; exact (e r).2
            · intro hx; exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
          change indVec (Finset.univ.image (fun r => (e r).1)) = u
          rw [hsupp_eq, indVec_vecSupp]
        · ext r; rfl
    have heq_card : Fintype.card (Fin w ≃ vecSupp u) = Nat.factorial w := by
      have e_id : Fin w ≃ vecSupp u := Fintype.equivOfCardEq (by simp [hwu])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin w)) e_id.symm),
        Fintype.card_perm, Fintype.card_fin]
    rw [hbij, heq_card]
  have hsum_emb : (∑ f : Fin w ↪ Fin n, g (Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card) =
      (Nat.factorial w : ℝ) * ∑ u ∈ weightSphere n w, g (restrictedWeight z0 u) := by
    simp_rw [hrest_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := toVec) (fun f _ => hmaps f), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin w ↪ Fin n => toVec f = u),
        g (restrictedWeight z0 (toVec f)) = g (restrictedWeight z0 u) := fun f hf => by
      rw [(Finset.mem_filter.mp hf).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card u hu]
  have hdesc : (Nat.descFactorial n w : ℝ) = (Nat.factorial w : ℝ) * (Nat.choose n w : ℝ) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n w
    exact_mod_cast h1
  rw [hsum_emb, hdesc, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w))]

private lemma embedding_prefix_avg {n s w : ℕ} (hs : s ≤ w) (hw : w ≤ n)
    (F : (Fin s ↪ Fin n) → ℝ) :
    (∑ g : Fin s ↪ Fin n, F g) / (Nat.descFactorial n s : ℝ) =
      (∑ h : Fin w ↪ Fin n, F (Function.Embedding.trans (Fin.castLEEmb hs) h)) /
        (Nat.descFactorial n w : ℝ) := by
  let restr : (Fin w ↪ Fin n) → (Fin s ↪ Fin n) :=
    fun h => Function.Embedding.trans (Fin.castLEEmb hs) h
  have hfib : ∀ g : Fin s ↪ Fin n,
      (Finset.univ.filter (fun h : Fin w ↪ Fin n => restr h = g)).card =
        Nat.descFactorial (n - s) (w - s) := by
    intro g
    let S : Finset (Fin n) := Finset.univ.image g
    have hScard : S.card = s := by
      rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
    have hSc_card : (Sᶜ : Finset (Fin n)).card = n - s := by
      rw [Finset.card_compl, hScard, Fintype.card_fin]
    have hbij : (Finset.univ.filter (fun h : Fin w ↪ Fin n => restr h = g)).card =
        Fintype.card (Fin (w - s) ↪ ↥(Sᶜ)) := by
      refine Finset.card_bij
        (fun h hh => ⟨fun i : Fin (w - s) => ⟨h ⟨s + i.1, by omega⟩, by
          have hr : restr h = g := (Finset.mem_filter.mp hh).2
          refine Finset.mem_compl.mpr ?_
          intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          have h1 : h ⟨j.1, lt_of_lt_of_le j.2 hs⟩ = g j := congrArg (fun e => e j) hr
          have heq : (⟨j.1, lt_of_lt_of_le j.2 hs⟩ : Fin w) = ⟨s + i.1, by omega⟩ :=
            h.injective (h1.trans hj)
          have hval : j.1 = s + i.1 := congrArg Fin.val heq
          have hjlt : j.1 < s := j.2
          omega⟩, fun i₁ i₂ heq => by
            have hinj := h.injective (congrArg Subtype.val heq)
            have hv : s + i₁.1 = s + i₂.1 := congrArg Fin.val hinj
            exact Fin.ext (by omega)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro h₁ hh₁ h₂ hh₂ heq
        have hr₁ : restr h₁ = g := (Finset.mem_filter.mp hh₁).2
        have hr₂ : restr h₂ = g := (Finset.mem_filter.mp hh₂).2
        ext r
        by_cases hrs : r.1 < s
        · have a : h₁ ⟨r.1, lt_of_lt_of_le hrs hs⟩ = g ⟨r.1, hrs⟩ :=
            congrArg (fun e => e ⟨r.1, hrs⟩) hr₁
          have b : h₂ ⟨r.1, lt_of_lt_of_le hrs hs⟩ = g ⟨r.1, hrs⟩ :=
            congrArg (fun e => e ⟨r.1, hrs⟩) hr₂
          exact congrArg Fin.val (a.trans b.symm)
        · have hrlt : r.1 < w := r.2
          have hi : r.1 - s < w - s := by omega
          have hsub : h₁ ⟨s + (r.1 - s), by omega⟩ = h₂ ⟨s + (r.1 - s), by omega⟩ :=
            congrArg (fun (e : Fin (w - s) ↪ ↥(Sᶜ)) => (e ⟨r.1 - s, hi⟩).1) heq
          have hr_eq : (⟨s + (r.1 - s), by omega⟩ : Fin w) = r :=
            Fin.ext (show s + (r.1 - s) = r.1 by omega)
          rw [hr_eq] at hsub
          exact congrArg Fin.val hsub
      · intro tail _
        refine ⟨⟨fun r => if hr : r.1 < s then g ⟨r.1, hr⟩ else (tail ⟨r.1 - s, by omega⟩).1,
          by
            intro r₁ r₂ heq
            dsimp only at heq
            split_ifs at heq with h1 h2 h2
            · exact Fin.ext (Fin.mk.inj (g.injective heq))
            · exfalso
              have hm : g ⟨r₁.1, h1⟩ ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ _)
              rw [heq] at hm
              exact (Finset.mem_compl.mp (tail ⟨r₂.1 - s, by omega⟩).2) hm
            · exfalso
              have hm : g ⟨r₂.1, h2⟩ ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ _)
              rw [← heq] at hm
              exact (Finset.mem_compl.mp (tail ⟨r₁.1 - s, by omega⟩).2) hm
            · have hv : r₁.1 - s = r₂.1 - s := congrArg Fin.val (tail.injective (Subtype.ext heq))
              exact Fin.ext (by omega)⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext j
          have hj : j.1 < s := j.2
          change (if hr : j.1 < s then g ⟨j.1, hr⟩ else _).1 = (g j).1
          simp only [hj, ↓reduceDIte]
        · ext i
          have hns : ¬ s + i.1 < s := by omega
          change (if hr : s + i.1 < s then _ else (tail ⟨s + i.1 - s, _⟩).1).1 = (tail i).1.1
          simp only [hns, ↓reduceDIte]
          have hi_eq : (⟨s + i.1 - s, by omega⟩ : Fin (w - s)) = i :=
            Fin.ext (show s + i.1 - s = i.1 by omega)
          rw [hi_eq]
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, hSc_card, Fintype.card_fin]
  have hsum : (∑ h : Fin w ↪ Fin n, F (restr h)) =
      (Nat.descFactorial (n - s) (w - s) : ℝ) * ∑ g : Fin s ↪ Fin n, F g := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := restr) (fun _ _ => Finset.mem_univ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hconst : ∀ h ∈ Finset.univ.filter (fun h : Fin w ↪ Fin n => restr h = g),
        F (restr h) = F g := fun h hh => by rw [(Finset.mem_filter.mp hh).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib g]
  have hdesc_add : ∀ a b : ℕ, Nat.descFactorial n (a + b) =
      Nat.descFactorial n a * Nat.descFactorial (n - a) b := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
        show n - a - b = n - (a + b) by omega]
      ring
  have hdesc_mul : Nat.descFactorial n w =
      Nat.descFactorial (n - s) (w - s) * Nat.descFactorial n s := by
    have h1 := hdesc_add s (w - s)
    rw [Nat.add_sub_cancel' hs, mul_comm] at h1
    exact h1
  have hpos : 0 < Nat.descFactorial (n - s) (w - s) :=
    Nat.descFactorial_pos.mpr (by omega)
  have hdescR : (Nat.descFactorial n w : ℝ) =
      (Nat.descFactorial (n - s) (w - s) : ℝ) * (Nat.descFactorial n s : ℝ) := by
    exact_mod_cast hdesc_mul
  rw [hsum, hdescR, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hpos.ne')]

private lemma jensen_weighted_embedding {n s w : ℕ} (hs : s ≤ w) (hw : w ≤ n)
    (a : Fin n → ℝ) (m : Fin s → ℕ) (hm_sum : ∑ i : Fin s, m i = w)
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ) :
    (∑ h : Fin w ↪ Fin n, φ (∑ r : Fin w, a (h r))) / (Nat.descFactorial n w : ℝ) ≤
      (∑ g : Fin s ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (g i))) / (Nat.descFactorial n s : ℝ) := by
  by_cases hw0 : w = 0
  · subst hw0
    have hs0 : s = 0 := Nat.le_zero.mp hs
    subst hs0
    simp
  · rw [embedding_prefix_avg hs hw (fun g => φ (∑ i : Fin s, (m i : ℝ) * a (g i)))]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hfac_pos : (0 : ℝ) < (Nat.factorial w : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
    have hperm_inv : ∀ σ : Equiv.Perm (Fin w),
        (∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (h (σ (Fin.castLE hs i))))) =
          ∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (h (Fin.castLE hs i))) := by
      intro σ
      let eσ : (Fin w ↪ Fin n) ≃ (Fin w ↪ Fin n) :=
        { toFun := fun h => Function.Embedding.trans σ.toEmbedding h
          invFun := fun h => Function.Embedding.trans σ.symm.toEmbedding h
          left_inv := fun h => by ext r; simp
          right_inv := fun h => by ext r; simp }
      exact Equiv.sum_comp eσ (fun h => φ (∑ i : Fin s, (m i : ℝ) * a (h (Fin.castLE hs i))))
    have hrhs : (∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (h (Fin.castLE hs i)))) =
        ∑ h : Fin w ↪ Fin n,
          (∑ σ : Equiv.Perm (Fin w),
            (Nat.factorial w : ℝ)⁻¹ * φ (∑ i : Fin s, (m i : ℝ) * a (h (σ (Fin.castLE hs i))))) := by
      have h1 : (∑ σ : Equiv.Perm (Fin w),
          ∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (h (σ (Fin.castLE hs i))))) =
          (Nat.factorial w : ℝ) *
            ∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (h (Fin.castLE hs i))) := by
        simp_rw [hperm_inv]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      calc
        ∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (h (Fin.castLE hs i)))
            = (Nat.factorial w : ℝ)⁻¹ * ((Nat.factorial w : ℝ) *
                ∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (h (Fin.castLE hs i)))) :=
              (inv_mul_cancel_left₀ hfac_pos.ne' _).symm
        _ = (Nat.factorial w : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin w),
              ∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (h (σ (Fin.castLE hs i)))) := by
              rw [← h1]
        _ = ∑ h : Fin w ↪ Fin n, ∑ σ : Equiv.Perm (Fin w),
              (Nat.factorial w : ℝ)⁻¹ * φ (∑ i : Fin s, (m i : ℝ) * a (h (σ (Fin.castLE hs i)))) := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => Finset.mul_sum _ _ _
    have htrans_eq : (∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (((Fin.castLEEmb hs).trans h) i))) =
        ∑ h : Fin w ↪ Fin n, φ (∑ i : Fin s, (m i : ℝ) * a (h (Fin.castLE hs i))) := rfl
    rw [htrans_eq, hrhs]
    refine Finset.sum_le_sum fun h _ => ?_
    have hsum_w : (∑ _σ : Equiv.Perm (Fin w), (Nat.factorial w : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hfac_pos.ne']
    have hmean : (∑ σ : Equiv.Perm (Fin w),
        (Nat.factorial w : ℝ)⁻¹ • (∑ i : Fin s, (m i : ℝ) * a (h (σ (Fin.castLE hs i))))) =
        ∑ r : Fin w, a (h r) := by
      simp_rw [smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ i : Fin s,
          (∑ σ : Equiv.Perm (Fin w), (m i : ℝ) * a (h (σ (Fin.castLE hs i)))) =
            (m i : ℝ) * ((Nat.factorial (w - 1) : ℝ) * ∑ r : Fin w, a (h r)) := by
        intro i
        rw [← Finset.mul_sum]
        congr 1
        let r0 : Fin w := Fin.castLE hs i
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin w) => σ r0)
          (fun _ _ => Finset.mem_univ _)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin w) => σ r0 = r),
            a (h (σ r0)) = a (h r) := fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        -- Card of {σ : Perm (Fin w) | σ r0 = r} equals (w - 1)!
        have hfib_card : (Finset.univ.filter (fun σ : Equiv.Perm (Fin w) => σ r0 = r)).card =
            Nat.factorial (w - 1) := by
          have hbij : (Finset.univ.filter (fun σ : Equiv.Perm (Fin w) => σ r0 = r)).card =
              (Finset.univ.filter (fun σ : Equiv.Perm (Fin w) => σ r0 = r0)).card := by
            let τ := Equiv.swap r0 r
            refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
            · intro σ hσ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              simp [τ, Equiv.Perm.mul_apply, hσ]
            · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
            · intro σ hσ
              refine ⟨τ * σ, ?_, by simp [τ]⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              simp [τ, Equiv.Perm.mul_apply, hσ]
          rw [hbij]
          have hbij2 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin w) => σ r0 = r0)).card =
              Fintype.card (Equiv.Perm {x : Fin w // x ≠ r0}) := by
            refine Finset.card_bij
              (fun σ hσ =>
                { toFun := fun x => ⟨σ x.1, fun heq => x.2 (σ.injective (heq.trans (Finset.mem_filter.mp hσ).2.symm))⟩
                  invFun := fun x => ⟨σ.symm x.1, fun heq => x.2 (by
                    have := congrArg σ heq
                    simpa [(Finset.mem_filter.mp hσ).2] using this)⟩
                  left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
                  right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) })
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro σ₁ hσ₁ σ₂ hσ₂ h
              ext x
              by_cases hx : x = r0
              · rw [hx, (Finset.mem_filter.mp hσ₁).2, (Finset.mem_filter.mp hσ₂).2]
              · have h1 : σ₁ x = σ₂ x := congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)
                exact congrArg Fin.val h1
            · intro e _
              refine ⟨{ toFun := fun x => if hx : x = r0 then r0 else (e ⟨x, hx⟩).1
                        invFun := fun x => if hx : x = r0 then r0 else (e.symm ⟨x, hx⟩).1
                        left_inv := fun x => by
                          dsimp only
                          by_cases h1 : x = r0
                          · simp [h1]
                          · simp only [h1, ↓reduceDIte]
                            have hne : (e ⟨x, h1⟩).1 ≠ r0 := (e ⟨x, h1⟩).2
                            simp only [hne, ↓reduceDIte]
                            exact congrArg Subtype.val (e.symm_apply_apply ⟨x, h1⟩)
                        right_inv := fun x => by
                          dsimp only
                          by_cases h1 : x = r0
                          · simp [h1]
                          · simp only [h1, ↓reduceDIte]
                            have hne : (e.symm ⟨x, h1⟩).1 ≠ r0 := (e.symm ⟨x, h1⟩).2
                            simp only [hne, ↓reduceDIte]
                            exact congrArg Subtype.val (e.apply_symm_apply ⟨x, h1⟩) },
                by simp, by ext x; simp [x.2]⟩
          rw [hbij2, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_unique]
        exact_mod_cast hfib_card
      simp_rw [hinner, ← Finset.sum_mul]
      have hms : (∑ i : Fin s, (m i : ℝ)) = (w : ℝ) := by exact_mod_cast hm_sum
      rw [hms]
      have hfac_eq : (Nat.factorial w : ℝ) = (w : ℝ) * (Nat.factorial (w - 1) : ℝ) := by
        cases w with
        | zero => exact absurd rfl hw0
        | succ w' => simp [Nat.factorial_succ]
      rw [← mul_assoc (w : ℝ), ← hfac_eq, ← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul]
    have hjensen := hconv.map_sum_le
      (t := (Finset.univ : Finset (Equiv.Perm (Fin w))))
      (w := fun _ => (Nat.factorial w : ℝ)⁻¹)
      (p := fun σ => ∑ i : Fin s, (m i : ℝ) * a (h (σ (Fin.castLE hs i))))
      (fun _ _ => by positivity) hsum_w (fun _ _ => trivial)
    rw [hmean] at hjensen
    simpa [smul_eq_mul] using hjensen

/-- **Theorem 4.2 (Hoeffding 1963, Theorem 4):**
For any convex `φ : ℝ → ℝ` and `0 < n`, `k <= n`, `w <= n`:
`E[φ(Hyp(n, k, w))] <= E[φ(Bin(w, k / n))]`.
Proved in pure finite combinatorics via equality-partition conditioning and finite Jensen! -/
theorem hypExp_convex_le_binomExp {n k w : ℕ} (hn : 0 < n) (hk : k ≤ n) (hw : w ≤ n)
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ) :
    hypExp n k w (fun j => φ (j : ℝ)) ≤ binomExp w ((k : ℝ) / (n : ℝ)) (fun j => φ (j : ℝ)) := by
  rw [hypExp_eq_avg_embeddings hk, binomExp_eq_avg_tuples hn hk]
  let a : Fin n → ℝ := fun x => if x.1 < k then 1 else 0
  have ha_sum : ∀ f : Fin w → Fin n,
      ((Finset.univ.filter (fun r : Fin w => (f r).1 < k)).card : ℝ) = ∑ r : Fin w, a (f r) := by
    intro f
    simp [a, Finset.sum_boole]
  simp_rw [ha_sum]
  let fpart : (Fin w → Fin n) → Finset (Finset (Fin w)) :=
    fun f => Finset.univ.image (fun r => Finset.univ.filter (fun r' => f r' = f r))
  let allParts : Finset (Finset (Finset (Fin w))) := Finset.univ.image fpart
  have hnw_pos : (0 : ℝ) < (n : ℝ) ^ w := by positivity
  rw [le_div_iff₀ hnw_pos]
  -- Partition `Fin w → Fin n` by equality partition `P = fpart f`
  have hsum_parts : (∑ f : Fin w → Fin n, φ (∑ r : Fin w, a (f r))) =
      ∑ P ∈ allParts, ∑ f ∈ Finset.univ.filter (fun f => fpart f = P),
        φ (∑ r : Fin w, a (f r)) :=
    (Finset.sum_fiberwise_of_maps_to (g := fpart)
      (fun f _ => Finset.mem_image_of_mem fpart (Finset.mem_univ f))
      (f := fun f => φ (∑ r : Fin w, a (f r)))).symm
  have hcard_parts : (n : ℝ) ^ w =
      ∑ P ∈ allParts, ((Finset.univ.filter (fun f : Fin w → Fin n => fpart f = P)).card : ℝ) := by
    have h1 : (Finset.univ : Finset (Fin w → Fin n)).card =
        ∑ P ∈ allParts, (Finset.univ.filter (fun f => fpart f = P)).card :=
      Finset.card_eq_sum_card_fiberwise (fun f _ => Finset.mem_image_of_mem fpart (Finset.mem_univ f))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
    exact_mod_cast h1
  rw [hsum_parts, hcard_parts, Finset.mul_sum]
  refine Finset.sum_le_sum fun P hP => ?_
  obtain ⟨f0, _, rfl⟩ := Finset.mem_image.mp hP
  set P := fpart f0
  set s := P.card
  let eP : Fin s ≃ P := (Fintype.equivFinOfCardEq (by simp [s])).symm
  have hP_nonempty : ∀ B ∈ P, B.Nonempty := by
    intro B hB
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
  have hP_disj : (P : Set (Finset (Fin w))).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    have e1 : f0 r = f0 r₁ := (Finset.mem_filter.mp hr₁).2
    have e2 : f0 r = f0 r₂ := (Finset.mem_filter.mp hr₂).2
    apply hne
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← e1, e2]
  have hP_biUnion : P.biUnion id = Finset.univ := by
    ext r
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨Finset.univ.filter (fun r' => f0 r' = f0 r),
      Finset.mem_image_of_mem _ (Finset.mem_univ r),
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
  have hm_sum : (∑ i : Fin s, (eP i).1.card) = w := by
    have h1 : (∑ B ∈ P, B.card) = w := by
      have hbi : (P.biUnion id).card = ∑ B ∈ P, (id B).card := Finset.card_biUnion hP_disj
      rw [hP_biUnion, Finset.card_univ, Fintype.card_fin] at hbi
      exact hbi.symm
    have h2 : (∑ i : Fin s, (eP i).1.card) = ∑ B : P, B.1.card :=
      Equiv.sum_comp eP (fun B : P => B.1.card)
    rw [h2, Finset.sum_coe_sort]
    exact h1
  have hs_le_w : s ≤ w := by
    have h1 : s = ∑ _i : Fin s, 1 := by simp
    rw [h1, ← hm_sum]
    exact Finset.sum_le_sum fun i _ => Finset.one_le_card.mpr (hP_nonempty (eP i).1 (eP i).2)
  -- Bijection between `{f | fpart f = P}` and `Fin s ↪ Fin n`
  have hbij_fib :
      (Finset.univ.filter (fun f : Fin w → Fin n => fpart f = P)).card = Nat.descFactorial n s ∧
      (∑ f ∈ Finset.univ.filter (fun f : Fin w → Fin n => fpart f = P),
        φ (∑ r : Fin w, a (f r))) =
        ∑ g : Fin s ↪ Fin n, φ (∑ i : Fin s, ((eP i).1.card : ℝ) * a (g i)) := by
    let mkF : (Fin s ↪ Fin n) → (Fin w → Fin n) := fun g r =>
      g (eP.symm ⟨Finset.univ.filter (fun r' => f0 r' = f0 r),
        Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
    have hmkF_iff : ∀ (g : Fin s ↪ Fin n) (r' r : Fin w), mkF g r' = mkF g r ↔ f0 r' = f0 r := by
      intro g r' r
      constructor
      · intro heq
        have hsub := eP.symm.injective (g.injective heq)
        have hset : Finset.univ.filter (fun x => f0 x = f0 r') =
            Finset.univ.filter (fun x => f0 x = f0 r) := congrArg Subtype.val hsub
        have hmem : r' ∈ Finset.univ.filter (fun x => f0 x = f0 r') :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r', rfl⟩
        rw [hset] at hmem
        exact (Finset.mem_filter.mp hmem).2
      · intro heq
        dsimp only [mkF]
        congr 2
        apply Subtype.ext
        ext x; simp [heq]
    have hmkF_mem : ∀ g : Fin s ↪ Fin n, fpart (mkF g) = P := by
      intro g
      ext B
      simp only [fpart, Finset.mem_image, Finset.mem_univ, true_and, P]
      constructor
      · rintro ⟨r, rfl⟩
        refine ⟨r, ?_⟩
        ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmkF_iff]
      · rintro ⟨r, rfl⟩
        refine ⟨r, ?_⟩
        ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmkF_iff]
    have hmkF_inj : Function.Injective mkF := by
      intro g₁ g₂ h
      ext i
      obtain ⟨r, hr⟩ := hP_nonempty (eP i).1 (eP i).2
      have h1 := congrFun h r
      have hblk : (⟨Finset.univ.filter (fun r' => f0 r' = f0 r),
          Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ : P) = eP i := by
        obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (eP i).2
        have hr_eq : f0 r = f0 r0 := by
          rw [← hr0] at hr; exact (Finset.mem_filter.mp hr).2
        apply Subtype.ext
        rw [← hr0]; ext x; simp [hr_eq]
      dsimp only [mkF] at h1
      rw [hblk, Equiv.symm_apply_apply] at h1
      exact congrArg Fin.val h1
    have hmkF_surj : ∀ f ∈ Finset.univ.filter (fun f : Fin w → Fin n => fpart f = P),
        ∃ g : Fin s ↪ Fin n, mkF g = f := by
      intro f hf
      have hfP : fpart f = P := (Finset.mem_filter.mp hf).2
      have hconst_blk : ∀ (r₁ r₂ : Fin w), f0 r₁ = f0 r₂ ↔ f r₁ = f r₂ := by
        intro r₁ r₂
        have hmem1 : Finset.univ.filter (fun x => f x = f r₁) ∈ P := by
          rw [← hfP]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r₁)
        obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp hmem1
        have h1 : r₁ ∈ Finset.univ.filter (fun x => f x = f r₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, rfl⟩
        rw [← hr0] at h1
        have hr1_eq : f0 r₁ = f0 r0 := (Finset.mem_filter.mp h1).2
        have h2 : r₂ ∈ Finset.univ.filter (fun x => f x = f r₁) ↔
            r₂ ∈ Finset.univ.filter (fun x => f0 x = f0 r0) := by rw [hr0]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
        rw [hr1_eq]
        exact ⟨fun h => (h2.mpr h.symm).symm, fun h => (h2.mp h.symm).symm⟩
      let pick : Fin s → Fin w := fun i => (hP_nonempty (eP i).1 (eP i).2).choose
      have hpick_mem : ∀ i : Fin s, pick i ∈ (eP i).1 :=
        fun i => (hP_nonempty (eP i).1 (eP i).2).choose_spec
      let g : Fin s ↪ Fin n :=
        ⟨fun i => f (pick i), by
          intro i₁ i₂ heq
          have h0 : f0 (pick i₁) = f0 (pick i₂) := (hconst_blk _ _).mpr heq
          obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp (eP i₁).2
          obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp (eP i₂).2
          have hp1 : f0 (pick i₁) = f0 r₁ := by
            have := hpick_mem i₁; rw [← hr₁] at this; exact (Finset.mem_filter.mp this).2
          have hp2 : f0 (pick i₂) = f0 r₂ := by
            have := hpick_mem i₂; rw [← hr₂] at this; exact (Finset.mem_filter.mp this).2
          have hset : (eP i₁).1 = (eP i₂).1 := by
            rw [← hr₁, ← hr₂]; ext x; simp [← hp1, ← hp2, h0]
          exact eP.injective (Subtype.ext hset)⟩
      refine ⟨g, ?_⟩
      funext r
      dsimp only [mkF, g]
      set i := eP.symm ⟨Finset.univ.filter (fun r' => f0 r' = f0 r),
        Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
      have hpm := hpick_mem i
      have hei : (eP i).1 = Finset.univ.filter (fun r' => f0 r' = f0 r) :=
        congrArg Subtype.val (eP.apply_symm_apply _)
      rw [hei] at hpm
      exact (hconst_blk (pick i) r).mp (Finset.mem_filter.mp hpm).2
    have hsum_val : ∀ g : Fin s ↪ Fin n,
        (∑ r : Fin w, a (mkF g r)) = ∑ i : Fin s, ((eP i).1.card : ℝ) * a (g i) := by
      intro g
      rw [← hP_biUnion, Finset.sum_biUnion hP_disj]
      have hcoe : (∑ B ∈ P, ∑ r ∈ id B, a (mkF g r)) = ∑ B : P, ∑ r ∈ B.1, a (mkF g r) := by
        rw [Finset.sum_coe_sort P (fun B => ∑ r ∈ B, a (mkF g r))]; rfl
      rw [hcoe, ← Equiv.sum_comp eP (fun B : P => ∑ r ∈ B.1, a (mkF g r))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hconst : ∀ r ∈ (eP i).1, a (mkF g r) = a (g i) := by
        intro r hr
        obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (eP i).2
        have hr_eq : f0 r = f0 r0 := by rw [← hr0] at hr; exact (Finset.mem_filter.mp hr).2
        have hblk : (⟨Finset.univ.filter (fun r' => f0 r' = f0 r),
            Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ : P) = eP i := by
          apply Subtype.ext; rw [← hr0]; ext x; simp [hr_eq]
        dsimp only [mkF]; rw [hblk, Equiv.symm_apply_apply]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    constructor
    · have hc : (Finset.univ.filter (fun f : Fin w → Fin n => fpart f = P)).card =
          (Finset.univ : Finset (Fin s ↪ Fin n)).card := by
        symm
        refine Finset.card_bij (fun g _ => mkF g) ?_ ?_ ?_
        · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkF_mem g⟩
        · intro g₁ _ g₂ _ h; exact hmkF_inj h
        · intro f hf; obtain ⟨g, hg⟩ := hmkF_surj f hf; exact ⟨g, Finset.mem_univ _, hg⟩
      rw [hc, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    · symm
      refine Finset.sum_bij (fun g _ => mkF g) ?_ ?_ ?_ (fun g _ => by rw [hsum_val g])
      · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkF_mem g⟩
      · intro g₁ _ g₂ _ h; exact hmkF_inj h
      · intro f hf; obtain ⟨g, hg⟩ := hmkF_surj f hf; exact ⟨g, Finset.mem_univ _, hg⟩
  rw [hbij_fib.1, hbij_fib.2]
  have hjensen := jensen_weighted_embedding hs_le_w hw a (fun i => (eP i).1.card) hm_sum hconv
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial n s : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (le_trans hs_le_w hw))
  exact (le_div_iff₀ hdesc_pos).mp hjensen

/-! ### Part 4: Theorem 4.3 (Tangent-Exponential Hoeffding-Ehrenfest Supermartingale) -/

/-- Single-step Hoeffding-Ehrenfest tangent-exponential inequality:
for ANY `θs, θprev, u, L : ℝ` with `0 < u`, `θs - w * (exp θs - exp (-θs)) / (n * u) <= θprev`,
and `w * (log u + exp θs / u - 1) <= L`, every state `z` of weight `k` satisfies
`E[exp(θs * wt(z + U))] <= exp(L) * exp(θprev * k)`. -/
theorem he_step_mgf_le {n w : ℕ} (hn : 0 < n) (hw : w ≤ n)
    {θs θprev u L : ℝ} (hu : 0 < u)
    (hθ : θs - (w : ℝ) * (Real.exp θs - Real.exp (-θs)) / ((n : ℝ) * u) ≤ θprev)
    (hL : (w : ℝ) * (Real.log u + Real.exp θs / u - 1) ≤ L)
    (z : Vec n) :
    unifSphereExp n w (fun uv => Real.exp (θs * (hammingWeight (z + uv) : ℝ))) ≤
      Real.exp L * Real.exp (θprev * (hammingWeight z : ℝ)) := by
  set k := hammingWeight z
  have hk : k ≤ n := by
    have : k ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    simpa using this
  have hxor := unifSphereExp_xor_weight (n := n) (k := k) (w := w) (z := z) rfl
    (fun t => Real.exp (θs * (t : ℝ)))
  rw [hxor]
  -- Rewrite `exp(θs * (k + w - 2*j))` as `φ(j)` for convex `φ(t) = exp(θs * (k + w - 2*t))`
  let φ : ℝ → ℝ := fun t => Real.exp (θs * ((k : ℝ) + (w : ℝ) - 2 * t))
  have hφ_eq : hypExp n k w (fun j => Real.exp (θs * ((k + w - 2 * j : ℕ) : ℝ))) =
      hypExp n k w (fun j => φ (j : ℝ)) := by
    unfold hypExp
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases h0 : Nat.choose k j * Nat.choose (n - k) (w - j) = 0
    · simp [h0]
    · have hj1 : j ≤ k := by
        by_contra hlt; push Not at hlt
        exact h0 (by simp [Nat.choose_eq_zero_of_lt hlt])
      have hj2 : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hle : 2 * j ≤ k + w := by omega
      congr 2; dsimp only [φ]; rw [Nat.cast_sub hle]; push_cast; ring
  rw [hφ_eq]
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hlin : θs * ((k : ℝ) + (w : ℝ) - 2 * (a * x + b * y)) =
        a * (θs * ((k : ℝ) + (w : ℝ) - 2 * x)) + b * (θs * ((k : ℝ) + (w : ℝ) - 2 * y)) := by
      have h1 : (k : ℝ) + (w : ℝ) = (a + b) * ((k : ℝ) + (w : ℝ)) := by rw [hab, one_mul]
      calc
        θs * ((k : ℝ) + (w : ℝ) - 2 * (a * x + b * y))
            = θs * ((a + b) * ((k : ℝ) + (w : ℝ)) - 2 * (a * x + b * y)) := by rw [← h1]
        _ = _ := by ring
    dsimp only [φ]
    simp_rw [smul_eq_mul]
    rw [hlin]
    simpa [smul_eq_mul] using convexOn_exp.2 trivial trivial ha hb hab
  have hhoeff := hypExp_convex_le_binomExp hn hk hw hconv
  -- Closed-form binomial MGF: `binomExp w x φ = exp(θs * k) * (exp θs * (1 - x) + exp (-θs) * x)^w`
  set x : ℝ := (k : ℝ) / (n : ℝ)
  have hbinom_eq : binomExp w x (fun j => φ (j : ℝ)) =
      Real.exp (θs * (k : ℝ)) * (Real.exp (-θs) * x + Real.exp θs * (1 - x)) ^ w := by
    unfold binomExp binomPMF
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [φ]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp_mul : Real.exp (θs * (k : ℝ)) *
        (Real.exp ((j : ℝ) * -θs) * x ^ j * (Real.exp (((w - j : ℕ) : ℝ) * θs) * (1 - x) ^ (w - j)) *
          (Nat.choose w j : ℝ)) =
        (Nat.choose w j : ℝ) * x ^ j * (1 - x) ^ (w - j) *
          (Real.exp (θs * (k : ℝ)) * Real.exp ((j : ℝ) * -θs) * Real.exp (((w - j : ℕ) : ℝ) * θs)) := by
      ring
    rw [hexp_mul, ← Real.exp_add, ← Real.exp_add]
    have hexp : θs * ((k : ℝ) + (w : ℝ) - 2 * (j : ℝ)) =
        θs * (k : ℝ) + (j : ℝ) * -θs + ((w - j : ℕ) : ℝ) * θs := by
      rw [Nat.cast_sub hj_le]; ring
    rw [hexp]
  set A : ℝ := Real.exp θs
  set D : ℝ := Real.exp θs - Real.exp (-θs)
  set v : ℝ := Real.exp (-θs) * x + Real.exp θs * (1 - x)
  have hv_eq : v = A - D * x := by dsimp only [v, A, D]; ring
  have hv_pos : 0 < v := by
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      dsimp only [x]; rw [div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast hk
    have h1 : 0 < Real.exp (-θs) := Real.exp_pos _
    have h2 : 0 < Real.exp θs := Real.exp_pos _
    dsimp only [v]
    rcases eq_or_lt_of_le hx0 with hx_eq | hx_lt
    · rw [← hx_eq]; linarith
    · nlinarith
  -- Apply elementary `y <= exp(y - 1)` to `y = v / u`
  have htan : v ≤ Real.exp (Real.log u + v / u - 1) := by
    have hy : v / u ≤ Real.exp (v / u - 1) := by
      simpa using Real.add_one_le_exp (v / u - 1)
    have h1 : v ≤ u * Real.exp (v / u - 1) := by
      calc
        v = u * (v / u) := by field_simp [hu.ne']
        _ ≤ u * Real.exp (v / u - 1) := mul_le_mul_of_nonneg_left hy hu.le
    calc
      v ≤ u * Real.exp (v / u - 1) := h1
      _ = Real.exp (Real.log u) * Real.exp (v / u - 1) := by rw [Real.exp_log hu]
      _ = Real.exp (Real.log u + v / u - 1) := by rw [← Real.exp_add]; congr 1; ring
  have hpow : v ^ w ≤ Real.exp ((w : ℝ) * (Real.log u + v / u - 1)) := by
    calc
      v ^ w ≤ (Real.exp (Real.log u + v / u - 1)) ^ w := pow_le_pow_left₀ hv_pos.le htan w
      _ = Real.exp ((w : ℝ) * (Real.log u + v / u - 1)) := (Real.exp_nat_mul _ w).symm
  have hcombine : Real.exp (θs * (k : ℝ)) * v ^ w ≤
      Real.exp L * Real.exp (θprev * (k : ℝ)) := by
    calc
      Real.exp (θs * (k : ℝ)) * v ^ w
          ≤ Real.exp (θs * (k : ℝ)) * Real.exp ((w : ℝ) * (Real.log u + v / u - 1)) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (θs * (k : ℝ) + (w : ℝ) * (Real.log u + v / u - 1)) := (Real.exp_add _ _).symm
      _ = Real.exp ((w : ℝ) * (Real.log u + A / u - 1) +
            (θs - (w : ℝ) * D / ((n : ℝ) * u)) * (k : ℝ)) := by
            congr 1
            rw [hv_eq]
            dsimp only [x]
            have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            field_simp [hnR, hu.ne']
            ring
      _ ≤ Real.exp (L + θprev * (k : ℝ)) := by
            refine Real.exp_le_exp.mpr (add_le_add hL ?_)
            exact mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg k)
      _ = Real.exp L * Real.exp (θprev * (k : ℝ)) := Real.exp_add _ _
  exact hhoeff.trans (by rw [hbinom_eq]; exact hcombine)

/-! ### Part 5: Point-Rounded Pure-Kernel Dyadic Hoeffding-Ehrenfest Certifier -/

/-- Backward Hoeffding-Ehrenfest point-dyadic loop over reverse-ordered positive witnesses `usRev`.
Maintains a single point exponent `th : ℤ` (rounded UP at each step, valid since `wt >= 0`)
and accumulated upper bound `accHi : ℤ`. Returns `some (th0, accHi)` on success. -/
def heLoop (prec n w : ℕ) (ln2 : DInt) : List ℤ → ℤ → ℤ → Option (ℤ × ℤ)
  | [], th, acc => some (th, acc)
  | u :: rest, th, acc =>
    if u ≤ 0 then none
    else
      let A := dExpPt prec th
      if A.lo ≤ 0 then none
      else
        let B := A.inv
        let D := DInt.sub A B
        let lnU := dLogPtWith prec ln2 u.toNat
        let S := pow2Z prec
        let aOverUHi := cdiv (A.hi * S) u
        let stepHi := (w : ℤ) * (lnU.hi + aOverUHi - S)
        let deltaLo := fdiv ((w : ℤ) * D.lo * S) ((n : ℤ) * u)
        heLoop prec n w ln2 rest (th - deltaLo) (acc + stepHi)

lemma heLoop_sound {prec n w we : ℕ} {ln2 : DInt}
    (hln2_mem : ln2.mem (Real.log 2)) (hln2_prec : ln2.prec = prec)
    (hn : 0 < n) (hw : w ≤ n) (hwe : we ≤ n) :
    ∀ (usRev : List ℤ) (th acc th0 acc0 : ℤ),
      heLoop prec n w ln2 usRev th acc = some (th0, acc0) →
      Real.exp ((acc : ℝ) / (2 : ℝ) ^ prec) *
        snWalkExp n w we usRev.length (fun z => Real.exp (((th : ℝ) / (2 : ℝ) ^ prec) * (hammingWeight z : ℝ))) ≤
      Real.exp (((acc0 : ℝ) + (th0 : ℝ) * (we : ℝ)) / (2 : ℝ) ^ prec)
  | [], th, acc, th0, acc0, h => by
    simp only [heLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_nil, snWalkExp]
    have hconst : unifSphereExp n we
        (fun z => Real.exp (((th : ℝ) / (2 : ℝ) ^ prec) * (hammingWeight z : ℝ))) =
        Real.exp (((th : ℝ) / (2 : ℝ) ^ prec) * (we : ℝ)) := by
      have heq : ∑ v ∈ weightSphere n we,
            Real.exp (((th : ℝ) / (2 : ℝ) ^ prec) * (hammingWeight v : ℝ)) =
          ∑ _v ∈ weightSphere n we, Real.exp (((th : ℝ) / (2 : ℝ) ^ prec) * (we : ℝ)) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      unfold unifSphereExp
      rw [heq]
      exact unifSphereExp_const hwe _
    rw [hconst, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  | u :: rest, th, acc, th0, acc0, h => by
    unfold heLoop at h
    dsimp only at h
    split_ifs at h with hu hAlo
    have hu_pos : 0 < u := by omega
    have hA_pos : 0 < (dExpPt prec th).lo := by omega
    set S : ℝ := (2 : ℝ) ^ prec
    have hS : 0 < S := pow2R_pos prec
    set uR : ℝ := (u : ℝ) / S
    have huR_pos : 0 < uR := div_pos (Int.cast_pos.mpr hu_pos) hS
    set thR : ℝ := (th : ℝ) / S
    set A := dExpPt prec th
    have hA_mem : A.mem (Real.exp thR) := dExpPt_mem prec th
    have hB_mem : A.inv.mem (Real.exp (-thR)) := by
      rw [Real.exp_neg]; exact DInt.inv_mem hA_mem hA_pos
    have hD_mem : (DInt.sub A A.inv).mem (Real.exp thR - Real.exp (-thR)) :=
      DInt.sub_mem hA_mem hB_mem
    have hD_prec : (DInt.sub A A.inv).prec = prec := by simp [A]
    have huN_pos : 0 < u.toNat := by omega
    have huN_eq : ((u.toNat : ℕ) : ℝ) = (u : ℝ) := by
      have : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu_pos.le
      exact_mod_cast this
    have hlnU : (dLogPtWith prec ln2 u.toNat).mem (Real.log uR) := by
      have := dLogPtWith_mem prec hln2_mem huN_pos
      rwa [huN_eq] at this
    set aOverUHi : ℤ := cdiv (A.hi * pow2Z prec) u
    set stepHi : ℤ := (w : ℤ) * ((dLogPtWith prec ln2 u.toNat).hi + aOverUHi - pow2Z prec)
    set deltaLo : ℤ := fdiv ((w : ℤ) * (DInt.sub A A.inv).lo * pow2Z prec) ((n : ℤ) * u)
    have hA_over_u : Real.exp thR / uR ≤ (aOverUHi : ℝ) / S := by
      have hcd := real_le_cdiv (a := A.hi * pow2Z prec) hu_pos
      have hAhi : Real.exp thR ≤ (A.hi : ℝ) / S := by simpa [DInt.mem, A] using hA_mem.2
      calc
        Real.exp thR / uR ≤ ((A.hi : ℝ) / S) / ((u : ℝ) / S) :=
              div_le_div_of_nonneg_right hAhi huR_pos.le
        _ = (((A.hi * pow2Z prec : ℤ) : ℝ) / (u : ℝ)) / S := by
              push_cast; rw [pow2Z_eq_pow]; dsimp only [S] at hS ⊢
              field_simp [hS.ne', (Int.cast_pos.mpr hu_pos).ne']
        _ ≤ (aOverUHi : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
    have hL_le : (w : ℝ) * (Real.log uR + Real.exp thR / uR - 1) ≤ (stepHi : ℝ) / S := by
      have hln_hi : Real.log uR ≤ ((dLogPtWith prec ln2 u.toNat).hi : ℝ) / S := by
        simpa [DInt.mem, dLogPtWith_prec prec hln2_prec] using hlnU.2
      have h1 : (stepHi : ℝ) / S =
          (w : ℝ) * (((dLogPtWith prec ln2 u.toNat).hi : ℝ) / S + (aOverUHi : ℝ) / S - 1) := by
        dsimp only [stepHi]; push_cast; rw [pow2Z_eq_pow]
        dsimp only [S] at hS ⊢; field_simp [hS.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg w)
    have hθ_le : thR - (w : ℝ) * (Real.exp thR - Real.exp (-thR)) / ((n : ℝ) * uR) ≤
        ((th - deltaLo : ℤ) : ℝ) / S := by
      have hnu_pos : (0 : ℤ) < (n : ℤ) * u := mul_pos (Int.natCast_pos.mpr hn) hu_pos
      have hfd := fdiv_le_real (a := (w : ℤ) * (DInt.sub A A.inv).lo * pow2Z prec) hnu_pos
      have hDlo : ((DInt.sub A A.inv).lo : ℝ) / S ≤ Real.exp thR - Real.exp (-thR) := by
        have h1 := hD_mem.1
        rw [hD_prec] at h1
        exact h1
      have hdelta : (deltaLo : ℝ) / S ≤
          (w : ℝ) * (Real.exp thR - Real.exp (-thR)) / ((n : ℝ) * uR) := by
        calc
          (deltaLo : ℝ) / S
              ≤ ((((w : ℤ) * (DInt.sub A A.inv).lo * pow2Z prec : ℤ) : ℝ) / (((n : ℤ) * u : ℤ) : ℝ)) / S :=
                div_le_div_of_nonneg_right hfd hS.le
          _ = (w : ℝ) * (((DInt.sub A A.inv).lo : ℝ) / S) / ((n : ℝ) * uR) := by
                push_cast; rw [pow2Z_eq_pow]; dsimp only [uR, S] at hS ⊢
                have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
                have huZ : (u : ℝ) ≠ 0 := (Int.cast_pos.mpr hu_pos).ne'
                field_simp [hS.ne', hnR, huZ]
          _ ≤ (w : ℝ) * (Real.exp thR - Real.exp (-thR)) / ((n : ℝ) * uR) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDlo (Nat.cast_nonneg w))
                  (mul_pos (Nat.cast_pos.mpr hn) huR_pos).le
      have hsub : ((th - deltaLo : ℤ) : ℝ) / S = thR - (deltaLo : ℝ) / S := by
        dsimp only [thR]; push_cast; ring
      rw [hsub]; linarith
    have hstep := he_step_mgf_le hn hw huR_pos hθ_le hL_le
    have hwalk : snWalkExp n w we (u :: rest).length
          (fun z => Real.exp (thR * (hammingWeight z : ℝ))) ≤
        Real.exp ((stepHi : ℝ) / S) *
          snWalkExp n w we rest.length
            (fun z => Real.exp ((((th - deltaLo : ℤ) : ℝ) / S) * (hammingWeight z : ℝ))) := by
      simp only [List.length_cons, snWalkExp]
      calc
        snWalkExp n w we rest.length
            (fun z => unifSphereExp n w (fun uv => Real.exp (thR * (hammingWeight (z + uv) : ℝ))))
            ≤ snWalkExp n w we rest.length
                (fun z => Real.exp ((stepHi : ℝ) / S) *
                  Real.exp ((((th - deltaLo : ℤ) : ℝ) / S) * (hammingWeight z : ℝ))) :=
              snWalkExp_mono rest.length hstep
        _ = _ := snWalkExp_const_mul rest.length _ _
    have hih := heLoop_sound hln2_mem hln2_prec hn hw hwe rest (th - deltaLo) (acc + stepHi) th0 acc0 h
    calc
      Real.exp ((acc : ℝ) / S) *
          snWalkExp n w we (u :: rest).length (fun z => Real.exp (thR * (hammingWeight z : ℝ)))
          ≤ Real.exp ((acc : ℝ) / S) *
              (Real.exp ((stepHi : ℝ) / S) *
                snWalkExp n w we rest.length
                  (fun z => Real.exp ((((th - deltaLo : ℤ) : ℝ) / S) * (hammingWeight z : ℝ)))) :=
            mul_le_mul_of_nonneg_left hwalk (Real.exp_pos _).le
      _ = Real.exp (((acc + stepHi : ℤ) : ℝ) / S) *
            snWalkExp n w we rest.length
              (fun z => Real.exp ((((th - deltaLo : ℤ) : ℝ) / S) * (hammingWeight z : ℝ))) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      _ ≤ Real.exp (((acc0 : ℝ) + (th0 : ℝ) * (we : ℝ)) / S) := hih

/-- Pure-kernel dyadic Hoeffding-Ehrenfest tail certifier: returns `some logHi` (with `logHi <= 0`)
such that `Pr[wt(Z_S) >= T] <= exp(logHi / 2^prec)`. -/
def certifyHeTail (prec n w we T : ℕ) (thS : ℤ) (usRev : List ℤ) : Option ℤ :=
  if thS ≤ 0 || n == 0 || n < w || n < we then none
  else
    let ln2 := dLn2 prec
    match heLoop prec n w ln2 usRev thS 0 with
    | none => none
    | some (th0, acc0) =>
      let raw := acc0 + th0 * (we : ℤ) - thS * (T : ℤ)
      some (Min.min 0 raw)

/-- **Master Soundness Theorem for Pure-Kernel Hoeffding-Ehrenfest Tail Certification:**
If `certifyHeTail prec n w we T thS usRev = some logHi`, then `logHi <= 0` and
`snWalkTailProb n w we usRev.length T <= Real.exp (logHi / 2^prec)`. -/
theorem certifyHeTail_sound {prec n w we T : ℕ} {thS : ℤ} {usRev : List ℤ} {logHi : ℤ}
    (hcert : certifyHeTail prec n w we T thS usRev = some logHi) :
    logHi ≤ 0 ∧ snWalkTailProb n w we usRev.length T ≤ Real.exp ((logHi : ℝ) / (2 : ℝ) ^ prec) := by
  unfold certifyHeTail at hcert
  split_ifs at hcert with hbad
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le, not_lt] at hbad
  obtain ⟨⟨⟨hthS, hn0⟩, hw⟩, hwe⟩ := hbad
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  cases hloop : heLoop prec n w (dLn2 prec) usRev thS 0 with
  | none => simp [hloop] at hcert
  | some pair =>
    obtain ⟨th0, acc0⟩ := pair
    simp only [hloop, Option.some.injEq] at hcert
    subst hcert
    refine ⟨min_le_left 0 _, ?_⟩
    set S : ℝ := (2 : ℝ) ^ prec
    have hS : 0 < S := pow2R_pos prec
    have hthS_pos : 0 < (thS : ℝ) / S := div_pos (Int.cast_pos.mpr hthS) hS
    by_cases hraw : 0 ≤ acc0 + th0 * (we : ℤ) - thS * (T : ℤ)
    · rw [min_eq_left hraw]
      simp only [Int.cast_zero, zero_div, Real.exp_zero]
      have hle1 : snWalkTailProb n w we usRev.length T ≤ snWalkExp n w we usRev.length (fun _ => 1) :=
        snWalkExp_mono usRev.length (fun _ => by split_ifs <;> norm_num)
      have h1 : ∀ s : ℕ, snWalkExp n w we s (fun _ => (1 : ℝ)) = 1 := by
        intro s; induction s with
        | zero => exact unifSphereExp_const hwe 1
        | succ s ih =>
          unfold snWalkExp
          simp_rw [unifSphereExp_const hw 1]
          exact ih
      rwa [h1] at hle1
    · have hraw_lt : acc0 + th0 * (we : ℤ) - thS * (T : ℤ) ≤ 0 := by omega
      rw [min_eq_right hraw_lt]
      have hmarkov : snWalkTailProb n w we usRev.length T ≤
          Real.exp (-(((thS : ℝ) / S) * (T : ℝ))) *
            snWalkExp n w we usRev.length
              (fun z => Real.exp (((thS : ℝ) / S) * (hammingWeight z : ℝ))) := by
        rw [← snWalkExp_const_mul]
        refine snWalkExp_mono usRev.length fun z => ?_
        rw [← Real.exp_add]
        by_cases hT : T ≤ hammingWeight z
        · simp only [hT, ↓reduceIte]
          have hnn : 0 ≤ -(((thS : ℝ) / S) * (T : ℝ)) + ((thS : ℝ) / S) * (hammingWeight z : ℝ) := by
            have hTR : (T : ℝ) ≤ (hammingWeight z : ℝ) := Nat.cast_le.mpr hT
            nlinarith
          exact Real.one_le_exp hnn
        · simp only [hT, ↓reduceIte]; exact (Real.exp_pos _).le
      have hmgf := heLoop_sound (dLn2_mem prec) (dLn2_prec prec) hn hw hwe usRev thS 0 th0 acc0 hloop
      simp only [Int.cast_zero, zero_div, Real.exp_zero, one_mul] at hmgf
      calc
        snWalkTailProb n w we usRev.length T
            ≤ Real.exp (-(((thS : ℝ) / S) * (T : ℝ))) *
                Real.exp (((acc0 : ℝ) + (th0 : ℝ) * (we : ℝ)) / S) :=
              hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
        _ = Real.exp (((acc0 + th0 * (we : ℤ) - thS * (T : ℤ) : ℤ) : ℝ) / S) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring

end HqcDfr
