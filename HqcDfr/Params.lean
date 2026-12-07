module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# HqcDfr.Params: Official NIST Round-4 HQC Parameters, Lucas Primality & Fast Binomials

Formalizes the official NIST Round-4 parameter records (`hqc128`, `hqc192`, `hqc256`),
proves simultaneous primality and primitive-root-2 certification via Lucas's theorem
(`n ∈ {17669, 35851, 57637}`), verifies all algebraic/code inequalities (`n1 * n2 < n`,
`2 * delta = n1 - k`, `delta + 1 <= k`, `Odd m`), and provides linear-time kernel binomials
`fastChoose` and `fastChooseRow` proved equal to `Nat.choose`.
-/

@[expose] public section

namespace HqcDfr

/-! ### Part 1: Fast Modular Exponentiation & Lucas Primality + Primitive Root Certificate -/

/-- Structurally recursive binary modular exponentiation `a^e mod m` (reduces cleanly in kernel). -/
def powModFuel (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let half := powModFuel a m fuel (e / 2)
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- Binary modular exponentiation `a^e mod m` with fuel `Nat.log2 e + 2`. -/
def powMod (a e m : ℕ) : ℕ := powModFuel a m (Nat.log2 e + 2) e

lemma powModFuel_eq (a m : ℕ) : ∀ (fuel e : ℕ), e < 2 ^ fuel →
    powModFuel a m fuel e = a ^ e % m
  | 0, e, hlt => by
    have he : e = 0 := by omega
    subst he; simp [powModFuel]
  | fuel + 1, e, hlt => by
    unfold powModFuel
    split_ifs with he hmod
    · subst he; simp
    · have hlt' : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModFuel_eq a m fuel (e / 2) hlt']
      have hdiv : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [hdiv, pow_add]
      rw [Nat.mul_mod]
    · have hlt' : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModFuel_eq a m fuel (e / 2) hlt']
      have hdiv : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [hdiv, pow_succ, pow_add]
      simp [Nat.mul_mod]

lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  unfold powMod
  apply powModFuel_eq
  by_cases he : e = 0
  · subst he; simp
  · have h1 : e < 2 ^ (Nat.log2 e + 1) := (Nat.log2_lt he).mp (Nat.lt_succ_self _)
    have h2 : 2 ^ (Nat.log2 e + 1) ≤ 2 ^ (Nat.log2 e + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2

lemma prime_dvd_list_prod_pow {q : ℕ} (hq : Nat.Prime q) :
    ∀ {L : List (ℕ × ℕ)}, (∀ p ∈ L, Nat.Prime p.1) →
      q ∣ (L.map (fun p => p.1 ^ p.2)).prod → ∃ p ∈ L, q = p.1
  | [], _, hdvd => by
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hq.two_le; omega)
  | x :: xs, hprimes, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h1
      have hx : Nat.Prime x.1 := hprimes x (by simp)
      have heq : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx
      exact ⟨x, by simp, heq⟩
    · obtain ⟨p, hp, heq⟩ := prime_dvd_list_prod_pow hq
        (fun y hy => hprimes y (List.mem_cons_of_mem x hy)) h2
      exact ⟨p, List.mem_cons_of_mem x hp, heq⟩

/-- **Lucas Primality & Primitive Root Theorem:**
If `1 < n`, `a^(n-1) % n = 1`, and `a^((n-1)/p) % n ≠ 1` for every prime factor `p` of `n - 1`,
then `Nat.Prime n` AND `orderOf (a : ZMod n) = n - 1` simultaneously! -/
theorem prime_and_primitive_root_of_lucas {n a : ℕ} (hn : 1 < n)
    (facs : List (ℕ × ℕ))
    (hprod : (facs.map (fun p => p.1 ^ p.2)).prod = n - 1)
    (hprimes : ∀ p ∈ facs, Nat.Prime p.1)
    (hfermat : powMod a (n - 1) n = 1)
    (hprim : ∀ p ∈ facs, powMod a ((n - 1) / p.1) n ≠ 1) :
    Nat.Prime n ∧ orderOf (a : ZMod n) = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt hn
  have hpow1 : (a : ZMod n) ^ (n - 1) = 1 := by
    have hmod : a ^ (n - 1) % n = 1 % n := by rw [← powMod_eq, hfermat, h1mod]
    have hcast : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hmod
    simpa using hcast
  have hdvd : orderOf (a : ZMod n) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hpow1
  have hord_pos : 0 < orderOf (a : ZMod n) := by
    have hfin : IsOfFinOrder (a : ZMod n) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n - 1, by omega, hpow1⟩
    exact hfin.orderOf_pos
  have hord_eq : orderOf (a : ZMod n) = n - 1 := by
    rcases hdvd with ⟨k, hk⟩
    by_contra hne
    have hk_gt : 1 < k := by
      rcases k with _ | _ | k
      · simp at hk; omega
      · simp at hk; exact absurd hk.symm hne
      · omega
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd_nm1 : q ∣ n - 1 := by
      rw [hk]; exact dvd_mul_of_dvd_right hq_dvd_k _
    rw [← hprod] at hq_dvd_nm1
    obtain ⟨p, hp_mem, hqp⟩ := prime_dvd_list_prod_pow hq_prime hprimes hq_dvd_nm1
    have hord_dvd_quot : orderOf (a : ZMod n) ∣ (n - 1) / p.1 := by
      rw [← hqp]
      rcases hq_dvd_k with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have hq_pos : 0 < q := hq_prime.pos
      have hmul : (n - 1) = orderOf (a : ZMod n) * r * q := by rw [hk, hr]; ring
      rw [hmul, Nat.mul_div_cancel _ hq_pos]
    have hpow_q : (a : ZMod n) ^ ((n - 1) / p.1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hord_dvd_quot
    have hmod_q : a ^ ((n - 1) / p.1) % n = 1 % n := by
      have hcast : ((a ^ ((n - 1) / p.1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        simpa using hpow_q
      exact (ZMod.natCast_eq_natCast_iff' _ _ n).mp hcast
    rw [← powMod_eq, h1mod] at hmod_q
    exact hprim p hp_mem hmod_q
  have hcop : Nat.Coprime a n := by
    have hnm1 : n - 1 = (n - 2) + 1 := by omega
    have hunit : IsUnit (a : ZMod n) := by
      rw [isUnit_iff_exists_inv]
      refine ⟨(a : ZMod n) ^ (n - 2), ?_⟩
      rw [← pow_succ', ← hnm1, hpow1]
    exact (ZMod.isUnit_iff_coprime a n).mp hunit
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
  have hu_val : (u : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hcop
  have hu_ord : orderOf u = n - 1 := by
    rw [← orderOf_units, hu_val, hord_eq]
  have hu_dvd : orderOf u ∣ Fintype.card (ZMod n)ˣ := orderOf_dvd_card
  rw [hu_ord, ZMod.card_units_eq_totient] at hu_dvd
  have htot_pos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  have hle1 : n - 1 ≤ Nat.totient n := Nat.le_of_dvd htot_pos hu_dvd
  have hlt2 : Nat.totient n < n := Nat.totient_lt n hn
  have htot_eq : Nat.totient n = n - 1 := by omega
  have hprime : Nat.Prime n := (Nat.totient_eq_iff_prime (by omega)).mp htot_eq
  exact ⟨hprime, hord_eq⟩

/-! ### Part 2: Official NIST Round-4 HQC Parameter Records -/

/-- Official NIST Round-4 HQC parameter tuple. -/
structure HqcParams where
  /-- Ambient prime cyclic ring length `n`. -/
  n : ℕ
  /-- Outer shortened Reed-Solomon code length `n1`. -/
  n1 : ℕ
  /-- Outer Reed-Solomon dimension `k` (in bytes). -/
  k : ℕ
  /-- Outer RS error-correction capacity `delta = (n1 - k) / 2`. -/
  delta : ℕ
  /-- Inner `RM(1, 7)` duplication multiplicity `m` (odd). -/
  m : ℕ
  /-- Secret key Hamming weight `w = wt(x) = wt(y)`. -/
  w : ℕ
  /-- Randomness Hamming weight `wr = wt(r1) = wt(r2)`. -/
  wr : ℕ
  /-- Error Hamming weight `we = wt(e)`. -/
  we : ℕ
  /-- Target security level in bits (`128`, `192`, `256`). -/
  targetBits : ℕ
  deriving DecidableEq, Repr

/-- Inner duplicated Reed-Muller block length `n2 = 128 * m`. -/
def HqcParams.n2 (P : HqcParams) : ℕ := 128 * P.m

/-- Official NIST Round-4 HQC-128 (Security Level 1). -/
def hqc128 : HqcParams := ⟨17669, 46, 16, 15, 3, 66, 75, 75, 128⟩

/-- Official NIST Round-4 HQC-192 (Security Level 3). -/
def hqc192 : HqcParams := ⟨35851, 56, 24, 16, 5, 100, 114, 114, 192⟩

/-- Official NIST Round-4 HQC-256 (Security Level 5). -/
def hqc256 : HqcParams := ⟨57637, 90, 32, 29, 5, 131, 149, 149, 256⟩

/-- Validity predicate for an HQC parameter set matching all Layer 1 and Layer 2 requirements. -/
def HqcParams.Valid (P : HqcParams) : Prop :=
  Nat.Prime P.n ∧
  orderOf (2 : ZMod P.n) = P.n - 1 ∧
  P.n1 * P.n2 < P.n ∧
  P.k ≤ P.n1 ∧
  2 * P.delta = P.n1 - P.k ∧
  P.delta + 1 ≤ P.k ∧
  Odd P.m ∧
  0 < P.m ∧
  0 < P.w ∧ P.w < P.n ∧
  0 < P.wr ∧ P.wr < P.n ∧
  P.we = P.wr

theorem hqc128_prime_and_prim2 :
    Nat.Prime 17669 ∧ orderOf (2 : ZMod 17669) = 17668 := by
  refine prime_and_primitive_root_of_lucas (by decide) [(2, 2), (7, 1), (631, 1)]
    (by decide) ?_ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

theorem hqc192_prime_and_prim2 :
    Nat.Prime 35851 ∧ orderOf (2 : ZMod 35851) = 35850 := by
  refine prime_and_primitive_root_of_lucas (by decide) [(2, 1), (3, 1), (5, 2), (239, 1)]
    (by decide) ?_ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

theorem hqc256_prime_and_prim2 :
    Nat.Prime 57637 ∧ orderOf (2 : ZMod 57637) = 57636 := by
  refine prime_and_primitive_root_of_lucas (by decide) [(2, 2), (3, 2), (1601, 1)]
    (by decide) ?_ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- Concrete non-degenerate witness & certification for `hqc128.Valid`. -/
theorem hqc128_valid : hqc128.Valid := by
  refine ⟨hqc128_prime_and_prim2.1, hqc128_prime_and_prim2.2,
    by decide, by decide, by decide, by decide, ⟨1, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, rfl⟩

/-- Certification for `hqc192.Valid`. -/
theorem hqc192_valid : hqc192.Valid := by
  refine ⟨hqc192_prime_and_prim2.1, hqc192_prime_and_prim2.2,
    by decide, by decide, by decide, by decide, ⟨2, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, rfl⟩

/-- Certification for `hqc256.Valid`. -/
theorem hqc256_valid : hqc256.Valid := by
  refine ⟨hqc256_prime_and_prim2.1, hqc256_prime_and_prim2.2,
    by decide, by decide, by decide, by decide, ⟨2, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, rfl⟩

/-! ### Part 3: Linear-Time Kernel Binomials (`fastChoose`, `fastChooseRow`) -/

/-- Auxiliary multiplicative accumulator for `Nat.choose n k`. -/
def fastChooseAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | steps + 1, i, acc => fastChooseAux n steps (i + 1) (acc * (n - i) / (i + 1))

lemma fastChooseAux_eq (n : ℕ) : ∀ (steps i : ℕ),
    fastChooseAux n steps i (Nat.choose n i) = Nat.choose n (i + steps)
  | 0, i => by simp [fastChooseAux]
  | steps + 1, i => by
    unfold fastChooseAux
    have hstep : Nat.choose n i * (n - i) / (i + 1) = Nat.choose n (i + 1) := by
      have hmul := Nat.choose_succ_right_eq n i
      have h1 : Nat.choose n i * (n - i) = Nat.choose n (i + 1) * (i + 1) := by
        simpa [Nat.mul_comm] using hmul.symm
      rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos i)]
    rw [hstep, fastChooseAux_eq n steps (i + 1), show i + 1 + steps = i + (steps + 1) by omega]

/-- Linear-time exact binomial coefficient `fastChoose n k = Nat.choose n k`. -/
def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then fastChooseAux n k 0 1 else 0

theorem fastChoose_eq (n k : ℕ) : fastChoose n k = Nat.choose n k := by
  unfold fastChoose
  split_ifs with hle
  · have h := fastChooseAux_eq n k 0
    simpa using h
  · exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)).symm

/-- Linear-time exact Pascal row `[C(n, 0), C(n, 1), ..., C(n, n)]` in reverse-accumulated list. -/
def fastChooseRowAux (n : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | steps + 1, i, cur, acc =>
    let next := cur * (n - i) / (i + 1)
    fastChooseRowAux n steps (i + 1) next (next :: acc)

/-- Full Pascal row `[Nat.choose n 0, ..., Nat.choose n n]` computed in `O(n)` multiplications. -/
def fastChooseRow (n : ℕ) : List ℕ :=
  fastChooseRowAux n n 0 1 [1]

lemma fastChooseRowAux_eq (n : ℕ) : ∀ (steps i : ℕ) (acc : List ℕ),
    fastChooseRowAux n steps i (Nat.choose n i) acc =
      acc.reverse ++ (List.range steps).map (fun j => Nat.choose n (i + 1 + j))
  | 0, i, acc => by simp [fastChooseRowAux]
  | steps + 1, i, acc => by
    unfold fastChooseRowAux
    have hstep : Nat.choose n i * (n - i) / (i + 1) = Nat.choose n (i + 1) := by
      have hmul := Nat.choose_succ_right_eq n i
      have h1 : Nat.choose n i * (n - i) = Nat.choose n (i + 1) * (i + 1) := by
        simpa [Nat.mul_comm] using hmul.symm
      rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos i)]
    rw [hstep, fastChooseRowAux_eq n steps (i + 1) (Nat.choose n (i + 1) :: acc)]
    rw [List.reverse_cons, List.append_assoc, List.range_succ_eq_map]
    simp [Nat.add_comm, Nat.add_left_comm]

theorem fastChooseRow_eq (n : ℕ) :
    fastChooseRow n = (List.range (n + 1)).map (Nat.choose n) := by
  unfold fastChooseRow
  have h := fastChooseRowAux_eq n n 0 [1]
  simp only [Nat.choose_zero_right, List.reverse_singleton, List.singleton_append] at h
  rw [h, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [Function.comp_def, Nat.add_comm]

theorem fastChooseRow_length (n : ℕ) : (fastChooseRow n).length = n + 1 := by
  rw [fastChooseRow_eq, List.length_map, List.length_range]

theorem fastChooseRow_getD (n k : ℕ) : (fastChooseRow n).getD k 0 = Nat.choose n k := by
  rw [fastChooseRow_eq]
  by_cases hk : k < n + 1
  · simp [List.getD_eq_getElem?_getD, hk]
  · have hgt : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp [List.getD_eq_getElem?_getD, hk]

end HqcDfr
