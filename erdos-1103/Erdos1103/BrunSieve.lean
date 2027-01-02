import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Erdos1103

/-- Exact alternating binomial sum identity. -/
theorem alternating_binom_sum (m k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) =
      if m = 0 then 1 else (-1 : ℤ) ^ k * (Nat.choose (m - 1) k : ℤ) := by
  induction k with
  | zero =>
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hm : m = 0
    · simp [hm, Nat.choose_eq_zero_of_lt (Nat.succ_pos k)]
    · simp only [hm, ↓reduceIte]
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)).symm
      rw [hm_eq, Nat.choose_succ_succ]
      push_cast
      ring

/-- Brun's pure lower-bound sieve (odd cutoff 2r - 1). -/
theorem brun_lower_bound (m r : ℕ) :
    ∑ j ∈ Finset.range (2 * r), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) ≤
      if m = 0 then (1 : ℤ) else 0 := by
  cases r with
  | zero =>
    split_ifs <;> simp
  | succ r =>
    have hidx : 2 * (r + 1) = (2 * r + 1) + 1 := by ring
    rw [hidx, alternating_binom_sum]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hodd : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hodd]
      have : (0 : ℤ) ≤ (Nat.choose (m - 1) (2 * r + 1) : ℤ) := Nat.cast_nonneg _
      linarith

/-- Brun's pure upper-bound sieve (even cutoff 2r). -/
theorem brun_upper_bound (m r : ℕ) :
    (if m = 0 then (1 : ℤ) else 0) ≤
      ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) := by
  rw [alternating_binom_sum]
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have heven : (-1 : ℤ) ^ (2 * r) = 1 := by
      rw [pow_mul]; norm_num
    rw [heven, one_mul]
    exact Nat.cast_nonneg _

/-- Subset-sum form of the alternating binomial sum over a finite set T. -/
lemma sum_powerset_lt_eq_binom {α : Type*} [DecidableEq α] (T : Finset α) (K : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card < K), (-1 : ℤ) ^ S.card =
      ∑ j ∈ Finset.range K, (-1 : ℤ) ^ j * (Nat.choose T.card j : ℤ) := by
  have hpart :
      T.powerset.filter (fun S => S.card < K) =
        (Finset.range K).biUnion (fun j => T.powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hlt⟩; exact ⟨S.card, hlt, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, hcard⟩; exact ⟨hsub, hcard ▸ hj⟩
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    calc ∑ S ∈ T.powersetCard j, (-1 : ℤ) ^ S.card
        = ∑ _S ∈ T.powersetCard j, (-1 : ℤ) ^ j := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [(Finset.mem_powersetCard.mp hS).2]
      _ = ((T.powersetCard j).card : ℤ) * (-1 : ℤ) ^ j := by simp
      _ = (-1 : ℤ) ^ j * (Nat.choose T.card j : ℤ) := by
          rw [Finset.card_powersetCard, mul_comm]
  · intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

/-- Brun's pure lower bound in Finset subset-sum form. -/
theorem brun_finset_lower {α : Type*} [DecidableEq α] (T : Finset α) (r : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card < 2 * r), (-1 : ℤ) ^ S.card ≤
      if T = ∅ then (1 : ℤ) else 0 := by
  rw [sum_powerset_lt_eq_binom]
  simpa [Finset.card_eq_zero] using brun_lower_bound T.card r

/-- Brun's pure upper bound in Finset subset-sum form. -/
theorem brun_finset_upper {α : Type*} [DecidableEq α] (T : Finset α) (r : ℕ) :
    (if T = ∅ then (1 : ℤ) else 0) ≤
      ∑ S ∈ T.powerset.filter (fun S => S.card < 2 * r + 1), (-1 : ℤ) ^ S.card := by
  rw [sum_powerset_lt_eq_binom]
  simpa [Finset.card_eq_zero] using brun_upper_bound T.card r

end Erdos1103
