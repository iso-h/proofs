/-
  Erdos158Greedy.lean
  Generalized Stöhr lower bound for maximal / greedy `B₂[g]` sets in `Finset.range N`.

  Main results:
    - `two_mul_card_unordered_pairs`: `2 * |{(a, b) ∈ A × A : a ≤ b}| = |A| * (|A| + 1)`
    - `card_satSums_mul_le`: `g * |satSums A N g| ≤ |{(a, b) ∈ A × A : a ≤ b}|`
    - `two_mul_g_mul_card_satSums_le`: `2 * g * |satSums A N g| ≤ |A| * (|A| + 1)`
    - `card_unorderedSumReps_insert_le`: adding `x` raises any sum's representation count by at most `1`
    - `rejected_mem_blocking`: every rejected `x ∈ range N \ A` satisfies `2x ∈ satSums` or `x + a ∈ satSums`
    - `card_rejected_le`: `|range N \ A| ≤ (|A| + 1) * |satSums A N g|`
    - `generalized_stohr_greedy_b2g_lb`: `2 * g * (N - |A|) ≤ |A| * (|A| + 1)²`
    - `stohr_greedy_sidon_lb` (`g = 1`): `2 * (N - |A|) ≤ |A| * (|A| + 1)²`
    - `greedy_b2g_unbounded`: `2 * g * N ≤ |A| * (|A| + 1)² + 2 * g * |A|`

  Target: leanprover/lean4:v4.38.0-rc2 + Mathlib `v4.38.0-rc2`
  Status: Drafted locally with zero `sorry`s (awaiting CI compilation).
-/

import Defs

namespace Erdos158Greedy

open Finset
open scoped BigOperators
open Erdos158.N

/-! ### 1. Core Definitions -/

/-- Unordered-pair representations `(a, b) ∈ A × A` of `s` with `a ≤ b`. -/
def unorderedSumReps (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)

/-- `A` is a `B₂[g]` set (unordered representation form):
every sum `s : ℕ` has at most `g` representations `a + b = s` with `a, b ∈ A`, `a ≤ b`. -/
def IsB2gUnordered (A : Finset ℕ) (g : ℕ) : Prop :=
  ∀ s : ℕ, (unorderedSumReps A s).card ≤ g

/-- Sums in `Finset.range (2 * N)` saturated with exactly `g` unordered representations in `A`. -/
def satSums (A : Finset ℕ) (N g : ℕ) : Finset ℕ :=
  (Finset.range (2 * N)).filter (fun s => (unorderedSumReps A s).card = g)

/-- `A` is a maximal (inclusion-maximal / greedy) `B₂[g]` subset of `Finset.range N`. -/
def IsMaximalB2g (A : Finset ℕ) (N g : ℕ) : Prop :=
  A ⊆ Finset.range N ∧
  IsB2gUnordered A g ∧
  ∀ x ∈ Finset.range N, x ∉ A → ¬ IsB2gUnordered (insert x A) g

/-! ### 2. Counting Unordered Pairs and Saturated Sums -/

/-- Exact count of unordered pairs (with diagonal) in `A`:
`2 * |{(a, b) ∈ A × A : a ≤ b}| = |A| * (|A| + 1)`. -/
lemma two_mul_card_unordered_pairs (A : Finset ℕ) :
    2 * ((A ×ˢ A).filter (fun p => p.1 ≤ p.2)).card = A.card * (A.card + 1) := by
  classical
  set P_lt := (A ×ˢ A).filter (fun p => p.1 < p.2)
  set P_eq := (A ×ˢ A).filter (fun p => p.1 = p.2)
  set P_gt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  set P_le := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  have hle_union : P_le = P_lt ∪ P_eq := by
    ext ⟨a, b⟩
    simp only [P_le, P_lt, P_eq, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨hp, hle⟩
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, le_of_lt h⟩
      · exact ⟨hp, le_of_eq h⟩
  have hle_disj : Disjoint P_lt P_eq := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P_lt, P_eq, mem_filter, mem_product] at h1 h2
    omega
  have hle_card : P_le.card = P_lt.card + P_eq.card := by
    rw [hle_union, Finset.card_union_of_disjoint hle_disj]
  have hall_union : A ×ˢ A = P_le ∪ P_gt := by
    ext ⟨a, b⟩
    simp only [P_le, P_gt, mem_union, mem_filter, mem_product]
    constructor
    · intro hp
      rcases le_or_gt a b with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hall_disj : Disjoint P_le P_gt := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P_le, P_gt, mem_filter, mem_product] at h1 h2
    omega
  have hall_card : A.card * A.card = P_le.card + P_gt.card := by
    rw [← Finset.card_product, hall_union, Finset.card_union_of_disjoint hall_disj]
  have hgt_eq_lt : P_gt.card = P_lt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [P_gt, P_lt, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      have hp := Prod.mk.inj h
      exact Prod.ext hp.2 hp.1
    · rintro ⟨a, b⟩ h
      refine ⟨(b, a), ?_, rfl⟩
      simp only [P_gt, P_lt, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  have heq_card : P_eq.card = A.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [P_eq, mem_filter, mem_product] at h
      exact h.1.1
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [P_eq, mem_filter, mem_product] at h1 h2
      exact Prod.ext heq (by omega)
    · intro a ha
      refine ⟨(a, a), ?_, rfl⟩
      simp only [P_eq, mem_filter, mem_product]
      exact ⟨⟨ha, ha⟩, rfl⟩
  linarith

/-- Each saturated sum contributes `g` distinct unordered pairs `(a, b) ∈ A × A` with `a ≤ b`. -/
lemma card_satSums_mul_le (A : Finset ℕ) (N g : ℕ) :
    g * (satSums A N g).card ≤ ((A ×ˢ A).filter (fun p => p.1 ≤ p.2)).card := by
  classical
  set P := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  have hsub : (satSums A N g).biUnion (fun s => unorderedSumReps A s) ⊆ P := by
    rintro ⟨a, b⟩ h
    simp only [mem_biUnion, unorderedSumReps, P, mem_filter, mem_product] at h ⊢
    obtain ⟨_, _, hp, hle, _⟩ := h
    exact ⟨hp, hle⟩
  have hdisj : Set.PairwiseDisjoint (satSums A N g : Set ℕ) (fun s => unorderedSumReps A s) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [unorderedSumReps, mem_filter, mem_product] at h1 h2
    omega
  calc g * (satSums A N g).card
      = ∑ _s ∈ satSums A N g, g := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ s ∈ satSums A N g, (unorderedSumReps A s).card := by
        refine Finset.sum_congr rfl fun s hs => ?_
        exact (Finset.mem_filter.mp hs).2.symm
    _ = ((satSums A N g).biUnion (fun s => unorderedSumReps A s)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ P.card := Finset.card_le_card hsub

/-- Cleared-denominator saturated-sum upper bound:
`2 * g * |satSums A N g| ≤ |A| * (|A| + 1)`. -/
lemma two_mul_g_mul_card_satSums_le (A : Finset ℕ) (N g : ℕ) :
    2 * g * (satSums A N g).card ≤ A.card * (A.card + 1) := by
  have h1 := card_satSums_mul_le A N g
  have h2 := two_mul_card_unordered_pairs A
  calc 2 * g * (satSums A N g).card
      = 2 * (g * (satSums A N g).card) := by ring
    _ ≤ 2 * ((A ×ˢ A).filter (fun p => p.1 ≤ p.2)).card := Nat.mul_le_mul_left 2 h1
    _ = A.card * (A.card + 1) := h2

/-! ### 3. Rejection / Blocking Argument -/

/-- Inserting a single element `x` increases the unordered representation count of any fixed sum `s`
by at most `1`. -/
lemma card_unorderedSumReps_insert_le (A : Finset ℕ) (x s : ℕ) :
    (unorderedSumReps (insert x A) s).card ≤ (unorderedSumReps A s).card + 1 := by
  classical
  set q : ℕ × ℕ := if 2 * x ≤ s then (x, s - x) else (s - x, x)
  have hsub : unorderedSumReps (insert x A) s ⊆ insert q (unorderedSumReps A s) := by
    rintro ⟨a, b⟩ h
    simp only [unorderedSumReps, mem_filter, mem_product, mem_insert] at h ⊢
    obtain ⟨⟨ha, hb⟩, hle, hsum⟩ := h
    rcases ha with rfl | haA
    · left
      have hcond : 2 * x ≤ s := by omega
      simp only [q, if_pos hcond, Prod.mk.injEq]
      exact ⟨rfl, by omega⟩
    · rcases hb with rfl | hbA
      · left
        by_cases hcond : 2 * x ≤ s
        · simp only [q, if_pos hcond, Prod.mk.injEq]
          exact ⟨by omega, by omega⟩
        · simp only [q, if_neg hcond, Prod.mk.injEq]
          exact ⟨by omega, rfl⟩
      · right
        exact ⟨⟨haA, hbA⟩, hle, hsum⟩
  calc (unorderedSumReps (insert x A) s).card
      ≤ (insert q (unorderedSumReps A s)).card := Finset.card_le_card hsub
    _ ≤ (unorderedSumReps A s).card + 1 := Finset.card_insert_le _ _

/-- Every rejected element `x ∈ Finset.range N \ A` is blocked by a saturated sum:
either `2 * x ∈ satSums A N g` or `∃ a ∈ A, ∃ s ∈ satSums A N g, x + a = s`. -/
lemma rejected_mem_blocking {A : Finset ℕ} {N g x : ℕ}
    (hsub : A ⊆ Finset.range N) (hB : IsB2gUnordered A g)
    (hxN : x ∈ Finset.range N) (_hxA : x ∉ A)
    (hnot : ¬ IsB2gUnordered (insert x A) g) :
    2 * x ∈ satSums A N g ∨ ∃ a ∈ A, ∃ s ∈ satSums A N g, x + a = s := by
  classical
  unfold IsB2gUnordered at hnot
  push Not at hnot
  obtain ⟨s, hs_gt⟩ := hnot
  have hle_g : (unorderedSumReps A s).card ≤ g := hB s
  have hinc : (unorderedSumReps (insert x A) s).card ≤ (unorderedSumReps A s).card + 1 :=
    card_unorderedSumReps_insert_le A x s
  have hsat_eq : (unorderedSumReps A s).card = g := by omega
  have hnot_sub : ¬ unorderedSumReps (insert x A) s ⊆ unorderedSumReps A s := by
    intro hss
    have hc := Finset.card_le_card hss
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨⟨a, b⟩, hab_ins, hab_not⟩ := hnot_sub
  simp only [unorderedSumReps, mem_filter, mem_product, mem_insert] at hab_ins hab_not
  obtain ⟨⟨ha, hb⟩, hle, hsum⟩ := hab_ins
  have hx_lt : x < N := Finset.mem_range.mp hxN
  have ha_lt : a < N := by
    rcases ha with rfl | haA
    · exact hx_lt
    · exact Finset.mem_range.mp (hsub haA)
  have hb_lt : b < N := by
    rcases hb with rfl | hbA
    · exact hx_lt
    · exact Finset.mem_range.mp (hsub hbA)
  have hs_sat : s ∈ satSums A N g := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsat_eq⟩
  rcases ha with rfl | haA
  · rcases hb with rfl | hbA
    · left
      have : 2 * x = s := by omega
      rwa [this]
    · right
      exact ⟨b, hbA, s, hs_sat, hsum⟩
  · rcases hb with rfl | hbA
    · right
      exact ⟨a, haA, s, hs_sat, by omega⟩
    · exfalso
      exact hab_not ⟨⟨haA, hbA⟩, hle, hsum⟩

/-- Upper bound on rejected elements via the explicit blocking set:
`|Finset.range N \ A| ≤ (|A| + 1) * |satSums A N g|`. -/
lemma card_rejected_le {A : Finset ℕ} {N g : ℕ} (hmax : IsMaximalB2g A N g) :
    (Finset.range N \ A).card ≤ (A.card + 1) * (satSums A N g).card := by
  classical
  set block :=
    (satSums A N g).image (· / 2) ∪
    (A ×ˢ satSums A N g).image (fun p => p.2 - p.1)
  have hsub : Finset.range N \ A ⊆ block := by
    intro x hx
    have hxN : x ∈ Finset.range N := (Finset.mem_sdiff.mp hx).1
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
    have hblk := rejected_mem_blocking hmax.1 hmax.2.1 hxN hxA (hmax.2.2 x hxN hxA)
    simp only [block, mem_union, mem_image, mem_product]
    rcases hblk with h2x | ⟨a, ha, s, hs, hsum⟩
    · left
      exact ⟨2 * x, h2x, by omega⟩
    · right
      exact ⟨(a, s), ⟨ha, hs⟩, by omega⟩
  calc (Finset.range N \ A).card
      ≤ block.card := Finset.card_le_card hsub
    _ ≤ ((satSums A N g).image (· / 2)).card +
          ((A ×ˢ satSums A N g).image (fun p => p.2 - p.1)).card := Finset.card_union_le _ _
    _ ≤ (satSums A N g).card + (A ×ˢ satSums A N g).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = (satSums A N g).card + A.card * (satSums A N g).card := by rw [Finset.card_product]
    _ = (A.card + 1) * (satSums A N g).card := by ring

/-! ### 4. Main Theorems -/

/-- **Generalized Stöhr Lower Bound for Maximal / Greedy `B₂[g]` Sets:**
for any inclusion-maximal `B₂[g]` subset `A ⊆ Finset.range N`,
`2 * g * (N - |A|) ≤ |A| * (|A| + 1)²`. -/
theorem generalized_stohr_greedy_b2g_lb (A : Finset ℕ) (N g : ℕ)
    (hmax : IsMaximalB2g A N g) :
    2 * g * (N - A.card) ≤ A.card * (A.card + 1) ^ 2 := by
  have hdiff : (Finset.range N \ A).card = N - A.card := by
    have hu : (Finset.range N \ A) ∪ A = Finset.range N := Finset.sdiff_union_of_subset hmax.1
    have hd : Disjoint (Finset.range N \ A) A := Finset.sdiff_disjoint
    have hc := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_range] at hc
    omega
  have hrej : N - A.card ≤ (A.card + 1) * (satSums A N g).card := by
    rw [← hdiff]
    exact card_rejected_le hmax
  have hsat := two_mul_g_mul_card_satSums_le A N g
  calc 2 * g * (N - A.card)
      ≤ 2 * g * ((A.card + 1) * (satSums A N g).card) := Nat.mul_le_mul_left (2 * g) hrej
    _ = (A.card + 1) * (2 * g * (satSums A N g).card) := by ring
    _ ≤ (A.card + 1) * (A.card * (A.card + 1)) := Nat.mul_le_mul_left (A.card + 1) hsat
    _ = A.card * (A.card + 1) ^ 2 := by ring

/-- **Stöhr's Lower Bound for Maximal / Greedy Sidon Sets (`g = 1`):**
`2 * (N - |A|) ≤ |A| * (|A| + 1)²`. -/
theorem stohr_greedy_sidon_lb (A : Finset ℕ) (N : ℕ)
    (hmax : IsMaximalB2g A N 1) :
    2 * (N - A.card) ≤ A.card * (A.card + 1) ^ 2 := by
  have h := generalized_stohr_greedy_b2g_lb A N 1 hmax
  simpa using h

/-- **Cleared-Denominator Unboundedness Corollary:**
for any maximal `B₂[g]` subset `A ⊆ Finset.range N`,
`2 * g * N ≤ |A| * (|A| + 1)² + 2 * g * |A|`. -/
theorem greedy_b2g_unbounded (A : Finset ℕ) (N g : ℕ)
    (hmax : IsMaximalB2g A N g) :
    2 * g * N ≤ A.card * (A.card + 1) ^ 2 + 2 * g * A.card := by
  have h := generalized_stohr_greedy_b2g_lb A N g hmax
  have hcard : A.card ≤ N := by
    simpa [Finset.card_range] using Finset.card_le_card hmax.1
  have hadd : 2 * g * (N - A.card) + 2 * g * A.card = 2 * g * N := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hcard]
  omega

end Erdos158Greedy
