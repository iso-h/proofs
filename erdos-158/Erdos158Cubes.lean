import Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

open Erdos158 (two_mul_choose_two)
open Erdos158.N (unorderedSumReps strictPairs posDiffs fiber)
open Erdos158.N.Unordered (IsB22 IsSidon diffCount)

/-!
# Theorem 24: Dyadic Shell-Pair Partition, Multiplicity-3 Threshold,
# Triangle-Free Rectangle Graph / Punctured 3-Cube Lock, and U₁-Conflict Isolation

Standalone Lean 4 formalization for Erdős Problem #158:
1. **Section 1:** Exact dyadic shell-pair partition identity for `M₂(j)`.
2. **Section 2:** Exact Multiplicity-3 threshold identity, hard `sat ≤ 1/2` cap when
   `max_d r(d) ≤ 2`, and exact `|U₁^{nd}| = N₁ + N₂` identity when `max_d r(d) ≤ 3`.
3. **Section 3:** Unconditional triangle-free rectangle graph `G_a`, Hilbert 3-cube
   (product-depth ≤ 2) obstruction, and punctured 3-cube bound `|(R + t) ∩ A| ≤ 2`.
4. **Section 4:** `U₁`-conflict graph independence of disjoint extensions `A₁` and
   exact zero-`U₁`-conflict (isolated-vertex) theorem for zero-carry Sidon products.
-/

namespace Erdos158Cubes

open scoped BigOperators

/-! ### Core Definitions & Elementary Helpers -/

def sumSet (A : Finset ℕ) : Finset ℕ :=
  A.biUnion (fun a => A.image (fun b => a + b))

def fiberPairs (A : Finset ℕ) (d : ℕ) : Finset (ℕ × ℕ) :=
  strictPairs (fiber A d)

def satSums (A : Finset ℕ) : Finset ℕ :=
  (sumSet A).filter (fun s => (unorderedSumReps A s).card = 2)

def u1Sums (A : Finset ℕ) : Finset ℕ :=
  (sumSet A).filter (fun s => (unorderedSumReps A s).card = 1)

def uniqueNonDiagSums (A : Finset ℕ) : Finset ℕ :=
  (sumSet A).filter (fun s =>
    (unorderedSumReps A s).card = 1 ∧ ∃ p ∈ unorderedSumReps A s, p.1 < p.2)

def mkOrderedPair (x y : ℕ) : ℕ × ℕ :=
  (min x y, max x y)

private lemma mkOrderedPair_mem_unorderedSumReps {A : Finset ℕ} {x y s : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hs : x + y = s) :
    mkOrderedPair x y ∈ unorderedSumReps A s := by
  simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product, mkOrderedPair]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨⟨hx, hy⟩, h, hs⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨⟨hy, hx⟩, h, by omega⟩

private lemma mkOrderedPair_eq_iff (x y u v : ℕ) :
    mkOrderedPair x y = mkOrderedPair u v ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [mkOrderedPair, Prod.mk.injEq]
  omega

private lemma mem_pair_of_card_le_two {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : S.card ≤ 2) {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) :
    z = x ∨ z = y := by
  by_contra h
  have hzx : z ≠ x := fun h' => h (Or.inl h')
  have hzy : z ≠ y := fun h' => h (Or.inr h')
  have hsub : ({x, y} : Finset α) ⊆ S.erase z := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_erase]
    rcases hw with rfl | rfl
    · exact ⟨hzx.symm, hx⟩
    · exact ⟨hzy.symm, hy⟩
  have h2 : 2 ≤ (S.erase z).card := by
    rw [← Finset.card_pair hxy]
    exact Finset.card_le_card hsub
  have hlt : (S.erase z).card < S.card := Finset.card_erase_lt_of_mem hz
  omega

private lemma not_three_unordered_pairs {A : Finset ℕ} (hA : IsB22 A)
    {a₁ b₁ a₂ b₂ a₃ b₃ s : ℕ}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (hs₁ : a₁ + b₁ = s)
    (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A) (hs₂ : a₂ + b₂ = s)
    (ha₃ : a₃ ∈ A) (hb₃ : b₃ ∈ A) (hs₃ : a₃ + b₃ = s)
    (h12 : mkOrderedPair a₁ b₁ ≠ mkOrderedPair a₂ b₂)
    (h13 : mkOrderedPair a₁ b₁ ≠ mkOrderedPair a₃ b₃)
    (h23 : mkOrderedPair a₂ b₂ ≠ mkOrderedPair a₃ b₃) : False := by
  have hm₁ := mkOrderedPair_mem_unorderedSumReps ha₁ hb₁ hs₁
  have hm₂ := mkOrderedPair_mem_unorderedSumReps ha₂ hb₂ hs₂
  have hm₃ := mkOrderedPair_mem_unorderedSumReps ha₃ hb₃ hs₃
  rcases mem_pair_of_card_le_two (hA s) hm₁ hm₂ hm₃ h12 with h | h
  · exact h13 h.symm
  · exact h23 h.symm

private lemma card_partition_three {α : Type*} [DecidableEq α] (s : Finset α)
    (p₁ p₂ p₃ : α → Prop) [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃]
    (h12 : ∀ x ∈ s, ¬ (p₁ x ∧ p₂ x))
    (h13 : ∀ x ∈ s, ¬ (p₁ x ∧ p₃ x))
    (h23 : ∀ x ∈ s, ¬ (p₂ x ∧ p₃ x))
    (hcov : ∀ x ∈ s, p₁ x ∨ p₂ x ∨ p₃ x) :
    s.card = (s.filter p₁).card + (s.filter p₂).card + (s.filter p₃).card := by
  have hd12 : Disjoint (s.filter p₁) (s.filter p₂) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter] at hx₁ hx₂
    exact h12 x hx₁.1 ⟨hx₁.2, hx₂.2⟩
  have hd12_3 : Disjoint (s.filter p₁ ∪ s.filter p₂) (s.filter p₃) := by
    rw [Finset.disjoint_left]
    intro x hx₁₂ hx₃
    simp only [Finset.mem_union, Finset.mem_filter] at hx₁₂ hx₃
    rcases hx₁₂ with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact h13 x hx₃.1 ⟨h1, hx₃.2⟩
    · exact h23 x hx₃.1 ⟨h2, hx₃.2⟩
  have hunion : (s.filter p₁ ∪ s.filter p₂) ∪ s.filter p₃ = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hcov x hx with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inr ⟨hx, h3⟩
  calc s.card
      = ((s.filter p₁ ∪ s.filter p₂) ∪ s.filter p₃).card := by rw [hunion]
    _ = (s.filter p₁ ∪ s.filter p₂).card + (s.filter p₃).card :=
        Finset.card_union_of_disjoint hd12_3
    _ = (s.filter p₁).card + (s.filter p₂).card + (s.filter p₃).card := by
        rw [Finset.card_union_of_disjoint hd12]

private lemma card_eq_sum_filter_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ x ∈ s, f x ∈ t) :
    s.card = t.sum (fun b => (s.filter (fun x => f x = b)).card) := by
  have hdisj : (t : Set β).PairwiseDisjoint (fun b => s.filter (fun x => f x = b)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint (s.filter (fun x => f x = b₁)) (s.filter (fun x => f x = b₂))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hunion : t.biUnion (fun b => s.filter (fun x => f x = b)) = s := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hx, _⟩; exact hx
    · intro hx; exact ⟨f x, hf x hx, hx, rfl⟩
  calc s.card
      = (t.biUnion (fun b => s.filter (fun x => f x = b))).card := by rw [hunion]
    _ = t.sum (fun b => (s.filter (fun x => f x = b)).card) := Finset.card_biUnion hdisj

lemma card_strictPairs (A : Finset ℕ) : (strictPairs A).card = A.card.choose 2 := by
  have hpart := card_partition_three (A ×ˢ A)
    (fun p => p.1 < p.2) (fun p => p.2 < p.1) (fun p => p.1 = p.2)
    (by intro p _; omega) (by intro p _; omega) (by intro p _; omega)
    (by intro p _; omega)
  have hgt : ((A ×ˢ A).filter (fun p => p.2 < p.1)).card = (strictPairs A).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [strictPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro p hp
      simp only [strictPairs, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have heq : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter] at hp₁ hp₂
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only at h hp₁ hp₂
      subst h
      exact Prod.ext rfl (hp₁.2.symm.trans hp₂.2)
    · intro a ha
      exact ⟨(a, a), by simp [ha], rfl⟩
  have hprod : (A ×ˢ A).card = A.card * A.card := Finset.card_product A A
  have hsum : A.card * A.card = 2 * (strictPairs A).card + A.card := by
    rw [← hprod, hpart, hgt, heq]
    change (strictPairs A).card + (strictPairs A).card + A.card = _
    omega
  have hch := two_mul_choose_two A.card
  cases hk : A.card with
  | zero =>
    rw [hk] at hsum hch
    omega
  | succ m =>
    rw [hk] at hsum hch
    simp only [Nat.add_sub_cancel] at hch
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

lemma card_fiberPairs (A : Finset ℕ) (d : ℕ) :
    (fiberPairs A d).card = (diffCount A d).choose 2 :=
  card_strictPairs (fiber A d)

lemma mem_posDiffs_iff {A : Finset ℕ} {d : ℕ} :
    d ∈ posDiffs A ↔ 0 < d ∧ ∃ a ∈ A, a + d ∈ A := by
  simp only [posDiffs, strictPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    have hba : a + (b - a) = b := by omega
    refine ⟨by omega, a, ha, ?_⟩
    rw [hba]; exact hb
  · rintro ⟨hd, a, ha, had⟩
    exact ⟨(a, a + d), ⟨⟨ha, had⟩, by omega⟩, by omega⟩

lemma mem_sumSet_of_mem {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    a + b ∈ sumSet A := by
  simp only [sumSet, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨a, ha, b, hb, rfl⟩

/-! ### Uniqueness Lemmas for 3-APs and Rectangles in `B₂[2]` Sets -/

lemma b22_threeAP_unique {A : Finset ℕ} (hA : IsB22 A)
    {a d a' d' : ℕ}
    (hd : 0 < d) (ha : a ∈ A) (ha1 : a + d ∈ A) (ha2 : a + 2 * d ∈ A)
    (hd' : 0 < d') (ha' : a' ∈ A) (_ha1' : a' + d' ∈ A) (ha2' : a' + 2 * d' ∈ A)
    (hs : 2 * (a + d) = 2 * (a' + d')) :
    a = a' ∧ d = d' := by
  have hm1 : (a, a + 2 * d) ∈ unorderedSumReps A (2 * (a + d)) := by
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, ha2⟩, by omega, by omega⟩
  have hm2 : (a + d, a + d) ∈ unorderedSumReps A (2 * (a + d)) := by
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha1, ha1⟩, le_rfl, by omega⟩
  have hne : (a, a + 2 * d) ≠ (a + d, a + d) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have hm1' : (a', a' + 2 * d') ∈ unorderedSumReps A (2 * (a + d)) := by
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha', ha2'⟩, by omega, by omega⟩
  rcases mem_pair_of_card_le_two (hA (2 * (a + d))) hm1 hm2 hm1' hne with h | h
  · simp only [Prod.mk.injEq] at h
    omega
  · simp only [Prod.mk.injEq] at h
    omega

lemma b22_rect_unique {A : Finset ℕ} (hA : IsB22 A)
    {a d₁ d₂ a' d₁' d₂' : ℕ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (ha : a ∈ A) (ha1 : a + d₁ ∈ A) (ha2 : a + d₂ ∈ A) (ha12 : a + d₁ + d₂ ∈ A)
    (hd₁' : 0 < d₁') (hd₁₂' : d₁' < d₂')
    (ha' : a' ∈ A) (ha1' : a' + d₁' ∈ A) (ha2' : a' + d₂' ∈ A) (ha12' : a' + d₁' + d₂' ∈ A)
    (hs : 2 * a + d₁ + d₂ = 2 * a' + d₁' + d₂') :
    a = a' ∧ d₁ = d₁' ∧ d₂ = d₂' := by
  have hm1 : (a, a + d₁ + d₂) ∈ unorderedSumReps A (2 * a + d₁ + d₂) := by
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, ha12⟩, by omega, by omega⟩
  have hm2 : (a + d₁, a + d₂) ∈ unorderedSumReps A (2 * a + d₁ + d₂) := by
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha1, ha2⟩, by omega, by omega⟩
  have hne : (a, a + d₁ + d₂) ≠ (a + d₁, a + d₂) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have hm1' : (a', a' + d₁' + d₂') ∈ unorderedSumReps A (2 * a + d₁ + d₂) := by
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha', ha12'⟩, by omega, by omega⟩
  have hm2' : (a' + d₁', a' + d₂') ∈ unorderedSumReps A (2 * a + d₁ + d₂) := by
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha1', ha2'⟩, by omega, by omega⟩
  rcases mem_pair_of_card_le_two (hA (2 * a + d₁ + d₂)) hm1 hm2 hm1' hne with h1 | h1 <;>
  rcases mem_pair_of_card_le_two (hA (2 * a + d₁ + d₂)) hm1 hm2 hm2' hne with h2 | h2 <;>
  · simp only [Prod.mk.injEq] at h1 h2
    omega


/-!
### Translation uniqueness for a fixed non-square rectangle

Unlike `b22_rect_unique`, this statement does not assume that the two
rectangles have the same midpoint.  It is the form needed for the
fixed-horizontal-displacement excess charging argument.
-/

private lemma b22_rect_translate_ordered {A : Finset ℕ} (hA : IsB22 A)
    {a a' q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hqd : q ≠ d) (haa' : a < a')
    (ha : a ∈ A) (haq : a + q ∈ A) (had : a + d ∈ A)
    (_haqd : a + q + d ∈ A)
    (_ha' : a' ∈ A) (ha'q : a' + q ∈ A) (ha'd : a' + d ∈ A)
    (ha'qd : a' + q + d ∈ A) : False := by
  let s := a + a' + q + d
  have hm₁ : mkOrderedPair a (a' + q + d) ∈ unorderedSumReps A s :=
    mkOrderedPair_mem_unorderedSumReps ha ha'qd (by dsimp [s]; omega)
  have hm₂ : mkOrderedPair (a + q) (a' + d) ∈ unorderedSumReps A s :=
    mkOrderedPair_mem_unorderedSumReps haq ha'd (by dsimp [s]; omega)
  have hm₃ : mkOrderedPair (a + d) (a' + q) ∈ unorderedSumReps A s :=
    mkOrderedPair_mem_unorderedSumReps had ha'q (by dsimp [s]; omega)
  have h₁₂ :
      mkOrderedPair a (a' + q + d) ≠ mkOrderedPair (a + q) (a' + d) := by
    intro h
    rcases (mkOrderedPair_eq_iff _ _ _ _).mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  have h₁₃ :
      mkOrderedPair a (a' + q + d) ≠ mkOrderedPair (a + d) (a' + q) := by
    intro h
    rcases (mkOrderedPair_eq_iff _ _ _ _).mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  have h₂₃ :
      mkOrderedPair (a + q) (a' + d) ≠ mkOrderedPair (a + d) (a' + q) := by
    intro h
    rcases (mkOrderedPair_eq_iff _ _ _ _).mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  have hs₁ : a + (a' + q + d) = s := by omega
  have hs₂ : (a + q) + (a' + d) = s := by omega
  have hs₃ : (a + d) + (a' + q) = s := by omega
  exact not_three_unordered_pairs hA ha ha'qd hs₁
    haq ha'd hs₂ had ha'q hs₃ h₁₂ h₁₃ h₂₃

/-- Two distinct translates of the same non-square rectangle cannot both
lie in a `B₂[2]` set.  No midpoint-alignment hypothesis is needed. -/
lemma b22_rect_translate_unique {A : Finset ℕ} (hA : IsB22 A)
    {a a' q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hqd : q ≠ d) (haa' : a ≠ a')
    (ha : a ∈ A) (haq : a + q ∈ A) (had : a + d ∈ A)
    (haqd : a + q + d ∈ A)
    (ha' : a' ∈ A) (ha'q : a' + q ∈ A) (ha'd : a' + d ∈ A)
    (ha'qd : a' + q + d ∈ A) : False := by
  rcases lt_or_gt_of_ne haa' with hlt | hgt
  · exact b22_rect_translate_ordered hA hq hd hqd hlt
      ha haq had haqd ha' ha'q ha'd ha'qd
  · exact b22_rect_translate_ordered hA hq hd hqd hgt
      ha' ha'q ha'd ha'qd ha haq had haqd


/-!
### Finite excess-incidence pigeonhole principle

For each index, remove the least element of its nonempty remainder fiber.
The remaining elements are the excess incidences. If their offsets from
the removed minima are injective, they fit into the D possible offsets.
This isolates the finite counting step from the later block-specific
rectangle argument.
-/

def excessFiber (S : Finset ℕ) : Finset ℕ :=
  if h : S.Nonempty then S.erase (S.min' h) else ∅

def excessIncidences (B : Finset ℕ) (C : ℕ → Finset ℕ) :
    Finset (Σ b : ℕ, ℕ) :=
  B.sigma (fun b => excessFiber (C b))

def excessDifference (C : ℕ → Finset ℕ) (p : Σ b : ℕ, ℕ) : ℕ :=
  p.2 - (if h : (C p.1).Nonempty then (C p.1).min' h else 0)

lemma excessFiber_card (S : Finset ℕ) :
    (excessFiber S).card = S.card - (if S.Nonempty then 1 else 0) := by
  by_cases h : S.Nonempty
  · rw [excessFiber, dif_pos h]
    rw [Finset.card_erase_of_mem (Finset.min'_mem S h)]
    simp [h]
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [excessFiber, hS]

lemma excessIncidences_card_eq_sum (B : Finset ℕ) (C : ℕ → Finset ℕ) :
    (excessIncidences B C).card =
      B.sum (fun b => (C b).card - (if (C b).Nonempty then 1 else 0)) := by
  rw [excessIncidences, Finset.card_sigma]
  refine Finset.sum_congr rfl ?_
  intro b hb
  exact excessFiber_card (C b)

/-- If the normalized offsets from the minimum of each fiber are injective
on the excess incidences, then their total number is at most D - 1.
Every excess offset is positive and strictly smaller than D. -/
theorem excessIncidences_card_le
    (B : Finset ℕ) (C : ℕ → Finset ℕ) (D : ℕ)
    (hsub : ∀ b ∈ B, C b ⊆ Finset.range D)
    (hinj : ∀ b₁ b₂ h₁ h₂,
      b₁ ∈ B → b₂ ∈ B →
      h₁ ∈ excessFiber (C b₁) →
      h₂ ∈ excessFiber (C b₂) →
      excessDifference C ⟨b₁, h₁⟩ = excessDifference C ⟨b₂, h₂⟩ →
      b₁ = b₂ ∧ h₁ = h₂) :
    (excessIncidences B C).card ≤ D - 1 := by
  let E := excessIncidences B C
  have hmaps : ∀ p ∈ E, excessDifference C p ∈ Finset.Ico 1 D := by
    intro p hp
    simp only [E, excessIncidences, Finset.mem_sigma] at hp
    rcases hp with ⟨hb, hh⟩
    have hmem : p.2 ∈ C p.1 := by
      by_cases hne : (C p.1).Nonempty
      · have he : p.2 ∈ (C p.1).erase ((C p.1).min' hne) := by
          simpa [excessFiber, hne] using hh
        exact (Finset.mem_erase.mp he).2
      · simp [excessFiber, hne] at hh
    have hlt := hsub p.1 hb hmem
    simp only [Finset.mem_range] at hlt
    by_cases hne : (C p.1).Nonempty
    · have he : p.2 ∈ (C p.1).erase ((C p.1).min' hne) := by
        simpa [excessFiber, hne] using hh
      have hnot := (Finset.mem_erase.mp he).1
      have hmin := Finset.min'_le (C p.1) p.2 hmem
      simp only [excessDifference, dif_pos hne, Finset.mem_Ico]
      omega
    · simp [excessFiber, hne] at hh
  have hinjOn : Set.InjOn (excessDifference C) (E : Set (Σ b : ℕ, ℕ)) := by
    intro x hx y hy hxy
    rcases x with ⟨b₁, h₁⟩
    rcases y with ⟨b₂, h₂⟩
    simp only [E, excessIncidences, Finset.mem_coe, Finset.mem_sigma] at hx hy
    rcases hx with ⟨hb₁, hh₁⟩
    rcases hy with ⟨hb₂, hh₂⟩
    have h := hinj b₁ b₂ h₁ h₂ hb₁ hb₂ hh₁ hh₂ hxy
    rcases h with ⟨rfl, rfl⟩
    rfl
  have hle : E.card ≤ (Finset.Ico 1 D).card :=
    Finset.card_le_card_of_injOn (excessDifference C) hmaps hinjOn
  rw [Nat.card_Ico] at hle
  omega


/-- The common right-neighbors of two columns separated by q, in the
i-th D-block. -/
def horizontalPairHeights (A : Finset ℕ) (D q i : ℕ) : Finset ℕ :=
  (Finset.range D).filter (fun h =>
    D * i + h ∈ A ∧ D * i + h + q ∈ A)

/-- **Fixed-horizontal-displacement excess budget.**
For q ≥ D, each excess common-neighbor height determines a non-square
rectangle of horizontal side q and vertical side h - min(C i). Two
incidences with the same vertical side would give two translates of that
rectangle, which is impossible in a B₂[2] set. Hence there are at most
D - 1 excess incidences across all D-blocks. -/
theorem fixed_horizontal_excess_budget
    {A : Finset ℕ} (hA : IsB22 A)
    (D q : ℕ) (B : Finset ℕ) (hD : 0 < D) (hDq : D ≤ q) :
    (excessIncidences B (horizontalPairHeights A D q)).card
      ≤ D - 1 := by
  let C : ℕ → Finset ℕ := horizontalPairHeights A D q
  apply excessIncidences_card_le B C D
  · intro i hi h hh
    have htmp := hh
    simp only [C, horizontalPairHeights, Finset.mem_filter, Finset.mem_range] at htmp
    exact Finset.mem_range.mpr htmp.1
  · intro i j h k hi hj hh hk heq
    have hmem_i : h ∈ C i := by
      by_cases hne : (C i).Nonempty
      · have he : h ∈ (C i).erase ((C i).min' hne) := by
          simpa [excessFiber, hne] using hh
        exact (Finset.mem_erase.mp he).2
      · simp [excessFiber, hne] at hh
    have hmem_j : k ∈ C j := by
      by_cases hne : (C j).Nonempty
      · have he : k ∈ (C j).erase ((C j).min' hne) := by
          simpa [excessFiber, hne] using hk
        exact (Finset.mem_erase.mp he).2
      · simp [excessFiber, hne] at hk
    have hCi : (C i).Nonempty := ⟨h, hmem_i⟩
    have hCj : (C j).Nonempty := ⟨k, hmem_j⟩
    let mi : ℕ := (C i).min' hCi
    let mj : ℕ := (C j).min' hCj
    have hmi_mem : mi ∈ C i := by
      simpa [mi] using Finset.min'_mem (C i) hCi
    have hmj_mem : mj ∈ C j := by
      simpa [mj] using Finset.min'_mem (C j) hCj
    have hmi_le : mi ≤ h := by
      simpa [mi] using Finset.min'_le (C i) h hmem_i
    have hmj_le : mj ≤ k := by
      simpa [mj] using Finset.min'_le (C j) k hmem_j
    have hmi_ne : h ≠ mi := by
      have he : h ∈ (C i).erase mi := by
        simpa [excessFiber, hCi, mi] using hh
      exact (Finset.mem_erase.mp he).1
    have hmj_ne : k ≠ mj := by
      have he : k ∈ (C j).erase mj := by
        simpa [excessFiber, hCj, mj] using hk
      exact (Finset.mem_erase.mp he).1
    have hmi_lt : mi < D := by
      have htmp := hmi_mem
      simp only [C, horizontalPairHeights, Finset.mem_filter, Finset.mem_range] at htmp
      exact htmp.1
    have hmj_lt : mj < D := by
      have htmp := hmj_mem
      simp only [C, horizontalPairHeights, Finset.mem_filter, Finset.mem_range] at htmp
      exact htmp.1
    have hh_lt : h < D := by
      have htmp := hmem_i
      simp only [C, horizontalPairHeights, Finset.mem_filter, Finset.mem_range] at htmp
      exact htmp.1
    have hk_lt : k < D := by
      have htmp := hmem_j
      simp only [C, horizontalPairHeights, Finset.mem_filter, Finset.mem_range] at htmp
      exact htmp.1
    have hdiff : h - mi = k - mj := by
      simpa [excessDifference, C, mi, mj, hCi, hCj] using heq
    have hdpos : 0 < h - mi := by omega
    have hdlt : h - mi < D := by omega
    have hbase_i : D * i + mi ∈ A ∧ D * i + mi + q ∈ A := by
      have htmp := hmi_mem
      simp only [C, horizontalPairHeights, Finset.mem_filter, Finset.mem_range] at htmp
      exact htmp.2
    have htop_i : D * i + h ∈ A ∧ D * i + h + q ∈ A := by
      have htmp := hmem_i
      simp only [C, horizontalPairHeights, Finset.mem_filter, Finset.mem_range] at htmp
      exact htmp.2
    have hbase_j : D * j + mj ∈ A ∧ D * j + mj + q ∈ A := by
      have htmp := hmj_mem
      simp only [C, horizontalPairHeights, Finset.mem_filter, Finset.mem_range] at htmp
      exact htmp.2
    have htop_j : D * j + k ∈ A ∧ D * j + k + q ∈ A := by
      have htmp := hmem_j
      simp only [C, horizontalPairHeights, Finset.mem_filter, Finset.mem_range] at htmp
      exact htmp.2
    let a : ℕ := D * i + mi
    let a' : ℕ := D * j + mj
    let d : ℕ := h - mi
    have hqpos : 0 < q := by omega
    have hqd : q ≠ d := by omega
    have ha : a ∈ A := by simpa [a] using hbase_i.1
    have haq : a + q ∈ A := by simpa [a] using hbase_i.2
    have had : a + d ∈ A := by
      change D * i + mi + (h - mi) ∈ A
      have heq' : D * i + mi + (h - mi) = D * i + h := by omega
      rw [heq']
      exact htop_i.1
    have haqd : a + q + d ∈ A := by
      change D * i + mi + q + (h - mi) ∈ A
      have heq' : D * i + mi + q + (h - mi) = D * i + h + q := by omega
      rw [heq']
      exact htop_i.2
    have hd_eq_j : d = k - mj := by simpa [d] using hdiff
    have ha' : a' ∈ A := by simpa [a'] using hbase_j.1
    have haq' : a' + q ∈ A := by simpa [a'] using hbase_j.2
    have had' : a' + d ∈ A := by
      change D * j + mj + d ∈ A
      rw [hd_eq_j]
      have heq' : D * j + mj + (k - mj) = D * j + k := by omega
      rw [heq']
      exact htop_j.1
    have ha'qd : a' + q + d ∈ A := by
      change D * j + mj + q + d ∈ A
      rw [hd_eq_j]
      have heq' : D * j + mj + q + (k - mj) = D * j + k + q := by omega
      rw [heq']
      exact htop_j.2
    by_cases haa : a = a'
    · have hcoord : D * i + mi = D * j + mj := by simpa [a, a'] using haa
      have hij : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : D * i + D ≤ D * j := by
            calc
              D * i + D = D * (i + 1) := by rw [Nat.mul_succ]
              _ ≤ D * j := Nat.mul_le_mul_left D (Nat.succ_le_iff.mpr hlt)
          omega
        · have hstep : D * j + D ≤ D * i := by
            calc
              D * j + D = D * (j + 1) := by rw [Nat.mul_succ]
              _ ≤ D * i := Nat.mul_le_mul_left D (Nat.succ_le_iff.mpr hgt)
          omega
      subst j
      have hmi_mj : mi = mj := by omega
      have hh_k : h = k := by omega
      exact ⟨rfl, hh_k⟩
    · exact False.elim (b22_rect_translate_unique hA hqpos hdpos hqd haa
        ha haq had haqd ha' haq' had' ha'qd)

/-- Column-pair starts in the flattened array of T blocks of M columns.
The condition ensures that i and i + Δ lie in the same M-column block. -/
def blockPairStarts (M T Δ : ℕ) : Finset ℕ :=
  (Finset.range (T * M)).filter (fun i => i % M + Δ < M)

/-- For a fixed column separation Δ, the excess common-neighbor incidences
across every block are bounded by D - 1. -/
theorem blockPair_excess_budget
    {A : Finset ℕ} (hA : IsB22 A)
    (M T D Δ : ℕ) (hD : 0 < D) (hΔ : 0 < Δ) :
    (excessIncidences (blockPairStarts M T Δ)
      (horizontalPairHeights A D (D * Δ))).card ≤ D - 1 := by
  have hDq : D ≤ D * Δ := by
    simpa using Nat.mul_le_mul_left D (show 1 ≤ Δ by omega)
  exact fixed_horizontal_excess_budget hA D (D * Δ)
    (blockPairStarts M T Δ) hD hDq

/-- Summing the fixed-separation excess budget over all column separations
gives a global budget of (M - 1)(D - 1), independent of the number T of
blocks. -/
theorem blockPair_total_excess_budget
    {A : Finset ℕ} (hA : IsB22 A)
    (M T D : ℕ) (hD : 0 < D) :
    (∑ Δ ∈ Finset.Ico 1 M,
      (excessIncidences (blockPairStarts M T Δ)
        (horizontalPairHeights A D (D * Δ))).card)
      ≤ (M - 1) * (D - 1) := by
  calc
    (∑ Δ ∈ Finset.Ico 1 M,
      (excessIncidences (blockPairStarts M T Δ)
        (horizontalPairHeights A D (D * Δ))).card)
        ≤ ∑ Δ ∈ Finset.Ico 1 M, (D - 1) := by
          apply Finset.sum_le_sum
          intro Δ hΔ
          exact blockPair_excess_budget hA M T D Δ hD
            (Finset.mem_Ico.mp hΔ).1
    _ = (Finset.Ico 1 M).card * (D - 1) := by simp
    _ = (M - 1) * (D - 1) := by
      rw [Nat.card_Ico]



/-- For one column separation, the total number of common-neighbor
incidences is at most the number of eligible column pairs plus D - 1. -/
theorem blockPair_common_neighbors_le
    {A : Finset ℕ} (hA : IsB22 A)
    (M T D Δ : ℕ) (hD : 0 < D) (hΔ : 0 < Δ) :
    (blockPairStarts M T Δ).sum
      (fun i => (horizontalPairHeights A D (D * Δ) i).card)
      ≤ T * M + D - 1 := by
  let B := blockPairStarts M T Δ
  let C : ℕ → Finset ℕ := horizontalPairHeights A D (D * Δ)
  have hEx : (excessIncidences B C).card ≤ D - 1 := by
    exact blockPair_excess_budget hA M T D Δ hD hΔ
  have hExSum :
      B.sum (fun i => (C i).card -
        (if (C i).Nonempty then 1 else 0)) ≤ D - 1 := by
    rw [← excessIncidences_card_eq_sum B C]
    exact hEx
  have hbase :
      B.sum (fun i => if (C i).Nonempty then 1 else 0) ≤ B.card := by
    calc
      B.sum (fun i => if (C i).Nonempty then 1 else 0)
          ≤ B.sum (fun _ => 1) := by
            apply Finset.sum_le_sum
            intro i hi
            by_cases hne : (C i).Nonempty <;> simp [hne]
      _ = B.card := by simp
  have hdecomp :
      B.sum (fun i => (C i).card) =
        B.sum (fun i =>
          ((C i).card - (if (C i).Nonempty then 1 else 0)) +
            (if (C i).Nonempty then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hne : (C i).Nonempty
    · have hpos : 1 ≤ (C i).card := Finset.card_pos.mpr hne
      simp [hne]
    · simp [hne]
  have hBsub : B ⊆ Finset.range (T * M) := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  have hBcard : B.card ≤ T * M := by
    calc
      B.card ≤ (Finset.range (T * M)).card := Finset.card_le_card hBsub
      _ = T * M := by simp
  calc
    (blockPairStarts M T Δ).sum
        (fun i => (horizontalPairHeights A D (D * Δ) i).card)
        = B.sum (fun i => (C i).card) := by rfl
    _ = B.sum (fun i =>
          ((C i).card - (if (C i).Nonempty then 1 else 0)) +
            (if (C i).Nonempty then 1 else 0)) := hdecomp
    _ = B.sum (fun i => (C i).card -
          (if (C i).Nonempty then 1 else 0)) +
        B.sum (fun i => if (C i).Nonempty then 1 else 0) := by
          rw [Finset.sum_add_distrib]
    _ ≤ (D - 1) + B.card := Nat.add_le_add hExSum hbase
    _ ≤ (D - 1) + T * M := Nat.add_le_add_left hBcard (D - 1)
    _ = T * M + D - 1 := by omega

/-- The total common-neighbor count over all within-block column pairs
is bounded by the baseline number of pairs plus the global excess budget. -/
theorem blockPair_total_common_neighbors_le
    {A : Finset ℕ} (hA : IsB22 A)
    (M T D : ℕ) (hD : 0 < D) :
    (∑ Δ ∈ Finset.Ico 1 M,
      (blockPairStarts M T Δ).sum
        (fun i => (horizontalPairHeights A D (D * Δ) i).card))
      ≤ (M - 1) * (T * M + D - 1) := by
  calc
    (∑ Δ ∈ Finset.Ico 1 M,
      (blockPairStarts M T Δ).sum
        (fun i => (horizontalPairHeights A D (D * Δ) i).card))
        ≤ ∑ Δ ∈ Finset.Ico 1 M, (T * M + D - 1) := by
          apply Finset.sum_le_sum
          intro Δ hΔ
          exact blockPair_common_neighbors_le hA M T D Δ hD
            (Finset.mem_Ico.mp hΔ).1
    _ = (Finset.Ico 1 M).card * (T * M + D - 1) := by simp
    _ = (M - 1) * (T * M + D - 1) := by
      rw [Nat.card_Ico]


/-- The minimum common height in each nonempty block gives a distinct
point of the q-difference fiber. All remaining common heights are charged
to one of the D-1 possible positive vertical differences. -/
theorem fixed_horizontal_pair_count_le_fiber
    {A : Finset ℕ} (hA : IsB22 A)
    (D q : ℕ) (B : Finset ℕ) (hD : 0 < D) (hDq : D ≤ q) :
    B.sum (fun i => (horizontalPairHeights A D q i).card)
      ≤ (Erdos158.N.fiber A q).card + (D - 1) := by
  let C : ℕ → Finset ℕ := horizontalPairHeights A D q
  let Bne : Finset ℕ := B.filter (fun i => (C i).Nonempty)
  let f : ℕ → ℕ := fun i =>
    D * i + (if h : (C i).Nonempty then (C i).min' h else 0)
  have hmap : ∀ i ∈ Bne, f i ∈ Erdos158.N.fiber A q := by
    intro i hi
    have hne : (C i).Nonempty := (Finset.mem_filter.mp hi).2
    have hmin : (C i).min' hne ∈ C i := Finset.min'_mem (C i) hne
    simp only [C, horizontalPairHeights, Finset.mem_filter,
      Finset.mem_range] at hmin
    have hf : f i = D * i + (C i).min' hne := by simp [f, hne]
    rw [hf]
    simp only [Erdos158.N.fiber, Finset.mem_filter]
    exact hmin.2
  have hinj : Set.InjOn f Bne := by
    intro i hi j hj heq
    have hnei : (C i).Nonempty := (Finset.mem_filter.mp hi).2
    have hnej : (C j).Nonempty := (Finset.mem_filter.mp hj).2
    have hmi : (C i).min' hnei ∈ C i := Finset.min'_mem (C i) hnei
    have hmj : (C j).min' hnej ∈ C j := Finset.min'_mem (C j) hnej
    simp only [C, horizontalPairHeights, Finset.mem_filter,
      Finset.mem_range] at hmi hmj
    have hcoord :
        D * i + (C i).min' hnei = D * j + (C j).min' hnej := by
      simpa [f, hnei, hnej] using heq
    exact (Erdos158.mul_add_eq_mul_add_iff hmi.1 hmj.1 hcoord).1
  have hbaseEq :
      B.sum (fun i => if (C i).Nonempty then 1 else 0) = Bne.card := by
    change B.sum (fun i => if (C i).Nonempty then 1 else 0) =
      (B.filter (fun i => (C i).Nonempty)).card
    rw [Finset.card_filter]
  have hbase :
      B.sum (fun i => if (C i).Nonempty then 1 else 0)
        ≤ (Erdos158.N.fiber A q).card := by
    rw [hbaseEq]
    exact Finset.card_le_card_of_injOn f hmap hinj
  have hEx : (excessIncidences B C).card ≤ D - 1 :=
    fixed_horizontal_excess_budget hA D q B hD hDq
  have hExSum :
      B.sum (fun i => (C i).card -
        (if (C i).Nonempty then 1 else 0)) ≤ D - 1 := by
    rw [← excessIncidences_card_eq_sum B C]
    exact hEx
  have hdecomp :
      B.sum (fun i => (C i).card) =
        B.sum (fun i => (C i).card -
          (if (C i).Nonempty then 1 else 0)) +
        B.sum (fun i => if (C i).Nonempty then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hne : (C i).Nonempty
    · have hpos : 1 ≤ (C i).card := Finset.card_pos.mpr hne
      simp [hne]
    · simp [hne]
  calc
    B.sum (fun i => (C i).card)
        = B.sum (fun i => (C i).card -
            (if (C i).Nonempty then 1 else 0)) +
          B.sum (fun i => if (C i).Nonempty then 1 else 0) := hdecomp
    _ ≤ (D - 1) + (Erdos158.N.fiber A q).card :=
      Nat.add_le_add hExSum hbase
    _ = (Erdos158.N.fiber A q).card + (D - 1) := by omega

/-- Summing the fiber-based common-neighbor bound over all within-block
column separations removes the dependence on the number of blocks from the
baseline term. -/
theorem blockPair_total_common_neighbors_le_fibers
    {A : Finset ℕ} (hA : IsB22 A)
    (M T D : ℕ) (hD : 0 < D) :
    (∑ Δ ∈ Finset.Ico 1 M,
      (blockPairStarts M T Δ).sum
        (fun i => (horizontalPairHeights A D (D * Δ) i).card))
      ≤ (∑ Δ ∈ Finset.Ico 1 M,
          (Erdos158.N.fiber A (D * Δ)).card) +
        (M - 1) * (D - 1) := by
  calc
    (∑ Δ ∈ Finset.Ico 1 M,
      (blockPairStarts M T Δ).sum
        (fun i => (horizontalPairHeights A D (D * Δ) i).card))
        ≤ ∑ Δ ∈ Finset.Ico 1 M,
            ((Erdos158.N.fiber A (D * Δ)).card + (D - 1)) := by
          apply Finset.sum_le_sum
          intro Δ hΔ
          have hΔpos : 1 ≤ Δ := (Finset.mem_Ico.mp hΔ).1
          have hDq : D ≤ D * Δ := by
            calc
              D = D * 1 := by simp
              _ ≤ D * Δ := Nat.mul_le_mul_left D hΔpos
          exact fixed_horizontal_pair_count_le_fiber hA D (D * Δ)
            (blockPairStarts M T Δ) hD hDq
    _ = (∑ Δ ∈ Finset.Ico 1 M,
          (Erdos158.N.fiber A (D * Δ)).card) +
        (M - 1) * (D - 1) := by
          rw [Finset.sum_add_distrib]
          simp [Nat.card_Ico]


/-!
## Section 1: Exact Dyadic Shell-Pair Partition Identity for `M₂(j)`
-/

def shellM2 (A : Finset ℕ) (sh : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((posDiffs A).filter (fun d => sh d = j)).sum (fun d => (diffCount A d).choose 2)

def threeAPSumsInShell (A : Finset ℕ) (sh : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (sumSet A).filter (fun s =>
    ∃ a ∈ A, ∃ d ∈ posDiffs A,
      sh d = j ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ s = 2 * (a + d))

def rectSumsInShells (A : Finset ℕ) (sh : ℕ → ℕ) (j k : ℕ) : Finset ℕ :=
  (sumSet A).filter (fun s =>
    ∃ a ∈ A, ∃ d₁ ∈ posDiffs A, ∃ d₂ ∈ posDiffs A,
      d₁ < d₂ ∧ sh d₁ = j ∧ sh d₂ = k ∧
      a + d₁ ∈ A ∧ a + d₂ ∈ A ∧ a + d₁ + d₂ ∈ A ∧ s = 2 * a + d₁ + d₂)

def threeAPSums (A : Finset ℕ) : Finset ℕ :=
  threeAPSumsInShell A (fun _ => 0) 0

def rectSums (A : Finset ℕ) : Finset ℕ :=
  rectSumsInShells A (fun _ => 0) 0 0

/-- **Theorem 24A (Exact Shell-Pair Partition Identity).**
For any finite `B₂[2]` set `A`, any monotone shell assignment `sh : ℕ → ℕ` with
`sh d < L` on `posDiffs A`, and any shell `j`,
`M₂(j) = |S₂^{3-AP}(j)| + 2|S₂^{rect}(j, j)| + ∑_{i < j} |S₂^{rect}(i, j)| + ∑_{j < k < L} |S₂^{rect}(j, k)|`. -/
theorem theorem24_shell_pair_partition (A : Finset ℕ) (hA : IsB22 A)
    (sh : ℕ → ℕ) (hmono : ∀ d₁ d₂, d₁ ≤ d₂ → sh d₁ ≤ sh d₂)
    (L : ℕ) (hL : ∀ d ∈ posDiffs A, sh d < L) (j : ℕ) :
    shellM2 A sh j =
      (threeAPSumsInShell A sh j).card
      + 2 * (rectSumsInShells A sh j j).card
      + (Finset.range j).sum (fun i => (rectSumsInShells A sh i j).card)
      + (Finset.Ioo j L).sum (fun k => (rectSumsInShells A sh j k).card) := by
  let DJ : Finset ℕ := (posDiffs A).filter (fun d => sh d = j)
  let FP : Finset (Σ _ : ℕ, ℕ × ℕ) := DJ.sigma (fun d => fiberPairs A d)
  have hFP_card : FP.card = shellM2 A sh j := by
    simp only [FP, DJ, shellM2, Finset.card_sigma, card_fiberPairs]
  let FP_ap := FP.filter (fun q => q.2.1 + q.1 = q.2.2)
  let FP_short := FP.filter (fun q => q.2.1 + q.1 < q.2.2)
  let FP_long := FP.filter (fun q => q.2.2 < q.2.1 + q.1)
  have hpart : FP.card = FP_ap.card + FP_short.card + FP_long.card :=
    card_partition_three FP _ _ _
      (by intro q _; omega) (by intro q _; omega) (by intro q _; omega)
      (by intro q _; omega)
  have hmem_FP : ∀ {d x y : ℕ}, (⟨d, (x, y)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ FP ↔
      d ∈ posDiffs A ∧ sh d = j ∧ x ∈ A ∧ x + d ∈ A ∧ y ∈ A ∧ y + d ∈ A ∧ x < y := by
    intro d x y
    simp only [FP, DJ, fiberPairs, strictPairs, fiber, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_product]
    tauto
  -- Piece 1: 3-AP bijection
  have h_ap : FP_ap.card = (threeAPSumsInShell A sh j).card := by
    refine Finset.card_bij (fun q _ => q.2.1 + q.2.2 + q.1) ?_ ?_ ?_
    · rintro ⟨d, x, y⟩ hq
      simp only [FP_ap, Finset.mem_filter] at hq
      rcases (hmem_FP.mp hq.1) with ⟨hd, hsh, hx, hxd, _, hyd, _⟩
      have hxy : x + d = y := hq.2
      have hs : x + (y + d) = x + y + d := by omega
      have h2d : x + 2 * d = y + d := by omega
      simp only [threeAPSumsInShell, Finset.mem_filter]
      refine ⟨?_, x, hx, d, hd, hsh, hxd, ?_, by omega⟩
      · rw [← hs]; exact mem_sumSet_of_mem hx hyd
      · rw [h2d]; exact hyd
    · rintro ⟨d₁, x₁, y₁⟩ hq₁ ⟨d₂, x₂, y₂⟩ hq₂ hsum
      dsimp only at hsum
      simp only [FP_ap, Finset.mem_filter] at hq₁ hq₂
      rcases (hmem_FP.mp hq₁.1) with ⟨hd₁, _, hx₁, hx₁d, _, hy₁d, _⟩
      rcases (hmem_FP.mp hq₂.1) with ⟨hd₂, _, hx₂, hx₂d, _, hy₂d, _⟩
      have hd₁pos : 0 < d₁ := (mem_posDiffs_iff.mp hd₁).1
      have hd₂pos : 0 < d₂ := (mem_posDiffs_iff.mp hd₂).1
      have h1_2d : x₁ + 2 * d₁ ∈ A := by
        have h : x₁ + 2 * d₁ = y₁ + d₁ := by omega
        rw [h]; exact hy₁d
      have h2_2d : x₂ + 2 * d₂ ∈ A := by
        have h : x₂ + 2 * d₂ = y₂ + d₂ := by omega
        rw [h]; exact hy₂d
      have hu := b22_threeAP_unique hA hd₁pos hx₁ hx₁d h1_2d hd₂pos hx₂ hx₂d h2_2d (by omega)
      rcases hu with ⟨rfl, rfl⟩
      have hy : y₁ = y₂ := by omega
      subst hy
      rfl
    · intro s hs
      simp only [threeAPSumsInShell, Finset.mem_filter] at hs
      rcases hs with ⟨_, a, ha, d, hd, hsh, had, ha2d, rfl⟩
      have hdpos : 0 < d := (mem_posDiffs_iff.mp hd).1
      have hadd2 : a + d + d = a + 2 * d := by omega
      refine ⟨⟨d, (a, a + d)⟩, ?_, by dsimp only; omega⟩
      simp only [FP_ap, Finset.mem_filter]
      refine ⟨hmem_FP.mpr ⟨hd, hsh, ha, had, had, ?_, by omega⟩, trivial⟩
      rw [hadd2]; exact ha2d
  -- Piece 2: Short-side bijection for each fixed long-side shell k
  have h_short_k : ∀ k : ℕ,
      (FP_short.filter (fun q => sh (q.2.2 - q.2.1) = k)).card =
        (rectSumsInShells A sh j k).card := by
    intro k
    refine Finset.card_bij (fun q _ => q.2.1 + q.2.2 + q.1) ?_ ?_ ?_
    · rintro ⟨d, x, y⟩ hq
      simp only [FP_short, Finset.mem_filter] at hq
      rcases (hmem_FP.mp hq.1.1) with ⟨hd, hsh, hx, hxd, hy, hyd, hxy⟩
      have hlt : x + d < y := hq.1.2
      have hshk : sh (y - x) = k := hq.2
      have hxy_eq : x + (y - x) = y := by omega
      have hxy_d : x + d + (y - x) = y + d := by omega
      have hs : x + (y + d) = x + y + d := by omega
      have hy_mem : x + (y - x) ∈ A := by rw [hxy_eq]; exact hy
      have hyd_mem : x + d + (y - x) ∈ A := by rw [hxy_d]; exact hyd
      have hd2_mem : y - x ∈ posDiffs A := mem_posDiffs_iff.mpr ⟨by omega, x, hx, hy_mem⟩
      simp only [rectSumsInShells, Finset.mem_filter]
      refine ⟨?_, x, hx, d, hd, y - x, hd2_mem, by omega, hsh, hshk, hxd, hy_mem, hyd_mem, by omega⟩
      rw [← hs]; exact mem_sumSet_of_mem hx hyd
    · rintro ⟨d₁, x₁, y₁⟩ hq₁ ⟨d₂, x₂, y₂⟩ hq₂ hsum
      dsimp only at hsum
      simp only [FP_short, Finset.mem_filter] at hq₁ hq₂
      rcases (hmem_FP.mp hq₁.1.1) with ⟨hd₁, _, hx₁, hx₁d, hy₁, hy₁d, hxy₁⟩
      rcases (hmem_FP.mp hq₂.1.1) with ⟨hd₂, _, hx₂, hx₂d, hy₂, hy₂d, hxy₂⟩
      have hd₁pos : 0 < d₁ := (mem_posDiffs_iff.mp hd₁).1
      have hd₂pos : 0 < d₂ := (mem_posDiffs_iff.mp hd₂).1
      have h1a : x₁ + (y₁ - x₁) ∈ A := by
        have h : x₁ + (y₁ - x₁) = y₁ := by omega
        rw [h]; exact hy₁
      have h1b : x₁ + d₁ + (y₁ - x₁) ∈ A := by
        have h : x₁ + d₁ + (y₁ - x₁) = y₁ + d₁ := by omega
        rw [h]; exact hy₁d
      have h2a : x₂ + (y₂ - x₂) ∈ A := by
        have h : x₂ + (y₂ - x₂) = y₂ := by omega
        rw [h]; exact hy₂
      have h2b : x₂ + d₂ + (y₂ - x₂) ∈ A := by
        have h : x₂ + d₂ + (y₂ - x₂) = y₂ + d₂ := by omega
        rw [h]; exact hy₂d
      have hu := b22_rect_unique hA hd₁pos (by omega : d₁ < y₁ - x₁)
        hx₁ hx₁d h1a h1b hd₂pos (by omega : d₂ < y₂ - x₂)
        hx₂ hx₂d h2a h2b (by omega)
      rcases hu with ⟨rfl, rfl, hy⟩
      have hy' : y₁ = y₂ := by omega
      subst hy'
      rfl
    · intro s hs
      simp only [rectSumsInShells, Finset.mem_filter] at hs
      rcases hs with ⟨_, a, ha, d₁, hd₁, d₂, hd₂, hd12, hsh1, hsh2, ha1, ha2, ha12, rfl⟩
      have hd₂pos : 0 < d₂ := (mem_posDiffs_iff.mp hd₂).1
      have hcomm : a + d₂ + d₁ = a + d₁ + d₂ := by omega
      have hsub : a + d₂ - a = d₂ := by omega
      refine ⟨⟨d₁, (a, a + d₂)⟩, ?_, by dsimp only; omega⟩
      simp only [FP_short, Finset.mem_filter]
      refine ⟨⟨hmem_FP.mpr ⟨hd₁, hsh1, ha, ha1, ha2, ?_, by omega⟩, by omega⟩, ?_⟩
      · rw [hcomm]; exact ha12
      · rw [hsub]; exact hsh2
  -- Piece 3: Long-side bijection for each fixed short-side shell i
  have h_long_i : ∀ i : ℕ,
      (FP_long.filter (fun q => sh (q.2.2 - q.2.1) = i)).card =
        (rectSumsInShells A sh i j).card := by
    intro i
    refine Finset.card_bij (fun q _ => q.2.1 + q.2.2 + q.1) ?_ ?_ ?_
    · rintro ⟨d, x, y⟩ hq
      simp only [FP_long, Finset.mem_filter] at hq
      rcases (hmem_FP.mp hq.1.1) with ⟨hd, hsh, hx, hxd, hy, hyd, hxy⟩
      have hlt : y < x + d := hq.1.2
      have hshi : sh (y - x) = i := hq.2
      have hxy_eq : x + (y - x) = y := by omega
      have hxy_d : x + (y - x) + d = y + d := by omega
      have hs : x + (y + d) = x + y + d := by omega
      have hy_mem : x + (y - x) ∈ A := by rw [hxy_eq]; exact hy
      have hyd_mem : x + (y - x) + d ∈ A := by rw [hxy_d]; exact hyd
      have hd1_mem : y - x ∈ posDiffs A := mem_posDiffs_iff.mpr ⟨by omega, x, hx, hy_mem⟩
      simp only [rectSumsInShells, Finset.mem_filter]
      refine ⟨?_, x, hx, y - x, hd1_mem, d, hd, by omega, hshi, hsh, hy_mem, hxd, hyd_mem, by omega⟩
      rw [← hs]; exact mem_sumSet_of_mem hx hyd
    · rintro ⟨d₁, x₁, y₁⟩ hq₁ ⟨d₂, x₂, y₂⟩ hq₂ hsum
      dsimp only at hsum
      simp only [FP_long, Finset.mem_filter] at hq₁ hq₂
      rcases (hmem_FP.mp hq₁.1.1) with ⟨_, _, hx₁, hx₁d, hy₁, hy₁d, hxy₁⟩
      rcases (hmem_FP.mp hq₂.1.1) with ⟨_, _, hx₂, hx₂d, hy₂, hy₂d, hxy₂⟩
      have h1a : x₁ + (y₁ - x₁) ∈ A := by
        have h : x₁ + (y₁ - x₁) = y₁ := by omega
        rw [h]; exact hy₁
      have h1b : x₁ + (y₁ - x₁) + d₁ ∈ A := by
        have h : x₁ + (y₁ - x₁) + d₁ = y₁ + d₁ := by omega
        rw [h]; exact hy₁d
      have h2a : x₂ + (y₂ - x₂) ∈ A := by
        have h : x₂ + (y₂ - x₂) = y₂ := by omega
        rw [h]; exact hy₂
      have h2b : x₂ + (y₂ - x₂) + d₂ ∈ A := by
        have h : x₂ + (y₂ - x₂) + d₂ = y₂ + d₂ := by omega
        rw [h]; exact hy₂d
      have hu := b22_rect_unique hA (by omega : 0 < y₁ - x₁) (by omega : y₁ - x₁ < d₁)
        hx₁ h1a hx₁d h1b (by omega : 0 < y₂ - x₂) (by omega : y₂ - x₂ < d₂)
        hx₂ h2a hx₂d h2b (by omega)
      rcases hu with ⟨rfl, hy, rfl⟩
      have hy' : y₁ = y₂ := by omega
      subst hy'
      rfl
    · intro s hs
      simp only [rectSumsInShells, Finset.mem_filter] at hs
      rcases hs with ⟨_, a, ha, d₁, hd₁, d₂, hd₂, hd12, hsh1, hsh2, ha1, ha2, ha12, rfl⟩
      have hd₁pos : 0 < d₁ := (mem_posDiffs_iff.mp hd₁).1
      have hsub : a + d₁ - a = d₁ := by omega
      refine ⟨⟨d₂, (a, a + d₁)⟩, ?_, by dsimp only; omega⟩
      simp only [FP_long, Finset.mem_filter]
      refine ⟨⟨hmem_FP.mpr ⟨hd₂, hsh2, ha, ha2, ha1, ha12, by omega⟩, by omega⟩, ?_⟩
      rw [hsub]; exact hsh1
  -- Sum short-side over k ∈ Ico j L and long-side over i ∈ range (j + 1)
  have h_short_tot : FP_short.card =
      (Finset.Ico j L).sum (fun k => (rectSumsInShells A sh j k).card) := by
    rw [card_eq_sum_filter_eq FP_short (Finset.Ico j L) (fun q => sh (q.2.2 - q.2.1))]
    · exact Finset.sum_congr rfl (fun k _ => h_short_k k)
    · rintro ⟨d, x, y⟩ hq
      simp only [FP_short, Finset.mem_filter] at hq
      rcases (hmem_FP.mp hq.1) with ⟨_, hsh, hx, _, hy, _, hxy⟩
      have hy_mem : x + (y - x) ∈ A := by
        have h : x + (y - x) = y := by omega
        rw [h]; exact hy
      have hd2_mem : y - x ∈ posDiffs A := mem_posDiffs_iff.mpr ⟨by omega, x, hx, hy_mem⟩
      simp only [Finset.mem_Ico]
      exact ⟨hsh ▸ hmono d (y - x) (by omega), hL (y - x) hd2_mem⟩
  have h_long_tot : FP_long.card =
      (Finset.range j).sum (fun i => (rectSumsInShells A sh i j).card) +
        (rectSumsInShells A sh j j).card := by
    rw [card_eq_sum_filter_eq FP_long (Finset.range (j + 1)) (fun q => sh (q.2.2 - q.2.1))]
    · rw [Finset.sum_range_succ]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => h_long_i i)
      · exact h_long_i j
    · rintro ⟨d, x, y⟩ hq
      simp only [FP_long, Finset.mem_filter] at hq
      rcases (hmem_FP.mp hq.1) with ⟨_, hsh, _, _, _, _, _⟩
      simp only [Finset.mem_range]
      have := hmono (y - x) d (by omega)
      omega
  by_cases hj : j < L
  · have hico : Finset.Ico j L = insert j (Finset.Ioo j L) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have hj_not_mem : j ∉ Finset.Ioo j L := by simp
    rw [hico, Finset.sum_insert hj_not_mem] at h_short_tot
    omega
  · have hjj_zero : (rectSumsInShells A sh j j).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      simp only [rectSumsInShells, Finset.mem_filter] at hs
      rcases hs with ⟨_, _, _, d₁, hd₁, _, _, _, hsh1, _, _, _, _, _⟩
      have := hL d₁ hd₁
      omega
    have hico_empty : Finset.Ico j L = ∅ := by
      ext k; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    have hioo_empty : Finset.Ioo j L = ∅ := by
      ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hico_empty, Finset.sum_empty] at h_short_tot
    rw [hioo_empty, Finset.sum_empty]
    omega

private lemma nat_log2_eq_iff {d j : ℕ} (hd : 0 < d) :
    Nat.log 2 d = j ↔ 2 ^ j ≤ d ∧ d < 2 ^ (j + 1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) d⟩
  · rintro ⟨hlo, hhi⟩
    have hle := Nat.pow_log_le_self 2 (by omega : d ≠ 0)
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) d
    rcases lt_trichotomy (Nat.log 2 d) j with h1 | h2 | h3
    · have hp : 2 ^ (Nat.log 2 d + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) h1
      omega
    · exact h2
    · have hp : 2 ^ (j + 1) ≤ 2 ^ Nat.log 2 d := Nat.pow_le_pow_right (by omega) h3
      omega

private lemma nat_log2_mono : ∀ d₁ d₂ : ℕ, d₁ ≤ d₂ → Nat.log 2 d₁ ≤ Nat.log 2 d₂ := by
  intro d₁ d₂ h12
  by_cases h0 : d₁ = 0
  · subst h0; simp
  · have hle1 := Nat.pow_log_le_self 2 h0
    have hlt2 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) d₂
    by_contra h
    have hstep : Nat.log 2 d₂ + 1 ≤ Nat.log 2 d₁ := by omega
    have hp : 2 ^ (Nat.log 2 d₂ + 1) ≤ 2 ^ Nat.log 2 d₁ := Nat.pow_le_pow_right (by omega) hstep
    omega

lemma shellM2_dyadic_eq_Ico (A : Finset ℕ) (j : ℕ) :
    shellM2 A (Nat.log 2) j =
      (Finset.Ico (2 ^ j) (2 ^ (j + 1))).sum (fun d => (diffCount A d).choose 2) := by
  unfold shellM2
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ico] at hd ⊢
    have hdpos : 0 < d := (mem_posDiffs_iff.mp hd.1).1
    exact (nat_log2_eq_iff hdpos).mp hd.2
  · intro d hd hnd
    simp only [Finset.mem_Ico] at hd
    have h2pos : 0 < 2 ^ j := Nat.pow_pos (by omega)
    have hdpos : 0 < d := by omega
    have hlog : Nat.log 2 d = j := (nat_log2_eq_iff hdpos).mpr hd
    have hd_not_pos : d ∉ posDiffs A := by
      intro hmem
      exact hnd (Finset.mem_filter.mpr ⟨hmem, hlog⟩)
    have hfib : fiber A d = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      simp only [fiber, Finset.mem_filter] at ha
      exact hd_not_pos (mem_posDiffs_iff.mpr ⟨hdpos, a, ha.1, ha.2⟩)
    simp [diffCount, hfib]

/-- **Theorem 24A' (Dyadic `M₂(j)` Shell-Pair Partition).**
Exact partition of `M₂(j) = ∑_{2^j ≤ d < 2^{j+1}} C(r(d), 2)` for any `B₂[2]` set `A ⊂ [0, 2^L)`. -/
theorem theorem24_dyadic_shell_pair_partition (A : Finset ℕ) (hA : IsB22 A)
    (L : ℕ) (hbound : ∀ a ∈ A, a < 2 ^ L) (j : ℕ) :
    (Finset.Ico (2 ^ j) (2 ^ (j + 1))).sum (fun d => (diffCount A d).choose 2) =
      (threeAPSumsInShell A (Nat.log 2) j).card
      + 2 * (rectSumsInShells A (Nat.log 2) j j).card
      + (Finset.range j).sum (fun i => (rectSumsInShells A (Nat.log 2) i j).card)
      + (Finset.Ioo j L).sum (fun k => (rectSumsInShells A (Nat.log 2) j k).card) := by
  rw [← shellM2_dyadic_eq_Ico]
  refine theorem24_shell_pair_partition A hA (Nat.log 2) nat_log2_mono L ?_ j
  intro d hd
  rcases mem_posDiffs_iff.mp hd with ⟨hdpos, a, _, had⟩
  have hlt : d < 2 ^ L := by
    have := hbound (a + d) had
    omega
  have hle := Nat.pow_log_le_self 2 (by omega : d ≠ 0)
  by_contra h
  have hp : 2 ^ L ≤ 2 ^ Nat.log 2 d := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-!
## Section 2: Exact Multiplicity-3 Threshold Identity & Bounded-Multiplicity Caps
-/

def diffMultCount (A : Finset ℕ) (m : ℕ) : ℕ :=
  ((posDiffs A).filter (fun d => diffCount A d = m)).card

lemma sum_diffCount_eq_choose_two (A : Finset ℕ) :
    (posDiffs A).sum (fun d => diffCount A d) = A.card.choose 2 := by
  rw [← card_strictPairs]
  have hsig : ((posDiffs A).sigma (fiber A)).card = (posDiffs A).sum (fun d => diffCount A d) := by
    simp only [Finset.card_sigma, diffCount]
  rw [← hsig]
  refine Finset.card_bij (fun q _ => (q.2, q.2 + q.1)) ?_ ?_ ?_
  · rintro ⟨d, a⟩ hq
    simp only [Finset.mem_sigma, fiber, Finset.mem_filter] at hq
    have hdpos : 0 < d := (mem_posDiffs_iff.mp hq.1).1
    simp only [strictPairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hq.2.1, hq.2.2⟩, by omega⟩
  · rintro ⟨d₁, a₁⟩ _ ⟨d₂, a₂⟩ _ heq
    dsimp only at heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hd⟩
    have hd' : d₁ = d₂ := by omega
    subst hd'
    rfl
  · rintro ⟨a, b⟩ hp
    simp only [strictPairs, Finset.mem_filter, Finset.mem_product] at hp
    have had : a + (b - a) = b := by omega
    have hb_mem : a + (b - a) ∈ A := by rw [had]; exact hp.1.2
    refine ⟨⟨b - a, a⟩, ?_, Prod.ext rfl had⟩
    simp only [Finset.mem_sigma, fiber, Finset.mem_filter]
    exact ⟨mem_posDiffs_iff.mpr ⟨by omega, a, hp.1.1, hb_mem⟩, hp.1.1, hb_mem⟩

lemma sum_diffCount_choose_two_eq (A : Finset ℕ) (hA : IsB22 A) :
    (posDiffs A).sum (fun d => (diffCount A d).choose 2) =
      (threeAPSums A).card + 2 * (rectSums A).card := by
  have h := theorem24_shell_pair_partition A hA (fun _ => 0) (fun _ _ _ => le_rfl)
    1 (fun _ _ => by omega) 0
  have hr0 : Finset.range 0 = ∅ := rfl
  have hi0 : Finset.Ioo 0 1 = ∅ := by
    ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
  rw [hr0, hi0, Finset.sum_empty, Finset.sum_empty] at h
  have hsh : shellM2 A (fun _ => 0) 0 = (posDiffs A).sum (fun d => (diffCount A d).choose 2) := by
    simp [shellM2]
  rw [hsh] at h
  simpa [threeAPSums, rectSums] using h

lemma choose_two_eq_u1nd_add_threeAP_add_two_rect (A : Finset ℕ) (hA : IsB22 A) :
    A.card.choose 2 =
      (uniqueNonDiagSums A).card + (threeAPSums A).card + 2 * (rectSums A).card := by
  rw [← card_strictPairs]
  let P := strictPairs A
  let P_u1 := P.filter (fun p => (unorderedSumReps A (p.1 + p.2)).card = 1)
  let P_ap := P.filter (fun p => (unorderedSumReps A (p.1 + p.2)).card = 2 ∧
    ∃ m ∈ A, 2 * m = p.1 + p.2)
  let P_rect := P.filter (fun p => (unorderedSumReps A (p.1 + p.2)).card = 2 ∧
    ¬ ∃ m ∈ A, 2 * m = p.1 + p.2)
  have hpart : P.card = P_u1.card + P_ap.card + P_rect.card := by
    refine card_partition_three P _ _ _
      (by intro p _; omega)
      (by intro p _; omega)
      (by rintro p _ ⟨⟨_, hm⟩, ⟨_, hnm⟩⟩; exact hnm hm)
      ?_
    intro p hp
    simp only [P, strictPairs, Finset.mem_filter, Finset.mem_product] at hp
    have hmem : p ∈ unorderedSumReps A (p.1 + p.2) := by
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
      exact ⟨hp.1, by omega, trivial⟩
    have hpos : 1 ≤ (unorderedSumReps A (p.1 + p.2)).card := Finset.card_pos.mpr ⟨p, hmem⟩
    have hle : (unorderedSumReps A (p.1 + p.2)).card ≤ 2 := hA (p.1 + p.2)
    by_cases h1 : (unorderedSumReps A (p.1 + p.2)).card = 1
    · exact Or.inl h1
    · have h2 : (unorderedSumReps A (p.1 + p.2)).card = 2 := by omega
      by_cases hm : ∃ m ∈ A, 2 * m = p.1 + p.2
      · exact Or.inr (Or.inl ⟨h2, hm⟩)
      · exact Or.inr (Or.inr ⟨h2, hm⟩)
  -- Piece 1: P_u1 ↔ uniqueNonDiagSums A
  have h_u1 : P_u1.card = (uniqueNonDiagSums A).card := by
    refine Finset.card_bij (fun p _ => p.1 + p.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [P_u1, P, strictPairs, Finset.mem_filter, Finset.mem_product] at hp
      simp only [uniqueNonDiagSums, Finset.mem_filter]
      refine ⟨mem_sumSet_of_mem hp.1.1.1 hp.1.1.2, hp.2, (a, b), ?_, hp.1.2⟩
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
      exact ⟨hp.1.1, by omega, trivial⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hsum
      dsimp only at hsum
      simp only [P_u1, P, strictPairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hm₁ : (a₁, b₁) ∈ unorderedSumReps A (a₁ + b₁) := by
        simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
        exact ⟨hp₁.1.1, by omega, trivial⟩
      have hm₂ : (a₂, b₂) ∈ unorderedSumReps A (a₁ + b₁) := by
        simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
        exact ⟨hp₂.1.1, by omega, hsum.symm⟩
      exact Finset.card_le_one.mp (by omega : (unorderedSumReps A (a₁ + b₁)).card ≤ 1)
        (a₁, b₁) hm₁ (a₂, b₂) hm₂
    · intro s hs
      simp only [uniqueNonDiagSums, Finset.mem_filter] at hs
      rcases hs with ⟨_, hcard, ⟨a, b⟩, hmem, hab⟩
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hmem
      refine ⟨(a, b), ?_, hmem.2.2⟩
      simp only [P_u1, P, strictPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hmem.1, hab⟩, by rw [hmem.2.2]; exact hcard⟩
  -- Piece 2: P_ap ↔ threeAPSums A
  have h_ap : P_ap.card = (threeAPSums A).card := by
    refine Finset.card_bij (fun p _ => p.1 + p.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [P_ap, P, strictPairs, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨ha, hb⟩, hab⟩, _, m, hm, h2m⟩
      have hma : a + (m - a) ∈ A := by
        have h : a + (m - a) = m := by omega
        rw [h]; exact hm
      have hmb : a + 2 * (m - a) ∈ A := by
        have h : a + 2 * (m - a) = b := by omega
        rw [h]; exact hb
      have hd_mem : m - a ∈ posDiffs A := mem_posDiffs_iff.mpr ⟨by omega, a, ha, hma⟩
      simp only [threeAPSums, threeAPSumsInShell, Finset.mem_filter]
      exact ⟨mem_sumSet_of_mem ha hb, a, ha, m - a, hd_mem, trivial, hma, hmb, by omega⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hsum
      dsimp only at hsum
      simp only [P_ap, P, strictPairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      rcases hp₁ with ⟨⟨⟨ha₁, hb₁⟩, hab₁⟩, _, m₁, hm₁, h2m₁⟩
      rcases hp₂ with ⟨⟨⟨ha₂, hb₂⟩, hab₂⟩, _, m₂, hm₂, h2m₂⟩
      have h1a : a₁ + (m₁ - a₁) ∈ A := by
        have h : a₁ + (m₁ - a₁) = m₁ := by omega
        rw [h]; exact hm₁
      have h1b : a₁ + 2 * (m₁ - a₁) ∈ A := by
        have h : a₁ + 2 * (m₁ - a₁) = b₁ := by omega
        rw [h]; exact hb₁
      have h2a : a₂ + (m₂ - a₂) ∈ A := by
        have h : a₂ + (m₂ - a₂) = m₂ := by omega
        rw [h]; exact hm₂
      have h2b : a₂ + 2 * (m₂ - a₂) ∈ A := by
        have h : a₂ + 2 * (m₂ - a₂) = b₂ := by omega
        rw [h]; exact hb₂
      have hu := b22_threeAP_unique hA (by omega : 0 < m₁ - a₁) ha₁ h1a h1b
        (by omega : 0 < m₂ - a₂) ha₂ h2a h2b (by omega)
      simp only [Prod.mk.injEq]
      omega
    · intro s hs
      simp only [threeAPSums, threeAPSumsInShell, Finset.mem_filter] at hs
      rcases hs with ⟨_, a, ha, d, hd, _, had, ha2d, rfl⟩
      have hdpos : 0 < d := (mem_posDiffs_iff.mp hd).1
      have hcard2 : (unorderedSumReps A (2 * (a + d))).card = 2 := by
        have hm1 : (a, a + 2 * d) ∈ unorderedSumReps A (2 * (a + d)) := by
          simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨ha, ha2d⟩, by omega, by omega⟩
        have hm2 : (a + d, a + d) ∈ unorderedSumReps A (2 * (a + d)) := by
          simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨had, had⟩, le_rfl, by omega⟩
        have hne : (a, a + 2 * d) ≠ (a + d, a + d) := by
          intro h; simp only [Prod.mk.injEq] at h; omega
        have hge : 2 ≤ (unorderedSumReps A (2 * (a + d))).card := by
          calc 2 = ({(a, a + 2 * d), (a + d, a + d)} : Finset (ℕ × ℕ)).card :=
                (Finset.card_pair hne).symm
            _ ≤ (unorderedSumReps A (2 * (a + d))).card := by
                refine Finset.card_le_card ?_
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact hm1
                · exact hm2
        have hle := hA (2 * (a + d))
        omega
      have hs_eq : a + (a + 2 * d) = 2 * (a + d) := by omega
      refine ⟨(a, a + 2 * d), ?_, by dsimp only; omega⟩
      simp only [P_ap, P, strictPairs, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨ha, ha2d⟩, by omega⟩, ?_, a + d, had, by omega⟩
      rw [hs_eq]; exact hcard2
  -- Piece 3: P_rect.card = 2 * (rectSums A).card
  have h_rect : P_rect.card = 2 * (rectSums A).card := by
    have hmap : ∀ p ∈ P_rect, p.1 + p.2 ∈ rectSums A := by
      rintro ⟨a₁, b₁⟩ hp
      simp only [P_rect, P, strictPairs, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨ha₁, hb₁⟩, hab₁⟩, hcard2, hnom⟩
      have hm1 : (a₁, b₁) ∈ unorderedSumReps A (a₁ + b₁) := by
        simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha₁, hb₁⟩, by omega, trivial⟩
      have hne_empty : ((unorderedSumReps A (a₁ + b₁)).erase (a₁, b₁)).Nonempty := by
        refine Finset.ne_empty_iff_nonempty.mp ?_
        intro hemp
        have h1 := Finset.card_erase_of_mem hm1
        rw [hemp, Finset.card_empty] at h1
        omega
      rcases hne_empty with ⟨⟨a₂, b₂⟩, hm2'⟩
      rw [Finset.mem_erase] at hm2'
      rcases hm2' with ⟨hne12, hm2⟩
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hm2
      rcases hm2 with ⟨⟨ha₂, hb₂⟩, hab₂, hs2⟩
      have hlt2 : a₂ < b₂ := by
        by_contra h
        have heq2 : a₂ = b₂ := by omega
        exact hnom ⟨a₂, ha₂, by omega⟩
      have hne_a : a₁ ≠ a₂ := by
        intro h; subst h; exact hne12 (Prod.ext rfl (by omega))
      simp only [rectSums, rectSumsInShells, Finset.mem_filter]
      rcases lt_or_gt_of_ne hne_a with hlt | hgt
      · have h1 : a₁ + (a₂ - a₁) ∈ A := by
          have h : a₁ + (a₂ - a₁) = a₂ := by omega
          rw [h]; exact ha₂
        have h2 : a₁ + (b₂ - a₁) ∈ A := by
          have h : a₁ + (b₂ - a₁) = b₂ := by omega
          rw [h]; exact hb₂
        have h12 : a₁ + (a₂ - a₁) + (b₂ - a₁) ∈ A := by
          have h : a₁ + (a₂ - a₁) + (b₂ - a₁) = b₁ := by omega
          rw [h]; exact hb₁
        exact ⟨mem_sumSet_of_mem ha₁ hb₁, a₁, ha₁,
          a₂ - a₁, mem_posDiffs_iff.mpr ⟨by omega, a₁, ha₁, h1⟩,
          b₂ - a₁, mem_posDiffs_iff.mpr ⟨by omega, a₁, ha₁, h2⟩,
          by omega, trivial, trivial, h1, h2, h12, by omega⟩
      · have h1 : a₂ + (a₁ - a₂) ∈ A := by
          have h : a₂ + (a₁ - a₂) = a₁ := by omega
          rw [h]; exact ha₁
        have h2 : a₂ + (b₁ - a₂) ∈ A := by
          have h : a₂ + (b₁ - a₂) = b₁ := by omega
          rw [h]; exact hb₁
        have h12 : a₂ + (a₁ - a₂) + (b₁ - a₂) ∈ A := by
          have h : a₂ + (a₁ - a₂) + (b₁ - a₂) = b₂ := by omega
          rw [h]; exact hb₂
        exact ⟨mem_sumSet_of_mem ha₁ hb₁, a₂, ha₂,
          a₁ - a₂, mem_posDiffs_iff.mpr ⟨by omega, a₂, ha₂, h1⟩,
          b₁ - a₂, mem_posDiffs_iff.mpr ⟨by omega, a₂, ha₂, h2⟩,
          by omega, trivial, trivial, h1, h2, h12, by omega⟩
    rw [card_eq_sum_filter_eq P_rect (rectSums A) (fun p => p.1 + p.2) hmap]
    have hfib : ∀ s ∈ rectSums A, (P_rect.filter (fun p => p.1 + p.2 = s)).card = 2 := by
      intro s hs
      simp only [rectSums, rectSumsInShells, Finset.mem_filter] at hs
      rcases hs with ⟨_, a, ha, d₁, hd₁, d₂, _, hd12, _, _, ha1, ha2, ha12, rfl⟩
      have hd₁pos : 0 < d₁ := (mem_posDiffs_iff.mp hd₁).1
      have hcard2 : (unorderedSumReps A (2 * a + d₁ + d₂)).card = 2 := by
        have hm1 : (a, a + d₁ + d₂) ∈ unorderedSumReps A (2 * a + d₁ + d₂) := by
          simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨ha, ha12⟩, by omega, by omega⟩
        have hm2 : (a + d₁, a + d₂) ∈ unorderedSumReps A (2 * a + d₁ + d₂) := by
          simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨ha1, ha2⟩, by omega, by omega⟩
        have hne : (a, a + d₁ + d₂) ≠ (a + d₁, a + d₂) := by
          intro h; simp only [Prod.mk.injEq] at h; omega
        have hge : 2 ≤ (unorderedSumReps A (2 * a + d₁ + d₂)).card := by
          calc 2 = ({(a, a + d₁ + d₂), (a + d₁, a + d₂)} : Finset (ℕ × ℕ)).card :=
                (Finset.card_pair hne).symm
            _ ≤ (unorderedSumReps A (2 * a + d₁ + d₂)).card := by
                refine Finset.card_le_card ?_
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact hm1
                · exact hm2
        have hle := hA (2 * a + d₁ + d₂)
        omega
      have hnom : ¬ ∃ m ∈ A, 2 * m = 2 * a + d₁ + d₂ := by
        rintro ⟨m, hm, h2m⟩
        exact not_three_unordered_pairs hA (s := 2 * a + d₁ + d₂)
          ha ha12 (by omega) ha1 ha2 (by omega) hm hm (by omega)
          (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
          (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
          (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      have heq_set : P_rect.filter (fun p => p.1 + p.2 = 2 * a + d₁ + d₂) =
          unorderedSumReps A (2 * a + d₁ + d₂) := by
        ext ⟨u, v⟩
        simp only [P_rect, P, strictPairs, unorderedSumReps, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨⟨hu, hv⟩, huv⟩, _, _⟩, hsum⟩
          exact ⟨⟨hu, hv⟩, by omega, hsum⟩
        · rintro ⟨⟨hu, hv⟩, huv, hsum⟩
          have hlt : u < v := by
            by_contra h
            have : u = v := by omega
            exact hnom ⟨u, hu, by omega⟩
          exact ⟨⟨⟨⟨hu, hv⟩, hlt⟩, by rw [hsum]; exact hcard2, by rw [hsum]; exact hnom⟩, hsum⟩
      rw [heq_set, hcard2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    ring
  rw [hpart, h_u1, h_ap, h_rect]

private lemma nat_diff_mult_pointwise {r : ℕ} (hr : 1 ≤ r) :
    r * (r - 1) + (if r = 1 then 1 else 0) = r + (if 3 ≤ r then r * (r - 2) else 0) := by
  by_cases h1 : r = 1
  · subst h1; simp
  · by_cases h2 : r = 2
    · subst h2; simp
    · have h3 : 3 ≤ r := by omega
      simp only [h1, h3, ↓reduceIte]
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      ring

/-- **Theorem 24B (Exact Multiplicity-3 Threshold Identity).**
For every finite `B₂[2]` set `A ⊂ ℕ`,
`C(|A|, 2) + N₁(A) = 2|U₁^{nd}(A)| + ∑_{r(d) ≥ 3} r(d)(r(d) - 2)`. -/
theorem theorem24_mult3_threshold_identity (A : Finset ℕ) (hA : IsB22 A) :
    A.card.choose 2 + diffMultCount A 1 =
      2 * (uniqueNonDiagSums A).card +
        ((posDiffs A).filter (fun d => 3 ≤ diffCount A d)).sum
          (fun d => diffCount A d * (diffCount A d - 2)) := by
  have hsum_pt :
      (posDiffs A).sum (fun d => diffCount A d * (diffCount A d - 1) +
          (if diffCount A d = 1 then 1 else 0)) =
      (posDiffs A).sum (fun d => diffCount A d +
          (if 3 ≤ diffCount A d then diffCount A d * (diffCount A d - 2) else 0)) := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hpos : 1 ≤ diffCount A d := by
      rcases mem_posDiffs_iff.mp hd with ⟨_, a, ha, had⟩
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, had⟩⟩
    exact nat_diff_mult_pointwise hpos
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
  have h_n1 : (posDiffs A).sum (fun d => if diffCount A d = 1 then 1 else 0) =
      diffMultCount A 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  have h_ge3 :
      (posDiffs A).sum (fun d => if 3 ≤ diffCount A d then diffCount A d * (diffCount A d - 2) else 0) =
      ((posDiffs A).filter (fun d => 3 ≤ diffCount A d)).sum
        (fun d => diffCount A d * (diffCount A d - 2)) := by
    rw [← Finset.sum_filter]
  have h_l2 : (posDiffs A).sum (fun d => diffCount A d * (diffCount A d - 1)) =
      2 * (threeAPSums A).card + 4 * (rectSums A).card := by
    have h1 : (posDiffs A).sum (fun d => diffCount A d * (diffCount A d - 1)) =
        (posDiffs A).sum (fun d => 2 * (diffCount A d).choose 2) :=
      Finset.sum_congr rfl (fun d _ => (two_mul_choose_two (diffCount A d)).symm)
    rw [h1, ← Finset.mul_sum, sum_diffCount_choose_two_eq A hA]
    ring
  have h_ch := choose_two_eq_u1nd_add_threeAP_add_two_rect A hA
  have h_lin := sum_diffCount_eq_choose_two A
  rw [h_n1, h_ge3, h_l2, h_lin] at hsum_pt
  omega

private lemma threeAPSums_card_le_card (A : Finset ℕ) : (threeAPSums A).card ≤ A.card := by
  have hsub : (threeAPSums A).image (fun s => s / 2) ⊆ A := by
    intro m hm
    simp only [Finset.mem_image, threeAPSums, threeAPSumsInShell, Finset.mem_filter] at hm
    rcases hm with ⟨s, ⟨_, a, _, d, _, _, had, _, rfl⟩, rfl⟩
    have hdiv : 2 * (a + d) / 2 = a + d := by omega
    rw [hdiv]; exact had
  have hinj : Set.InjOn (fun s => s / 2) (threeAPSums A : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ hdiv
    simp only [Finset.mem_coe, threeAPSums, threeAPSumsInShell, Finset.mem_filter] at hs₁ hs₂
    rcases hs₁ with ⟨_, a₁, _, d₁, _, _, _, _, rfl⟩
    rcases hs₂ with ⟨_, a₂, _, d₂, _, _, _, _, rfl⟩
    dsimp only at hdiv
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- **Corollary 24B-1 (Hard `sat ≤ 1/2` Cap When `max_d r(d) ≤ 2`).**
Any `B₂[2]` set with all difference multiplicities at most `2` obeys
`4|S₂^{rect}| + 2|S₂^{3-AP}| ≤ C(|A|, 2)` and `8|S₂(A)| ≤ |A|² + 3|A|`. -/
theorem theorem24_max_diff_le_two_sat_cap (A : Finset ℕ) (hA : IsB22 A)
    (hcap : ∀ d ∈ posDiffs A, diffCount A d ≤ 2) :
    4 * (rectSums A).card + 2 * (threeAPSums A).card ≤ A.card.choose 2 ∧
      8 * ((rectSums A).card + (threeAPSums A).card) ≤ A.card * A.card + 3 * A.card := by
  have hge3_empty : (posDiffs A).filter (fun d => 3 ≤ diffCount A d) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    simp only [Finset.mem_filter] at hd
    have := hcap d hd.1
    omega
  have hid := theorem24_mult3_threshold_identity A hA
  rw [hge3_empty, Finset.sum_empty, add_zero] at hid
  have hch := choose_two_eq_u1nd_add_threeAP_add_two_rect A hA
  have hbound1 : 4 * (rectSums A).card + 2 * (threeAPSums A).card ≤ A.card.choose 2 := by omega
  have hap := threeAPSums_card_le_card A
  have h2ch := two_mul_choose_two A.card
  have h4 : 8 * ((rectSums A).card + (threeAPSums A).card) ≤ 2 * A.card.choose 2 + 4 * A.card := by
    omega
  have hbound2 : 8 * ((rectSums A).card + (threeAPSums A).card) ≤ A.card * A.card + 3 * A.card := by
    cases hk : A.card with
    | zero =>
      rw [hk] at h4 h2ch
      rw [h2ch] at h4
      omega
    | succ m =>
      rw [hk] at h4 h2ch
      have hsub : m + 1 - 1 = m := rfl
      rw [hsub] at h2ch
      rw [h2ch] at h4
      have hsq : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      rw [hsq]
      omega
  exact ⟨hbound1, hbound2⟩

/-- **Corollary 24B-2 (Exact `|U₁^{nd}| = N₁ + N₂` Identity When `max_d r(d) ≤ 3`).** -/
theorem theorem24_max_diff_le_three_u1nd_eq (A : Finset ℕ) (hA : IsB22 A)
    (hcap : ∀ d ∈ posDiffs A, diffCount A d ≤ 3) :
    (uniqueNonDiagSums A).card = diffMultCount A 1 + diffMultCount A 2 := by
  have hge3_eq : (posDiffs A).filter (fun d => 3 ≤ diffCount A d) =
      (posDiffs A).filter (fun d => diffCount A d = 3) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, h3⟩; exact ⟨hd, by have := hcap d hd; omega⟩
    · rintro ⟨hd, h3⟩; exact ⟨hd, by omega⟩
  have hsum3 : ((posDiffs A).filter (fun d => 3 ≤ diffCount A d)).sum
      (fun d => diffCount A d * (diffCount A d - 2)) = 3 * diffMultCount A 3 := by
    rw [hge3_eq]
    have hcongr : ((posDiffs A).filter (fun d => diffCount A d = 3)).sum
        (fun d => diffCount A d * (diffCount A d - 2)) =
        ((posDiffs A).filter (fun d => diffCount A d = 3)).sum (fun _ => 3) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_filter] at hd
      rw [hd.2]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
    unfold diffMultCount
    ring
  have hlin_pt : (posDiffs A).sum (fun d => diffCount A d) =
      (posDiffs A).sum (fun d =>
        (if diffCount A d = 1 then 1 else 0) +
        (if diffCount A d = 2 then 2 else 0) +
        (if diffCount A d = 3 then 3 else 0)) := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hpos : 1 ≤ diffCount A d := by
      rcases mem_posDiffs_iff.mp hd with ⟨_, a, ha, had⟩
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, had⟩⟩
    have hle := hcap d hd
    have hcases : diffCount A d = 1 ∨ diffCount A d = 2 ∨ diffCount A d = 3 := by omega
    rcases hcases with h | h | h <;> simp [h]
  rw [sum_diffCount_eq_choose_two, Finset.sum_add_distrib, Finset.sum_add_distrib] at hlin_pt
  have hn1 : (posDiffs A).sum (fun d => if diffCount A d = 1 then 1 else 0) = diffMultCount A 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; rfl
  have hn2 : (posDiffs A).sum (fun d => if diffCount A d = 2 then 2 else 0) = 2 * diffMultCount A 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; unfold diffMultCount; ring
  have hn3 : (posDiffs A).sum (fun d => if diffCount A d = 3 then 3 else 0) = 3 * diffMultCount A 3 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; unfold diffMultCount; ring
  rw [hn1, hn2, hn3] at hlin_pt
  have hid := theorem24_mult3_threshold_identity A hA
  rw [hsum3] at hid
  omega

/-!
## Section 3: Triangle-Free Rectangle Graph `G_a`, Hilbert 3-Cube & Punctured 3-Cube Lock
-/

/-- Adjacency in the vertex rectangle graph `G_a` on `A \ {a}`:
`c` and `d` are adjacent iff `c + d - a ∈ A` (written subtraction-free as `∃ w ∈ A, w + a = c + d`). -/
def RectAdj (A : Finset ℕ) (a c d : ℕ) : Prop :=
  c ∈ A ∧ d ∈ A ∧ c ≠ a ∧ d ≠ a ∧ c ≠ d ∧ ∃ w ∈ A, w + a = c + d

/-- **Theorem 24C-1 (Unconditional Triangle-Free Rectangle Graph `G_a`).**
In any `B₂[2]` set `A`, for every `a ∈ A`, the rectangle graph `G_a` is strictly triangle-free
with zero degeneracies. -/
theorem theorem24_rectGraph_triangle_free {A : Finset ℕ} (hA : IsB22 A)
    {a c₁ c₂ c₃ : ℕ}
    (h12 : RectAdj A a c₁ c₂) (h23 : RectAdj A a c₂ c₃) (h13 : RectAdj A a c₁ c₃) : False := by
  rcases h12 with ⟨hc₁, hc₂, hc₁a, hc₂a, hc12, w₁₂, hw₁₂, hsum12⟩
  rcases h23 with ⟨_, hc₃, _, hc₃a, hc23, w₂₃, hw₂₃, hsum23⟩
  rcases h13 with ⟨_, _, _, _, hc13, w₁₃, hw₁₃, hsum13⟩
  exact not_three_unordered_pairs hA
    hc₁ hw₂₃ rfl
    hc₂ hw₁₃ (by omega)
    hc₃ hw₁₂ (by omega)
    (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
    (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
    (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)

/-- **Theorem 24C-2 (Hilbert 3-Cube / Product-Depth ≤ 2 Lock).**
No `B₂[2]` set `A` can contain a Hilbert 3-cube `a + {0, d₁} + {0, d₂} + {0, d₃}` with
positive steps `d₁, d₂, d₃` that are not all equal. -/
theorem theorem24_no_hilbert_3cube {A : Finset ℕ} (hA : IsB22 A)
    {a d₁ d₂ d₃ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hnot_eq : ¬ (d₁ = d₂ ∧ d₂ = d₃))
    (h000 : a ∈ A)
    (h100 : a + d₁ ∈ A) (h010 : a + d₂ ∈ A) (h001 : a + d₃ ∈ A)
    (h110 : a + d₁ + d₂ ∈ A) (h101 : a + d₁ + d₃ ∈ A) (h011 : a + d₂ + d₃ ∈ A)
    (h111 : a + d₁ + d₂ + d₃ ∈ A) : False := by
  by_cases h12 : d₁ ≠ d₂
  · exact not_three_unordered_pairs hA
      h000 h111 (by omega : a + (a + d₁ + d₂ + d₃) = 2 * a + d₁ + d₂ + d₃)
      h100 h011 (by omega)
      h010 h101 (by omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
  · have h23 : d₂ ≠ d₃ := by omega
    exact not_three_unordered_pairs hA
      h000 h111 (by omega : a + (a + d₁ + d₂ + d₃) = 2 * a + d₁ + d₂ + d₃)
      h010 h101 (by omega)
      h001 h110 (by omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)

def rectSet (a d₁ d₂ : ℕ) : Finset ℕ :=
  {a, a + d₁, a + d₂, a + d₁ + d₂}

private lemma card_inter_four_le_two {A : Finset ℕ} {x₀ x₁ x₂ x₃ : ℕ}
    (h012 : ¬ (x₀ ∈ A ∧ x₁ ∈ A ∧ x₂ ∈ A))
    (h013 : ¬ (x₀ ∈ A ∧ x₁ ∈ A ∧ x₃ ∈ A))
    (h023 : ¬ (x₀ ∈ A ∧ x₂ ∈ A ∧ x₃ ∈ A))
    (h123 : ¬ (x₁ ∈ A ∧ x₂ ∈ A ∧ x₃ ∈ A)) :
    (({x₀, x₁, x₂, x₃} : Finset ℕ) ∩ A).card ≤ 2 := by
  have hbound : ∀ u v : ℕ,
      (∀ y ∈ ({x₀, x₁, x₂, x₃} : Finset ℕ), y ∈ A → y = u ∨ y = v) →
      (({x₀, x₁, x₂, x₃} : Finset ℕ) ∩ A).card ≤ 2 := by
    intro u v huv
    have hsub : (({x₀, x₁, x₂, x₃} : Finset ℕ) ∩ A) ⊆ ({u, v} : Finset ℕ) := by
      intro y hy
      rw [Finset.mem_inter] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact huv y hy.1 hy.2
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le u {v}).trans (by simp))
  by_cases a0 : x₀ ∈ A <;> by_cases a1 : x₁ ∈ A <;>
    by_cases a2 : x₂ ∈ A <;> by_cases a3 : x₃ ∈ A
  · exact absurd ⟨a0, a1, a2⟩ h012
  · exact absurd ⟨a0, a1, a2⟩ h012
  · exact absurd ⟨a0, a1, a3⟩ h013
  · exact hbound x₀ x₁ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact absurd ⟨a0, a2, a3⟩ h023
  · exact hbound x₀ x₂ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact hbound x₀ x₃ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact hbound x₀ x₀ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact absurd ⟨a1, a2, a3⟩ h123
  · exact hbound x₁ x₂ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact hbound x₁ x₃ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact hbound x₁ x₁ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact hbound x₂ x₃ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact hbound x₂ x₂ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact hbound x₃ x₃ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)
  · exact hbound x₀ x₀ (by intro y hy hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> tauto)

/-- **Theorem 24C-3 (Punctured 3-Cube / Rectangle-Translate Intersection Lock).**
If `R = {a, a + d₁, a + d₂, a + d₁ + d₂} ⊆ A` (`0 < d₁ < d₂`) lies in a `B₂[2]` set `A`,
then for every non-degenerate translate base `b` (`b - a ∉ {0, ±d₁, ±d₂}`),
`|{b, b + d₁, b + d₂, b + d₁ + d₂} ∩ A| ≤ 2`. -/
theorem theorem24_punctured_cube_lock {A : Finset ℕ} (hA : IsB22 A)
    {a b d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (ha : a ∈ A) (ha1 : a + d₁ ∈ A) (ha2 : a + d₂ ∈ A) (ha12 : a + d₁ + d₂ ∈ A)
    (hne0 : b ≠ a) (hne1 : b ≠ a + d₁) (hne2 : b ≠ a + d₂)
    (hne1' : a ≠ b + d₁) (hne2' : a ≠ b + d₂) :
    ((rectSet b d₁ d₂) ∩ A).card ≤ 2 := by
  unfold rectSet
  refine card_inter_four_le_two ?_ ?_ ?_ ?_
  · rintro ⟨hb, hb1, hb2⟩
    exact not_three_unordered_pairs hA
      ha12 hb (by omega : (a + d₁ + d₂) + b = a + b + d₁ + d₂)
      ha2 hb1 (by omega)
      ha1 hb2 (by omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
  · rintro ⟨hb, hb1, hb12⟩
    exact not_three_unordered_pairs hA
      ha2 hb1 (by omega : (a + d₂) + (b + d₁) = a + b + d₁ + d₂)
      ha hb12 (by omega)
      ha12 hb (by omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
  · rintro ⟨hb, hb2, hb12⟩
    exact not_three_unordered_pairs hA
      ha1 hb2 (by omega : (a + d₁) + (b + d₂) = a + b + d₁ + d₂)
      ha hb12 (by omega)
      ha12 hb (by omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
  · rintro ⟨hb1, hb2, hb12⟩
    exact not_three_unordered_pairs hA
      ha hb12 (by omega : a + (b + d₁ + d₂) = a + b + d₁ + d₂)
      ha1 hb2 (by omega)
      ha2 hb1 (by omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)
      (by rw [ne_eq, mkOrderedPair_eq_iff]; omega)

/-!
## Section 4: `U₁`-Conflict Graph Independence & Zero-Conflict Product Theorem
-/

def IsM1Blocked (A₀ : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ∈ satSums A₀, ∃ a ∈ A₀, a + x = s

def U1Conflict (A₀ : Finset ℕ) (u v : ℕ) : Prop :=
  u ≠ v ∧ ∃ s ∈ u1Sums A₀, (∃ a ∈ A₀, a + u = s) ∧ (∃ b ∈ A₀, b + v = s)

/-- **Theorem 24D-1 (M1 Avoidance & `G_{U₁}` Independence of Disjoint Extensions).**
If `A₀ ∪ A₁` is `B₂[2]` and `A₀ ∩ A₁ = ∅`, then every `x ∈ A₁` is M1-unblocked and
`A₁` is an independent set in the `U₁`-conflict graph `U1Conflict A₀`. -/
theorem theorem24_u1_conflict_independent {A₀ A₁ : Finset ℕ}
    (hB22 : IsB22 (A₀ ∪ A₁)) (hdisj : Disjoint A₀ A₁) :
    (∀ x ∈ A₁, ¬ IsM1Blocked A₀ x) ∧
      (∀ u ∈ A₁, ∀ v ∈ A₁, ¬ U1Conflict A₀ u v) := by
  constructor
  · intro x hx ⟨s, hs, a, ha, hax⟩
    simp only [satSums, Finset.mem_filter] at hs
    have hne : (unorderedSumReps A₀ s).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨⟨x₁, y₁⟩, hm₁⟩
    have hne2 : ((unorderedSumReps A₀ s).erase (x₁, y₁)).Nonempty := by
      refine Finset.ne_empty_iff_nonempty.mp ?_
      intro hemp
      have h1 := Finset.card_erase_of_mem hm₁
      rw [hemp, Finset.card_empty] at h1
      omega
    rcases hne2 with ⟨⟨x₂, y₂⟩, hm₂'⟩
    rw [Finset.mem_erase] at hm₂'
    rcases hm₂' with ⟨hne12, hm₂⟩
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hm₁ hm₂
    have hx_not_A₀ : x ∉ A₀ := Finset.disjoint_right.mp hdisj hx
    have hax_ne1 : mkOrderedPair a x ≠ mkOrderedPair x₁ y₁ := by
      rw [ne_eq, mkOrderedPair_eq_iff]
      rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact hx_not_A₀ hm₁.1.2
      · exact hx_not_A₀ hm₁.1.1
    have hax_ne2 : mkOrderedPair a x ≠ mkOrderedPair x₂ y₂ := by
      rw [ne_eq, mkOrderedPair_eq_iff]
      rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact hx_not_A₀ hm₂.1.2
      · exact hx_not_A₀ hm₂.1.1
    have h12 : mkOrderedPair x₁ y₁ ≠ mkOrderedPair x₂ y₂ := by
      rw [ne_eq, mkOrderedPair_eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne12 rfl
      · have : x₁ = y₁ := by omega
        subst this
        exact hne12 rfl
    exact not_three_unordered_pairs hB22
      (Finset.mem_union_left A₁ hm₁.1.1) (Finset.mem_union_left A₁ hm₁.1.2) hm₁.2.2
      (Finset.mem_union_left A₁ hm₂.1.1) (Finset.mem_union_left A₁ hm₂.1.2) hm₂.2.2
      (Finset.mem_union_left A₁ ha) (Finset.mem_union_right A₀ hx) hax
      h12 hax_ne1.symm hax_ne2.symm
  · intro u hu v hv ⟨huv, s, hs, ⟨a, ha, hau⟩, ⟨b, hb, hbv⟩⟩
    simp only [u1Sums, Finset.mem_filter] at hs
    have hne : (unorderedSumReps A₀ s).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨⟨x, y⟩, hxy⟩
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hxy
    have hu_not_A₀ : u ∉ A₀ := Finset.disjoint_right.mp hdisj hu
    have hv_not_A₀ : v ∉ A₀ := Finset.disjoint_right.mp hdisj hv
    have h01 : mkOrderedPair x y ≠ mkOrderedPair a u := by
      rw [ne_eq, mkOrderedPair_eq_iff]
      rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
      · exact hu_not_A₀ hxy.1.2
      · exact hu_not_A₀ hxy.1.1
    have h02 : mkOrderedPair x y ≠ mkOrderedPair b v := by
      rw [ne_eq, mkOrderedPair_eq_iff]
      rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
      · exact hv_not_A₀ hxy.1.2
      · exact hv_not_A₀ hxy.1.1
    have h12 : mkOrderedPair a u ≠ mkOrderedPair b v := by
      rw [ne_eq, mkOrderedPair_eq_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact huv h
      · exact hv_not_A₀ (h ▸ ha)
    exact not_three_unordered_pairs hB22
      (Finset.mem_union_left A₁ hxy.1.1) (Finset.mem_union_left A₁ hxy.1.2) hxy.2.2
      (Finset.mem_union_left A₁ ha) (Finset.mem_union_right A₀ hu) hau
      (Finset.mem_union_left A₁ hb) (Finset.mem_union_right A₀ hv) hbv
      h01 h02 h12

def prodSet (m : ℕ) (B H : Finset ℕ) : Finset ℕ :=
  B.biUnion (fun b => H.image (fun h => m * b + h))

private lemma nat_div_eq_of_mul_add_eq {m q₁ q₂ r₁ r₂ : ℕ}
    (hr₁ : r₁ < m) (hr₂ : r₂ < m) (heq : m * q₁ + r₁ = m * q₂ + r₂) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | heq' | hgt
  · have h1 : m * (q₁ + 1) ≤ m * q₂ := Nat.mul_le_mul_left m hlt
    have h2 : m * (q₁ + 1) = m * q₁ + m := by ring
    omega
  · exact heq'
  · have h1 : m * (q₂ + 1) ≤ m * q₁ := Nat.mul_le_mul_left m hgt
    have h2 : m * (q₂ + 1) = m * q₂ + m := by ring
    omega

/-- **Theorem 24D-2 (Zero Sum-Overlap for Zero-Carry Sidon Products).**
If `B₀ ∪ B₁` is Sidon, `B₀ ∩ B₁ = ∅`, and `h₁ + h₂ < m` for all `h₁, h₂ ∈ H`,
then `(m B₀ + H) + (m B₁ + H)` is completely disjoint from `(m B₀ + H) + (m B₀ + H)`. -/
theorem theorem24_prod_zero_sum_overlap {m : ℕ} {B₀ B₁ H : Finset ℕ}
    (hB : IsSidon (B₀ ∪ B₁)) (hdisj : Disjoint B₀ B₁)
    (hm : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ + h₂ < m)
    {a x : ℕ} (ha : a ∈ prodSet m B₀ H) (hx : x ∈ prodSet m B₁ H) :
    a + x ∉ sumSet (prodSet m B₀ H) := by
  intro hmem
  simp only [prodSet, sumSet, Finset.mem_biUnion, Finset.mem_image] at ha hx hmem
  rcases ha with ⟨b₀, hb₀, h₀, hh₀, rfl⟩
  rcases hx with ⟨b₁, hb₁, h₁, hh₁, rfl⟩
  rcases hmem with ⟨_, ⟨b₂, hb₂, h₂, hh₂, rfl⟩, _, ⟨b₃, hb₃, h₃, hh₃, rfl⟩, hsum⟩
  have hmul : m * (b₀ + b₁) + (h₀ + h₁) = m * (b₂ + b₃) + (h₂ + h₃) := by
    have hL : m * b₀ + h₀ + (m * b₁ + h₁) = m * (b₀ + b₁) + (h₀ + h₁) := by ring
    have hR : m * b₂ + h₂ + (m * b₃ + h₃) = m * (b₂ + b₃) + (h₂ + h₃) := by ring
    omega
  have hbq : b₀ + b₁ = b₂ + b₃ :=
    nat_div_eq_of_mul_add_eq (hm h₀ hh₀ h₁ hh₁) (hm h₂ hh₂ h₃ hh₃) hmul
  have hm1 : mkOrderedPair b₀ b₁ ∈ unorderedSumReps (B₀ ∪ B₁) (b₀ + b₁) :=
    mkOrderedPair_mem_unorderedSumReps
      (Finset.mem_union_left B₁ hb₀) (Finset.mem_union_right B₀ hb₁) rfl
  have hm2 : mkOrderedPair b₂ b₃ ∈ unorderedSumReps (B₀ ∪ B₁) (b₀ + b₁) :=
    mkOrderedPair_mem_unorderedSumReps
      (Finset.mem_union_left B₁ hb₂) (Finset.mem_union_left B₁ hb₃) hbq.symm
  have heq := Finset.card_le_one.mp (hB (b₀ + b₁)) _ hm1 _ hm2
  rw [mkOrderedPair_eq_iff] at heq
  rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Finset.disjoint_left.mp hdisj hb₃ hb₁
  · exact Finset.disjoint_left.mp hdisj hb₂ hb₁

/-- **Corollary 24D-3 (Zero M1 Blocking & Zero `G_{U₁}` Degree for Zero-Carry Sidon Products).**
Every `x ∈ m B₁ + H` is M1-unblocked and an isolated vertex of `U1Conflict (m B₀ + H)`. -/
theorem theorem24_prod_isolated_in_u1_graph {m : ℕ} {B₀ B₁ H : Finset ℕ}
    (hB : IsSidon (B₀ ∪ B₁)) (hdisj : Disjoint B₀ B₁)
    (hm : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ + h₂ < m)
    {x : ℕ} (hx : x ∈ prodSet m B₁ H) :
    ¬ IsM1Blocked (prodSet m B₀ H) x ∧
      ∀ y : ℕ, ¬ U1Conflict (prodSet m B₀ H) x y := by
  constructor
  · rintro ⟨s, hs, a, ha, hax⟩
    simp only [satSums, Finset.mem_filter] at hs
    exact theorem24_prod_zero_sum_overlap hB hdisj hm ha hx (hax.symm ▸ hs.1)
  · rintro y ⟨_, s, hs, ⟨a, ha, hax⟩, _⟩
    simp only [u1Sums, Finset.mem_filter] at hs
    exact theorem24_prod_zero_sum_overlap hB hdisj hm ha hx (hax.symm ▸ hs.1)

end Erdos158Cubes
