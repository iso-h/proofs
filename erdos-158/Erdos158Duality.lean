/-
  Erdos158Duality.lean
  Companion formalization for Erdős Problem #158:
    - Theorem 12: Exact Cross-Difference / Shared-Difference / Cross-Sum Triple Duality
    - Theorem 12(a) (Horn A): Zero-Deletion B₂[2] Composition of Complementary Sidon Blocks
    - Theorem 12(b) (Horn B): Universal Shared-Difference Cap `2 * ∑ r₁(d') r₂(d') ≤ |A₁| |A₂|`
    - 3-Fiber Overlap Identity: `∑_{d₁<d₂} C(|S_{d₁} ∩ S_{d₂}|, 2) = ∑_Δ C(|S_Δ|, 3)`

  Target: leanprover/lean4:v4.38.0-rc2 + Mathlib
  Status: Standalone draft with zero `sorry`s (to be compiled with Mathlib v4.38.0-rc2).
-/

import Mathlib

namespace Erdos158Duality

open Finset
open scoped BigOperators

/-! ### 1. Core Definitions -/

/-- Ordered pair difference count: `|{(a, b) ∈ A × A : b = a + d}|`. -/
def diffCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.2 = p.1 + d)).card

/-- Difference fiber `S_d(A) = {a ∈ A : a + d ∈ A}`. -/
def fiber (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter (fun a => a + d ∈ A)

/-- Cross-difference count: `|{(a₁, a₂) ∈ A₁ × A₂ : a₂ = a₁ + d}|`. -/
def crossDiffCount (A₁ A₂ : Finset ℕ) (d : ℕ) : ℕ :=
  ((A₁ ×ˢ A₂).filter (fun p => p.2 = p.1 + d)).card

/-- Cross-sum count: `|{(a₁, a₂) ∈ A₁ × A₂ : a₁ + a₂ = n}|`. -/
def crossSumCount (A₁ A₂ : Finset ℕ) (n : ℕ) : ℕ :=
  ((A₁ ×ˢ A₂).filter (fun p => p.1 + p.2 = n)).card

/-- Ordered pair sum count: `|{(a, b) ∈ A × A : a + b = n}|`. -/
def sumCount (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card

/-- Diagonal sums `{2 * a : a ∈ A}`. -/
def diagSums (A : Finset ℕ) : Finset ℕ :=
  A.image (fun a => 2 * a)

/-- Finite `B₂[2]` predicate in ordered representation form. -/
def IsB22 (A : Finset ℕ) : Prop :=
  (∀ n ∈ diagSums A, sumCount A n ≤ 3) ∧
  (∀ n ∉ diagSums A, sumCount A n ≤ 4)

/-- Finite Sidon (`B₂[1]`) predicate. -/
def IsSidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Image of cross-differences `a₂ - a₁` over `A₁ × A₂`. -/
def crossDiffSet (A₁ A₂ : Finset ℕ) : Finset ℕ :=
  (A₁ ×ˢ A₂).image (fun p => p.2 - p.1)

/-- Image of cross-sums `a₁ + a₂` over `A₁ × A₂`. -/
def crossSumSet (A₁ A₂ : Finset ℕ) : Finset ℕ :=
  (A₁ ×ˢ A₂).image (fun p => p.1 + p.2)

lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  have hc := Nat.choose_two_right k
  cases k with
  | zero => simp
  | succ m =>
    have hc' : (m + 1).choose 2 = (m + 1) * m / 2 := by simpa using hc
    have heven : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
    rw [hc', Nat.mul_div_cancel' heven, Nat.add_sub_cancel]

lemma fiber_card_eq_diffCount (A : Finset ℕ) (d : ℕ) :
    (fiber A d).card = diffCount A d := by
  unfold fiber diffCount
  refine Finset.card_bij (fun a _ => (a, a + d)) ?_ ?_ ?_
  · intro a ha
    have h := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2⟩, rfl⟩
  · intro a₁ _ a₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨a, b⟩ h
    have h' := Finset.mem_filter.mp h
    have hp := Finset.mem_product.mp h'.1
    refine ⟨a, Finset.mem_filter.mpr ⟨hp.1, by rw [← h'.2]; exact hp.2⟩, ?_⟩
    exact Prod.ext rfl h'.2.symm

lemma sum_crossSumCount_eq_card_mul (A₁ A₂ : Finset ℕ) :
    ∑ n ∈ crossSumSet A₁ A₂, crossSumCount A₁ A₂ n = A₁.card * A₂.card := by
  have h := Finset.card_eq_sum_card_image (fun p : ℕ × ℕ => p.1 + p.2) (A₁ ×ˢ A₂)
  rw [Finset.card_product] at h
  simpa [crossSumSet, crossSumCount] using h.symm

/-! ### 2. Theorem 12 — Exact Triple Duality -/

/-- Helper: counting ordered pairs `(p, q) ∈ (A₁ × A₂)²` with `p.1 < q.1` and equal
cross-difference equals `∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d'`. -/
lemma card_crossDiff_ordered_pairs_eq_shared (A₁ A₂ D : Finset ℕ)
    (hsep : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, a₁ < a₂)
    (hD : ∀ a₁ ∈ A₁, ∀ a₁' ∈ A₁, a₁ < a₁' → a₁' - a₁ ∈ D)
    (h0 : 0 ∉ D) :
    (((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
      (fun q => q.1.1 < q.2.1 ∧ q.1.2 + q.2.1 = q.2.2 + q.1.1)).card =
    ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d' := by
  let _ := hsep
  classical
  have hpart :
      ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
          (fun q => q.1.1 < q.2.1 ∧ q.1.2 + q.2.1 = q.2.2 + q.1.1) =
        D.biUnion (fun d' =>
          (((A₁ ×ˢ A₁).filter (fun p => p.2 = p.1 + d')) ×ˢ
           ((A₂ ×ˢ A₂).filter (fun p => p.2 = p.1 + d'))).image
            (fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2)))) := by
    ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨⟨ha₁, ha₂⟩, ⟨ha₁', ha₂'⟩⟩, hlt, heq⟩
      refine ⟨a₁' - a₁, hD a₁ ha₁ a₁' ha₁' hlt, a₁, a₁', a₂, a₂', ?_, rfl⟩
      exact ⟨⟨⟨ha₁, ha₁'⟩, by omega⟩, ⟨⟨ha₂, ha₂'⟩, by omega⟩⟩
    · rintro ⟨d', hd', x₁, x₁', x₂, x₂', ⟨⟨⟨hx₁, hx₁'⟩, h1⟩, ⟨⟨hx₂, hx₂'⟩, h2⟩⟩, hmk⟩
      have hdpos : 0 < d' := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ hd'))
      have := Prod.mk.inj hmk
      have e1 := Prod.mk.inj this.1
      have e2 := Prod.mk.inj this.2
      rcases e1 with ⟨rfl, rfl⟩; rcases e2 with ⟨rfl, rfl⟩
      exact ⟨⟨⟨hx₁, hx₂⟩, ⟨hx₁', hx₂'⟩⟩, by omega, by omega⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_product]; rfl
    · rintro ⟨⟨x₁, x₁'⟩, ⟨x₂, x₂'⟩⟩ ⟨⟨y₁, y₁'⟩, ⟨y₂, y₂'⟩⟩ h
      have hp := Prod.mk.inj h
      have h1 := Prod.mk.inj hp.1
      have h2 := Prod.mk.inj hp.2
      exact Prod.ext (Prod.ext h1.1 h2.1) (Prod.ext h1.2 h2.2)
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩ h1 h2
    simp only [mem_image, mem_filter, mem_product, Prod.exists] at h1 h2
    obtain ⟨x₁, x₁', x₂, x₂', ⟨⟨_, hx⟩, _⟩, hm1⟩ := h1
    obtain ⟨y₁, y₁', y₂, y₂', ⟨⟨_, hy⟩, _⟩, hm2⟩ := h2
    have p1 := Prod.mk.inj hm1
    have p2 := Prod.mk.inj hm2
    have e1 := (Prod.mk.inj p1.1).1
    have e2 := (Prod.mk.inj p1.2).1
    have f1 := (Prod.mk.inj p2.1).1
    have f2 := (Prod.mk.inj p2.2).1
    omega

/-- **Theorem 12 (Part 1):**
`∑ d ∈ crossDiffSet A₁ A₂, (crossDiffCount A₁ A₂ d).choose 2 = ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d'`. -/
theorem theorem12_crossDiff_eq_shared (A₁ A₂ D : Finset ℕ)
    (hsep : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, a₁ < a₂)
    (hD : ∀ a₁ ∈ A₁, ∀ a₁' ∈ A₁, a₁ < a₁' → a₁' - a₁ ∈ D)
    (h0 : 0 ∉ D) :
    ∑ d ∈ crossDiffSet A₁ A₂, (crossDiffCount A₁ A₂ d).choose 2 =
      ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d' := by
  classical
  have h2 :
      2 * ∑ d ∈ crossDiffSet A₁ A₂, (crossDiffCount A₁ A₂ d).choose 2 =
      2 * ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d' := by
    have hlhs :
        2 * ∑ d ∈ crossDiffSet A₁ A₂, (crossDiffCount A₁ A₂ d).choose 2 =
          (((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
            (fun q => q.1 ≠ q.2 ∧ q.1.2 + q.2.1 = q.2.2 + q.1.1)).card := by
      rw [Finset.mul_sum]
      have hpart :
          ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
              (fun q => q.1 ≠ q.2 ∧ q.1.2 + q.2.1 = q.2.2 + q.1.1) =
            (crossDiffSet A₁ A₂).biUnion (fun d =>
              ((A₁ ×ˢ A₂).filter (fun p => p.2 = p.1 + d)).offDiag) := by
        ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩
        simp only [mem_filter, mem_product, mem_biUnion, mem_offDiag, crossDiffSet, mem_image,
          Prod.exists]
        constructor
        · rintro ⟨⟨⟨ha₁, ha₂⟩, ⟨ha₁', ha₂'⟩⟩, hne, heq⟩
          have hs1 : a₁ < a₂ := hsep a₁ ha₁ a₂ ha₂
          have hs2 : a₁' < a₂' := hsep a₁' ha₁' a₂' ha₂'
          refine ⟨a₂ - a₁, ⟨a₁, a₂, ⟨ha₁, ha₂⟩, rfl⟩,
            ⟨⟨ha₁, ha₂⟩, by omega⟩, ⟨⟨ha₁', ha₂'⟩, by omega⟩, hne⟩
        · rintro ⟨d, _, ⟨⟨ha₁, ha₂⟩, h1⟩, ⟨⟨ha₁', ha₂'⟩, h2⟩, hne⟩
          exact ⟨⟨⟨ha₁, ha₂⟩, ⟨ha₁', ha₂'⟩⟩, hne, by omega⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [two_mul_choose_two, Finset.offDiag_card]
        unfold crossDiffCount
        cases ((A₁ ×ˢ A₂).filter (fun p => p.2 = p.1 + d)).card with
        | zero => simp
        | succ k => simp [sq]; ring
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨⟨a₁, a₂⟩, _⟩ h1 h2
        simp only [mem_offDiag, mem_filter] at h1 h2
        omega
    rw [hlhs, ← card_crossDiff_ordered_pairs_eq_shared A₁ A₂ D hsep hD h0]
    set S := ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
      (fun q => q.1 ≠ q.2 ∧ q.1.2 + q.2.1 = q.2.2 + q.1.1)
    set Slt := S.filter (fun q => q.1.1 < q.2.1)
    set Sgt := S.filter (fun q => q.2.1 < q.1.1)
    have hSlt_eq : Slt = ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
        (fun q => q.1.1 < q.2.1 ∧ q.1.2 + q.2.1 = q.2.2 + q.1.1) := by
      ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩
      simp only [Slt, S, mem_filter]
      constructor
      · rintro ⟨⟨hp, _, heq⟩, hlt⟩; exact ⟨hp, hlt, heq⟩
      · rintro ⟨hp, hlt, heq⟩
        exact ⟨⟨hp, fun h => by have := (Prod.mk.inj h).1; omega, heq⟩, hlt⟩
    have hsplit : S.card = Slt.card + Sgt.card := by
      have hpart : S = Slt ∪ Sgt := by
        ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩
        simp only [Slt, Sgt, S, mem_union, mem_filter]
        constructor
        · rintro ⟨hp, hne, heq⟩
          rcases lt_trichotomy a₁ a₁' with h | h | h
          · exact Or.inl ⟨⟨hp, hne, heq⟩, h⟩
          · exfalso; apply hne; exact Prod.ext h (by omega)
          · exact Or.inr ⟨⟨hp, hne, heq⟩, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hd : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Slt, Sgt, mem_filter] at h1 h2; omega
      rw [hpart, Finset.card_union_of_disjoint hd]
    have hsymm : Sgt.card = Slt.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · rintro ⟨p, r⟩ hq
        simp only [Sgt, Slt, S, mem_filter, mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, Ne.symm hq.1.2.1, by omega⟩, hq.2⟩
      · rintro ⟨p₁, r₁⟩ _ ⟨p₂, r₂⟩ _ h
        have hp := Prod.mk.inj h; exact Prod.ext hp.2 hp.1
      · rintro ⟨p, r⟩ hq
        refine ⟨(r, p), ?_, rfl⟩
        simp only [Sgt, Slt, S, mem_filter, mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, Ne.symm hq.1.2.1, by omega⟩, hq.2⟩
    rw [hsplit, hsymm, ← hSlt_eq]
    ring
  omega

/-- Helper: counting ordered pairs `(p, q) ∈ (A₁ × A₂)²` with `p.1 < q.1` and equal
cross-sum equals `∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d'`. -/
lemma card_crossSum_ordered_pairs_eq_shared (A₁ A₂ D : Finset ℕ)
    (hD : ∀ a₁ ∈ A₁, ∀ a₁' ∈ A₁, a₁ < a₁' → a₁' - a₁ ∈ D)
    (h0 : 0 ∉ D) :
    (((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
      (fun q => q.1.1 < q.2.1 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
    ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d' := by
  classical
  have hpart :
      ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
          (fun q => q.1.1 < q.2.1 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2) =
        D.biUnion (fun d' =>
          (((A₁ ×ˢ A₁).filter (fun p => p.2 = p.1 + d')) ×ˢ
           ((A₂ ×ˢ A₂).filter (fun p => p.2 = p.1 + d'))).image
            (fun r => ((r.1.1, r.2.2), (r.1.2, r.2.1)))) := by
    ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨⟨ha₁, ha₂⟩, ⟨ha₁', ha₂'⟩⟩, hlt, heq⟩
      refine ⟨a₁' - a₁, hD a₁ ha₁ a₁' ha₁' hlt, a₁, a₁', a₂', a₂, ?_, rfl⟩
      exact ⟨⟨⟨ha₁, ha₁'⟩, by omega⟩, ⟨⟨ha₂', ha₂⟩, by omega⟩⟩
    · rintro ⟨d', hd', x₁, x₁', x₂', x₂, ⟨⟨⟨hx₁, hx₁'⟩, h1⟩, ⟨⟨hx₂', hx₂⟩, h2⟩⟩, hmk⟩
      have hdpos : 0 < d' := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ hd'))
      have hp := Prod.mk.inj hmk
      have e1 := Prod.mk.inj hp.1
      have e2 := Prod.mk.inj hp.2
      rcases e1 with ⟨rfl, rfl⟩; rcases e2 with ⟨rfl, rfl⟩
      exact ⟨⟨⟨hx₁, hx₂⟩, ⟨hx₁', hx₂'⟩⟩, by omega, by omega⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_product]; rfl
    · rintro ⟨⟨x₁, x₁'⟩, ⟨x₂, x₂'⟩⟩ ⟨⟨y₁, y₁'⟩, ⟨y₂, y₂'⟩⟩ h
      have hp := Prod.mk.inj h
      have h1 := Prod.mk.inj hp.1
      have h2 := Prod.mk.inj hp.2
      exact Prod.ext (Prod.ext h1.1 h2.1) (Prod.ext h2.2 h1.2)
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩ h1 h2
    simp only [mem_image, mem_filter, mem_product, Prod.exists] at h1 h2
    obtain ⟨x₁, x₁', x₂, x₂', ⟨⟨_, hx⟩, _⟩, hm1⟩ := h1
    obtain ⟨y₁, y₁', y₂, y₂', ⟨⟨_, hy⟩, _⟩, hm2⟩ := h2
    have p1 := Prod.mk.inj hm1
    have p2 := Prod.mk.inj hm2
    have e1 := (Prod.mk.inj p1.1).1
    have e2 := (Prod.mk.inj p1.2).1
    have f1 := (Prod.mk.inj p2.1).1
    have f2 := (Prod.mk.inj p2.2).1
    omega

/-- **Theorem 12 (Part 2):**
`∑ n ∈ crossSumSet A₁ A₂, (crossSumCount A₁ A₂ n).choose 2 = ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d'`. -/
theorem theorem12_crossSum_eq_shared (A₁ A₂ D : Finset ℕ)
    (hD : ∀ a₁ ∈ A₁, ∀ a₁' ∈ A₁, a₁ < a₁' → a₁' - a₁ ∈ D)
    (h0 : 0 ∉ D) :
    ∑ n ∈ crossSumSet A₁ A₂, (crossSumCount A₁ A₂ n).choose 2 =
      ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d' := by
  classical
  have h2 :
      2 * ∑ n ∈ crossSumSet A₁ A₂, (crossSumCount A₁ A₂ n).choose 2 =
      2 * ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d' := by
    have hlhs :
        2 * ∑ n ∈ crossSumSet A₁ A₂, (crossSumCount A₁ A₂ n).choose 2 =
          (((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
            (fun q => q.1 ≠ q.2 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
      rw [Finset.mul_sum]
      have hpart :
          ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
              (fun q => q.1 ≠ q.2 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2) =
            (crossSumSet A₁ A₂).biUnion (fun n =>
              ((A₁ ×ˢ A₂).filter (fun p => p.1 + p.2 = n)).offDiag) := by
        ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩
        simp only [mem_filter, mem_product, mem_biUnion, mem_offDiag, crossSumSet, mem_image,
          Prod.exists]
        constructor
        · rintro ⟨⟨⟨ha₁, ha₂⟩, ⟨ha₁', ha₂'⟩⟩, hne, heq⟩
          refine ⟨a₁ + a₂, ⟨a₁, a₂, ⟨ha₁, ha₂⟩, rfl⟩,
            ⟨⟨ha₁, ha₂⟩, rfl⟩, ⟨⟨ha₁', ha₂'⟩, heq.symm⟩, hne⟩
        · rintro ⟨n, _, ⟨⟨ha₁, ha₂⟩, h1⟩, ⟨⟨ha₁', ha₂'⟩, h2⟩, hne⟩
          exact ⟨⟨⟨ha₁, ha₂⟩, ⟨ha₁', ha₂'⟩⟩, hne, h1.trans h2.symm⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [two_mul_choose_two, Finset.offDiag_card]
        unfold crossSumCount
        cases ((A₁ ×ˢ A₂).filter (fun p => p.1 + p.2 = n)).card with
        | zero => simp
        | succ k => simp [sq]; ring
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨⟨a₁, a₂⟩, _⟩ h1 h2
        simp only [mem_offDiag, mem_filter] at h1 h2
        omega
    rw [hlhs, ← card_crossSum_ordered_pairs_eq_shared A₁ A₂ D hD h0]
    set S := ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
      (fun q => q.1 ≠ q.2 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2)
    set Slt := S.filter (fun q => q.1.1 < q.2.1)
    set Sgt := S.filter (fun q => q.2.1 < q.1.1)
    have hSlt_eq : Slt = ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter
        (fun q => q.1.1 < q.2.1 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2) := by
      ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩
      simp only [Slt, S, mem_filter]
      constructor
      · rintro ⟨⟨hp, _, heq⟩, hlt⟩; exact ⟨hp, hlt, heq⟩
      · rintro ⟨hp, hlt, heq⟩
        exact ⟨⟨hp, fun h => by have := (Prod.mk.inj h).1; omega, heq⟩, hlt⟩
    have hsplit : S.card = Slt.card + Sgt.card := by
      have hpart : S = Slt ∪ Sgt := by
        ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩
        simp only [Slt, Sgt, S, mem_union, mem_filter]
        constructor
        · rintro ⟨hp, hne, heq⟩
          rcases lt_trichotomy a₁ a₁' with h | h | h
          · exact Or.inl ⟨⟨hp, hne, heq⟩, h⟩
          · exfalso; apply hne; exact Prod.ext h (by omega)
          · exact Or.inr ⟨⟨hp, hne, heq⟩, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hd : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Slt, Sgt, mem_filter] at h1 h2; omega
      rw [hpart, Finset.card_union_of_disjoint hd]
    have hsymm : Sgt.card = Slt.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · rintro ⟨p, r⟩ hq
        simp only [Sgt, Slt, S, mem_filter, mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, Ne.symm hq.1.2.1, hq.1.2.2.symm⟩, hq.2⟩
      · rintro ⟨p₁, r₁⟩ _ ⟨p₂, r₂⟩ _ h
        have hp := Prod.mk.inj h; exact Prod.ext hp.2 hp.1
      · rintro ⟨p, r⟩ hq
        refine ⟨(r, p), ?_, rfl⟩
        simp only [Sgt, Slt, S, mem_filter, mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, Ne.symm hq.1.2.1, hq.1.2.2.symm⟩, hq.2⟩
    rw [hsplit, hsymm, ← hSlt_eq]
    ring
  omega

/-! ### 3. Theorem 12(a) (Horn A) — Zero-Deletion `B₂[2]` Composition -/

lemma crossSumCount_le_one_of_disjoint_diffs (A₁ A₂ : Finset ℕ)
    (hdisj : ∀ d > 0, diffCount A₁ d = 0 ∨ diffCount A₂ d = 0) (n : ℕ) :
    crossSumCount A₁ A₂ n ≤ 1 := by
  classical
  unfold crossSumCount
  rw [Finset.card_le_one]
  rintro ⟨a₁, a₂⟩ h1 ⟨a₁', a₂'⟩ h2
  simp only [mem_filter, mem_product] at h1 h2
  rcases lt_trichotomy a₁ a₁' with hlt | heq | hgt
  · exfalso
    set d := a₁' - a₁
    have hdpos : 0 < d := by omega
    have hd1 : 0 < diffCount A₁ d := by
      unfold diffCount
      exact Finset.card_pos.mpr ⟨(a₁, a₁'),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.1.1, h2.1.1⟩, by omega⟩⟩
    have hd2 : 0 < diffCount A₂ d := by
      unfold diffCount
      exact Finset.card_pos.mpr ⟨(a₂', a₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2.1.2, h1.1.2⟩, by omega⟩⟩
    rcases hdisj d hdpos with h0 | h0 <;> omega
  · exact Prod.ext heq (by omega)
  · exfalso
    set d := a₁ - a₁'
    have hdpos : 0 < d := by omega
    have hd1 : 0 < diffCount A₁ d := by
      unfold diffCount
      exact Finset.card_pos.mpr ⟨(a₁', a₁),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2.1.1, h1.1.1⟩, by omega⟩⟩
    have hd2 : 0 < diffCount A₂ d := by
      unfold diffCount
      exact Finset.card_pos.mpr ⟨(a₂, a₂'),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.1.2, h2.1.2⟩, by omega⟩⟩
    rcases hdisj d hdpos with h0 | h0 <;> omega

lemma sidon_sumCount_le_two (S : Finset ℕ) (hS : IsSidon S) (n : ℕ) :
    sumCount S n ≤ 2 := by
  classical
  set F := (S ×ˢ S).filter (fun p => p.1 + p.2 = n)
  by_cases hne : F.Nonempty
  · obtain ⟨⟨a, b⟩, hab⟩ := hne
    have hab' := Finset.mem_filter.mp hab
    have hp := Finset.mem_product.mp hab'.1
    have hsub : F ⊆ {(a, b), (b, a)} := by
      rintro ⟨c, d⟩ hcd
      have hcd' := Finset.mem_filter.mp hcd
      have hp' := Finset.mem_product.mp hcd'.1
      have heq : a + b = c + d := hab'.2.trans hcd'.2.symm
      rcases hS a hp.1 b hp.2 c hp'.1 d hp'.2 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    calc F.card ≤ ({(a, b), (b, a)} : Finset (ℕ × ℕ)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [sumCount, F, hne]

lemma sidon_diag_sumCount_eq_one (S : Finset ℕ) (hS : IsSidon S) {a : ℕ} (ha : a ∈ S) :
    sumCount S (2 * a) = 1 := by
  classical
  have : (S ×ˢ S).filter (fun p => p.1 + p.2 = 2 * a) = {(a, a)} := by
    ext ⟨c, d⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hc, hd⟩, heq⟩
      have := hS a ha a ha c hc d hd (by omega)
      omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨ha, ha⟩, by ring⟩
  unfold sumCount
  rw [this, Finset.card_singleton]

lemma sumCount_union_eq (A₁ A₂ : Finset ℕ)
    (hsep : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, a₁ < a₂) (n : ℕ) :
    sumCount (A₁ ∪ A₂) n =
      sumCount A₁ n + sumCount A₂ n + 2 * crossSumCount A₁ A₂ n := by
  classical
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact lt_irrefl x (hsep x h1 x h2)
  set P11 := (A₁ ×ˢ A₁).filter (fun p => p.1 + p.2 = n)
  set P22 := (A₂ ×ˢ A₂).filter (fun p => p.1 + p.2 = n)
  set P12 := (A₁ ×ˢ A₂).filter (fun p => p.1 + p.2 = n)
  set P21 := (A₂ ×ˢ A₁).filter (fun p => p.1 + p.2 = n)
  have hpart : ((A₁ ∪ A₂) ×ˢ (A₁ ∪ A₂)).filter (fun p => p.1 + p.2 = n) =
      (P11 ∪ P22) ∪ (P12 ∪ P21) := by
    ext ⟨a, b⟩
    simp only [P11, P22, P12, P21, mem_union, mem_filter, mem_product]
    tauto
  have hdisj1 : Disjoint P11 P22 := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [P11, P22, mem_filter, mem_product] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.1.1 h2.1.1
  have hdisj2 : Disjoint P12 P21 := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [P12, P21, mem_filter, mem_product] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.1.1 h2.1.1
  have hdisj3 : Disjoint (P11 ∪ P22) (P12 ∪ P21) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [P11, P22, P12, P21, mem_union, mem_filter, mem_product] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Finset.disjoint_left.mp hdisj h1.1.2 h2.1.2
    · exact Finset.disjoint_left.mp hdisj h1.1.1 h2.1.1
    · exact Finset.disjoint_left.mp hdisj h2.1.1 h1.1.1
    · exact Finset.disjoint_left.mp hdisj h2.1.2 h1.1.2
  have hsymm : P21.card = P12.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; simp only [P21, P12, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, by omega⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      have hp := Prod.mk.inj h; exact Prod.ext hp.2 hp.1
    · rintro ⟨a, b⟩ h; refine ⟨(b, a), ?_, rfl⟩
      simp only [P21, P12, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, by omega⟩
  unfold sumCount crossSumCount
  rw [hpart, Finset.card_union_of_disjoint hdisj3,
    Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, hsymm]
  ring

/-- **Theorem 12(a) (Horn A) — Zero-Deletion `B₂[2]` Composition:**
two separated Sidon sets with disjoint positive difference spectra always have a strictly
`B₂[2]` union with zero deletions. -/
theorem theorem12a_complementary_sidon_isB22 (A₁ A₂ : Finset ℕ)
    (hS1 : IsSidon A₁) (hS2 : IsSidon A₂)
    (hsep : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, a₁ < a₂)
    (hdisj_diff : ∀ d > 0, diffCount A₁ d = 0 ∨ diffCount A₂ d = 0) :
    IsB22 (A₁ ∪ A₂) := by
  have hcs : ∀ n, crossSumCount A₁ A₂ n ≤ 1 :=
    crossSumCount_le_one_of_disjoint_diffs A₁ A₂ hdisj_diff
  have hno_both : ∀ n, sumCount A₁ n = 0 ∨ sumCount A₂ n = 0 := by
    intro n
    by_contra h
    push Not at h
    obtain ⟨⟨a₁, b₁⟩, h1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
    obtain ⟨⟨a₂, b₂⟩, h2⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)
    simp only [mem_filter, mem_product] at h1 h2
    have ha := hsep a₁ h1.1.1 a₂ h2.1.1
    have hb := hsep b₁ h1.1.2 b₂ h2.1.2
    omega
  constructor
  · intro n hn
    rw [sumCount_union_eq A₁ A₂ hsep n]
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    have hcsn := hcs (2 * a)
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · have h1 := sidon_diag_sumCount_eq_one A₁ hS1 ha1
      have h2 : sumCount A₂ (2 * a) = 0 := by
        rcases hno_both (2 * a) with hz | hz <;> omega
      omega
    · have h2 := sidon_diag_sumCount_eq_one A₂ hS2 ha2
      have h1 : sumCount A₁ (2 * a) = 0 := by
        rcases hno_both (2 * a) with hz | hz <;> omega
      omega
  · intro n _
    rw [sumCount_union_eq A₁ A₂ hsep n]
    have h1 := sidon_sumCount_le_two A₁ hS1 n
    have h2 := sidon_sumCount_le_two A₂ hS2 n
    have hcsn := hcs n
    rcases hno_both n with hz | hz <;> omega

/-! ### 4. Theorem 12(b) (Horn B) — Universal Shared-Difference Cap -/

/-- **Theorem 12(b) (Horn B) — Universal Shared-Difference Cap:**
if `A₁ ∪ A₂` is `B₂[2]` and `∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, a₁ < a₂`, then
`2 * ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d' ≤ A₁.card * A₂.card`. -/
theorem theorem12b_shared_diff_cap (A₁ A₂ D : Finset ℕ)
    (hB : IsB22 (A₁ ∪ A₂))
    (hsep : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, a₁ < a₂)
    (hD : ∀ a₁ ∈ A₁, ∀ a₁' ∈ A₁, a₁ < a₁' → a₁' - a₁ ∈ D)
    (h0 : 0 ∉ D) :
    2 * ∑ d' ∈ D, diffCount A₁ d' * diffCount A₂ d' ≤ A₁.card * A₂.card := by
  rw [← theorem12_crossSum_eq_shared A₁ A₂ D hD h0]
  rw [← sum_crossSumCount_eq_card_mul A₁ A₂, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hle4 : sumCount (A₁ ∪ A₂) n ≤ 4 := by
    by_cases hn : n ∈ diagSums (A₁ ∪ A₂)
    · exact le_trans (hB.1 n hn) (by norm_num)
    · exact hB.2 n hn
  have hEq := sumCount_union_eq A₁ A₂ hsep n
  have hcs2 : crossSumCount A₁ A₂ n ≤ 2 := by omega
  have h2c := two_mul_choose_two (crossSumCount A₁ A₂ n)
  rcases h : crossSumCount A₁ A₂ n with _ | _ | _ | k
  · simp
  · simp
  · simp
  · omega

/-! ### 5. Exact 3-Fiber Overlap Identity -/

/-- **3-Fiber Overlap Identity:**
for any finite set `A : Finset ℕ` and any finite difference set `D : Finset ℕ` containing
all positive differences of `A` (with `0 ∉ D`),
`∑ p ∈ D.powersetCard 2, (p.inf id |> fun d₁ => (fiber A d₁ ∩ fiber A (p.sup id)).card.choose 2)
  = ∑ Δ ∈ D, (fiber A Δ).card.choose 3`.
Equivalently, indexing `p` by ordered pairs `(d₁, d₂)` with `d₁ < d₂`. -/
theorem three_fiber_overlap_identity (A D : Finset ℕ)
    (hD : ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∈ D) (h0 : 0 ∉ D) :
    ∑ p ∈ (D ×ˢ D).filter (fun p => p.1 < p.2),
        (fiber A p.1 ∩ fiber A p.2).card.choose 2 =
      ∑ Δ ∈ D, (fiber A Δ).card.choose 3 := by
  classical
  have hlhs :
      ∑ p ∈ (D ×ˢ D).filter (fun p => p.1 < p.2),
          (fiber A p.1 ∩ fiber A p.2).card.choose 2 =
        (((D ×ˢ D).filter (fun p => p.1 < p.2)).sigma
          (fun p => (fiber A p.1 ∩ fiber A p.2).powersetCard 2)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_powersetCard]
  have hrhs :
      ∑ Δ ∈ D, (fiber A Δ).card.choose 3 =
        (D.sigma (fun Δ => (fiber A Δ).powersetCard 3)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun Δ _ => ?_
    rw [Finset.card_powersetCard]
  rw [hlhs, hrhs]
  -- Parameterize LHS by 4-tuples `(d₁, d₂, a, a')` with `d₁ < d₂`, `a < a'`,
  -- and RHS by 4-tuples `(Δ, x, y, z)` with `x < y < z`.
  set L := ((D ×ˢ D).filter (fun p => p.1 < p.2)).biUnion (fun p =>
    ((fiber A p.1 ∩ fiber A p.2) ×ˢ (fiber A p.1 ∩ fiber A p.2)).filter
      (fun q => q.1 < q.2) |>.image (fun q => (p, q)))
  set R := D.biUnion (fun Δ =>
    ((fiber A Δ ×ˢ fiber A Δ) ×ˢ fiber A Δ).filter
      (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2) |>.image (fun t => (Δ, t)))
  have hL_card :
      (((D ×ˢ D).filter (fun p => p.1 < p.2)).sigma
        (fun p => (fiber A p.1 ∩ fiber A p.2).powersetCard 2)).card = L.card := by
    rw [Finset.card_sigma, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => (Prod.mk.inj h).2)]
      rw [Finset.card_powersetCard]
      set S := fiber A p.1 ∩ fiber A p.2
      symm
      rw [← Finset.card_powersetCard 2 S]
      refine Finset.card_bij (fun q _ => {q.1, q.2}) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hq
        simp only [mem_filter, mem_product] at hq
        exact Finset.mem_powersetCard.mpr ⟨by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hq.1.1
          · exact hq.1.2,
          Finset.card_pair (ne_of_lt hq.2)⟩
      · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        simp only [mem_filter, mem_product] at h1 h2
        have ha : a₁ ∈ ({a₂, b₂} : Finset ℕ) := heq ▸ by simp
        have hb : b₁ ∈ ({a₂, b₂} : Finset ℕ) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
      · intro s hs
        obtain ⟨hsS, hsc⟩ := Finset.mem_powersetCard.mp hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsc
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsS (by simp), hsS (by simp)⟩, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsS (by simp), hsS (by simp)⟩, hgt⟩,
            Finset.pair_comm b a⟩
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨p, q⟩ h1 h2
      simp only [mem_image] at h1 h2
      obtain ⟨_, _, hm1⟩ := h1
      obtain ⟨_, _, hm2⟩ := h2
      exact hne ((Prod.mk.inj hm1).1.trans (Prod.mk.inj hm2).1.symm)
  have hR_card :
      (D.sigma (fun Δ => (fiber A Δ).powersetCard 3)).card = R.card := by
    rw [Finset.card_sigma, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun Δ _ => ?_
      rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => (Prod.mk.inj h).2)]
      set S := fiber A Δ
      symm
      refine Finset.card_bij (fun t _ => {t.1.1, t.1.2, t.2}) ?_ ?_ ?_
      · rintro ⟨⟨x, y⟩, z⟩ ht
        simp only [mem_filter, mem_product] at ht
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> tauto
        · dsimp only at ht ⊢
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · omega
          · simp only [mem_insert, mem_singleton, not_or]; omega
      · rintro ⟨⟨x₁, y₁⟩, z₁⟩ h1 ⟨⟨x₂, y₂⟩, z₂⟩ h2 heq
        simp only [mem_filter, mem_product] at h1 h2
        have hx1 : x₁ ∈ ({x₂, y₂, z₂} : Finset ℕ) := heq ▸ by simp
        have hy1 : y₁ ∈ ({x₂, y₂, z₂} : Finset ℕ) := heq ▸ by simp
        have hz1 : z₁ ∈ ({x₂, y₂, z₂} : Finset ℕ) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hx1 hy1 hz1
        rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl <;>
          rcases hz1 with rfl | rfl | rfl <;> first | rfl | omega
      · intro s hs
        obtain ⟨hsS, hsc⟩ := Finset.mem_powersetCard.mp hs
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hsc
        have ha : a ∈ S := hsS (by simp)
        have hb : b ∈ S := hsS (by simp)
        have hc : c ∈ S := hsS (by simp)
        -- Sort the three distinct elements `(a, b, c)` into `x < y < z`
        rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3
        · exact ⟨((a, b), c), by simp [ha, hb, hc, h1, h3], by ext; simp⟩
        · exact ⟨((a, c), b), by simp [ha, hb, hc, h2, h3], by ext; simp; tauto⟩
        · omega
        · exact ⟨((c, a), b), by simp [ha, hb, hc, h1, h2], by ext; simp; tauto⟩
        · exact ⟨((b, a), c), by simp [ha, hb, hc, h1, h2], by ext; simp; tauto⟩
        · omega
        · exact ⟨((b, c), a), by simp [ha, hb, hc, h2, h3], by ext; simp; tauto⟩
        · exact ⟨((c, b), a), by simp [ha, hb, hc, h1, h3], by ext; simp; tauto⟩
    · intro Δ₁ _ Δ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨Δ, t⟩ h1 h2
      simp only [mem_image] at h1 h2
      obtain ⟨_, _, hm1⟩ := h1
      obtain ⟨_, _, hm2⟩ := h2
      exact hne ((Prod.mk.inj hm1).1.trans (Prod.mk.inj hm2).1.symm)
  rw [hL_card, hR_card]
  refine Finset.card_bij
    (fun r _ => (r.2.2 - r.2.1, ((r.2.1, r.2.1 + r.1.1), r.2.1 + r.1.2))) ?_ ?_ ?_
  · rintro ⟨⟨d₁, d₂⟩, ⟨a, a'⟩⟩ hr
    simp only [L, R, mem_biUnion, mem_image, mem_filter, mem_product, mem_inter, fiber] at hr ⊢
    obtain ⟨⟨d₁', d₂'⟩, ⟨⟨hd1, _⟩, hdlt⟩, ⟨x, x'⟩,
      ⟨⟨⟨⟨hxA, hxd1⟩, ⟨_, hxd2⟩⟩, ⟨⟨hx'A, hx'd1⟩, ⟨_, hx'd2⟩⟩⟩, hxlt⟩, hm⟩ := hr
    have hp := Prod.mk.inj hm
    have ep := Prod.mk.inj hp.1
    have eq' := Prod.mk.inj hp.2
    rcases ep with ⟨rfl, rfl⟩; rcases eq' with ⟨rfl, rfl⟩
    have hd1pos : 0 < d₁' := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ hd1))
    refine ⟨x' - x, hD x hxA x' hx'A hxlt, ((x, x + d₁'), x + d₂'), ?_, rfl⟩
    dsimp only
    refine ⟨⟨⟨⟨⟨hxA, by convert hx'A using 2; omega⟩,
               ⟨hxd1, by convert hx'd1 using 2; omega⟩⟩,
              ⟨hxd2, by convert hx'd2 using 2; omega⟩⟩,
             by omega, by omega⟩, rfl⟩
  · rintro ⟨⟨d₁, d₂⟩, ⟨a, a'⟩⟩ hr₁ ⟨⟨d₁', d₂'⟩, ⟨b, b'⟩⟩ hr₂ heq
    simp only [L, mem_biUnion, mem_image, mem_filter, mem_product, mem_inter, fiber] at hr₁ hr₂
    obtain ⟨⟨_, _⟩, _, ⟨x, x'⟩, ⟨_, hxlt⟩, hm1⟩ := hr₁
    obtain ⟨⟨_, _⟩, _, ⟨y, y'⟩, ⟨_, hylt⟩, hm2⟩ := hr₂
    have p1 := Prod.mk.inj hm1
    have p2 := Prod.mk.inj hm2
    have ha : a = x := (Prod.mk.inj p1.2).1.symm
    have ha' : a' = x' := (Prod.mk.inj p1.2).2.symm
    have hb : b = y := (Prod.mk.inj p2.2).1.symm
    have hb' : b' = y' := (Prod.mk.inj p2.2).2.symm
    have hp := Prod.mk.inj heq
    have ht := Prod.mk.inj hp.2
    have hxy := Prod.mk.inj ht.1
    have hab : a = b := hxy.1
    have h1 : a + d₁ = b + d₁' := hxy.2
    have h2 : a + d₂ = b + d₂' := ht.2
    have hΔ : a' - a = b' - b := hp.1
    have hd1eq : d₁ = d₁' := by omega
    have hd2eq : d₂ = d₂' := by omega
    have ha'b' : a' = b' := by omega
    exact Prod.ext (Prod.ext hd1eq hd2eq) (Prod.ext hab ha'b')
  · rintro ⟨Δ, ⟨⟨x, y⟩, z⟩⟩ hr
    simp only [R, L, mem_biUnion, mem_image, mem_filter, mem_product, mem_inter, fiber] at hr ⊢
    obtain ⟨Δ', hΔ', ⟨⟨x', y'⟩, z'⟩,
      ⟨⟨⟨⟨hxA, hxΔ⟩, ⟨hyA, hyΔ⟩⟩, ⟨hzA, hzΔ⟩⟩, hxy, hyz⟩, hm⟩ := hr
    have hp := Prod.mk.inj hm
    have ht := Prod.mk.inj hp.2
    have hxy' := Prod.mk.inj ht.1
    cases hp.1; rcases hxy' with ⟨rfl, rfl⟩; cases ht.2
    have hΔpos : 0 < Δ := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ hΔ'))
    refine ⟨((y - x, z - x), (x, x + Δ)), ?_, ?_⟩
    · refine ⟨(y - x, z - x), ⟨⟨hD x hxA y hyA hxy, hD x hxA z hzA (by omega)⟩, by omega⟩,
        (x, x + Δ), ?_, rfl⟩
      dsimp only
      refine ⟨⟨⟨⟨hxA, by convert hyA using 2; omega⟩, ⟨hxA, by convert hzA using 2; omega⟩⟩,
               ⟨⟨hxΔ, by convert hyΔ using 2; omega⟩, ⟨hxΔ, by convert hzΔ using 2; omega⟩⟩⟩,
              by omega⟩
    · dsimp only
      exact Prod.ext (by omega) (Prod.ext (Prod.ext rfl (by omega)) (by omega))

end Erdos158Duality
