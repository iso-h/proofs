import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-!
# Erdős Problem #158 — Deterministic Structural Locks

Standalone Lean 4 formalization of:
1. Exact Cherry-Reflection Lemma (`|X(p)| + |Y(p)| ≤ 4` and non-symmetric `min ≤ 1`)
2. Cross-Band Zero-Tolerance Lock (`Y(p) ∩ [N, ∞) = ∅` for prefix cherries in `[0, N)`)
3. 2-Fiber Box Uniqueness (`|S_k(S_d(A))| ≤ 1` for `0 < d < k`)
4. Theorem 15 — Exact Rectangle-Subset Lock (`max_s r_{A+H}(s) ≤ 2 ↔ ∀ s ∈ S_2(A), |H ∩ R_s| ≤ 2`)
5. No-`P_4` Bipartite Star Collapse (`|E| ≤ |B| + |H|`)
-/

namespace Erdos158Locks

/-- Sum of an unordered pair in `Sym2 ℕ`. -/
def pairSum (p : Sym2 ℕ) : ℕ :=
  p.lift ⟨(· + ·), fun _ _ => add_comm _ _⟩

@[simp]
lemma pairSum_mk (a b : ℕ) : pairSum s(a, b) = a + b := rfl

/-- Unordered-pair `B_2[2]` predicate on a finite set `A ⊂ ℕ`. -/
def IsB22 (A : Finset ℕ) : Prop :=
  ∀ s : ℕ, (A.sym2.filter fun p => pairSum p = s).card ≤ 2

lemma mk_mem_sym2 {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    s(a, b) ∈ A.sym2 := by
  rw [Finset.mem_sym2_iff]
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

/-- Any three unordered pairs in a `B_2[2]` set with equal sum must have a duplicate. -/
lemma not_three_pairs_of_isB22 {A : Finset ℕ} (hA : IsB22 A)
    {a₁ b₁ a₂ b₂ a₃ b₃ s : ℕ}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (ha₃ : a₃ ∈ A) (hb₃ : b₃ ∈ A)
    (hs₁ : a₁ + b₁ = s) (hs₂ : a₂ + b₂ = s) (hs₃ : a₃ + b₃ = s) :
    s(a₁, b₁) = s(a₂, b₂) ∨ s(a₁, b₁) = s(a₃, b₃) ∨ s(a₂, b₂) = s(a₃, b₃) := by
  by_contra h
  have h12 : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq => h (Or.inl heq)
  have h13 : s(a₁, b₁) ≠ s(a₃, b₃) := fun heq => h (Or.inr (Or.inl heq))
  have h23 : s(a₂, b₂) ≠ s(a₃, b₃) := fun heq => h (Or.inr (Or.inr heq))
  let S : Finset (Sym2 ℕ) := {s(a₁, b₁), s(a₂, b₂), s(a₃, b₃)}
  have hsub : S ⊆ A.sym2.filter (fun p => pairSum p = s) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter]
    rcases hp with rfl | rfl | rfl
    · exact ⟨mk_mem_sym2 ha₁ hb₁, hs₁⟩
    · exact ⟨mk_mem_sym2 ha₂ hb₂, hs₂⟩
    · exact ⟨mk_mem_sym2 ha₃ hb₃, hs₃⟩
  have hcard : S.card = 3 := by
    simp [S, h12, h13, h23]
  have hle : S.card ≤ 2 := (Finset.card_le_card hsub).trans (hA s)
  omega

private lemma card_pair_le_two {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 := by
  calc
    ({a, b} : Finset α).card ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private lemma card_triple_le_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 := by
  calc
    ({a, b, c} : Finset α).card ≤ ({b, c} : Finset α).card + 1 := Finset.card_insert_le a {b, c}
    _ ≤ 2 + 1 := Nat.add_le_add_right (card_pair_le_two b c) 1
    _ = 3 := rfl

private lemma exists_lt_of_two_le_card {S : Finset ℕ} (hS : 2 ≤ S.card) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ < x₂ := by
  rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨a, ha, b, hb, hab⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, ha, b, hb, h⟩
  · exact ⟨b, hb, a, ha, h⟩

private lemma exists_lt_lt_of_three_le_card {S : Finset ℕ} (hS : 3 ≤ S.card) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ x₃ ∈ S, x₁ < x₂ ∧ x₂ < x₃ := by
  rcases exists_lt_of_two_le_card (by omega : 2 ≤ S.card) with ⟨a, ha, b, hb, hab⟩
  have hne : (S \ {a, b}).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : S ⊆ {a, b} := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : S.card ≤ ({a, b} : Finset ℕ).card := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset ℕ).card ≤ 2 := card_pair_le_two a b
    omega
  rcases hne with ⟨c, hc⟩
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with ⟨hcS, hcne⟩
  have hca : c ≠ a := fun h => hcne (Or.inl h)
  have hcb : c ≠ b := fun h => hcne (Or.inr h)
  rcases lt_or_gt_of_ne hca with h1 | h1
  · exact ⟨c, hcS, a, ha, b, hb, h1, hab⟩
  · rcases lt_or_gt_of_ne hcb with h2 | h2
    · exact ⟨a, ha, c, hcS, b, hb, h1, h2⟩
    · exact ⟨a, ha, b, hb, c, hcS, hab, h2⟩

/-! ### 1. Exact Cherry-Reflection Lemma & Cross-Band Lock -/

/-- Out-cherry base set `X(d₁, d₂) = {a ∈ A : a + d₁ ∈ A ∧ a + d₂ ∈ A}`. -/
def outCherry (A : Finset ℕ) (d₁ d₂ : ℕ) : Finset ℕ :=
  A.filter fun a => a + d₁ ∈ A ∧ a + d₂ ∈ A

/-- In-cherry base set `Y(d₁, d₂) = {b ∈ A : b + (d₂ - d₁) ∈ A ∧ b + d₂ ∈ A}`. -/
def inCherry (A : Finset ℕ) (d₁ d₂ : ℕ) : Finset ℕ :=
  A.filter fun b => b + (d₂ - d₁) ∈ A ∧ b + d₂ ∈ A

/-- Pointwise Cherry-Reflection Lock in `ℕ`. -/
lemma cherry_reflection_diff_subset {A : Finset ℕ} (hA : IsB22 A)
    {d₁ d₂ a b : ℕ} (hd₁ : 0 < d₁) (hd₂ : d₁ < d₂)
    (ha : a ∈ outCherry A d₁ d₂) (hb : b ∈ inCherry A d₁ d₂) :
    b = a ∨ b = a + d₁ ∨ a = b + (d₂ - d₁) := by
  simp only [outCherry, inCherry, Finset.mem_filter] at ha hb
  rcases ha with ⟨haA, ha1, ha2⟩
  rcases hb with ⟨hbA, hb1, hb2⟩
  have h := not_three_pairs_of_isB22 hA
    haA hb2 ha1 hb1 ha2 hbA
    (s := a + b + d₂) (by omega) (by omega) (by omega)
  simp only [Sym2.eq_iff] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · omega
  · exact Or.inr (Or.inr (by omega))
  · omega
  · exact Or.inl (by omega)
  · omega
  · exact Or.inr (Or.inl (by omega))

/-- Exact Cherry-Reflection cardinality bound: if both `X(p)` and `Y(p)` are nonempty,
then `|X(p)| + |Y(p)| ≤ 4`. -/
theorem cherry_reflection_card_sum_le_four {A : Finset ℕ} (hA : IsB22 A)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : d₁ < d₂)
    (hX : (outCherry A d₁ d₂).Nonempty) (hY : (inCherry A d₁ d₂).Nonempty) :
    (outCherry A d₁ d₂).card + (inCherry A d₁ d₂).card ≤ 4 := by
  by_cases hX1 : (outCherry A d₁ d₂).card = 1
  · rcases hX with ⟨a, ha⟩
    have hsub : inCherry A d₁ d₂ ⊆ {a, a + d₁, a - (d₂ - d₁)} := by
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases cherry_reflection_diff_subset hA hd₁ hd₂ ha hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by omega))
    have hY3 : (inCherry A d₁ d₂).card ≤ 3 :=
      (Finset.card_le_card hsub).trans (card_triple_le_three _ _ _)
    omega
  · by_cases hY1 : (inCherry A d₁ d₂).card = 1
    · rcases hY with ⟨b, hb⟩
      have hsub : outCherry A d₁ d₂ ⊆ {b, b - d₁, b + (d₂ - d₁)} := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases cherry_reflection_diff_subset hA hd₁ hd₂ ha hb with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr h)
      have hX3 : (outCherry A d₁ d₂).card ≤ 3 :=
        (Finset.card_le_card hsub).trans (card_triple_le_three _ _ _)
      omega
    · have hXpos : 1 ≤ (outCherry A d₁ d₂).card := Finset.Nonempty.card_pos hX
      have hYpos : 1 ≤ (inCherry A d₁ d₂).card := Finset.Nonempty.card_pos hY
      by_contra hbig
      by_cases hX3 : 3 ≤ (outCherry A d₁ d₂).card
      · rcases exists_lt_lt_of_three_le_card hX3 with ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h23⟩
        rcases exists_lt_of_two_le_card (by omega : 2 ≤ (inCherry A d₁ d₂).card) with
          ⟨y₁, hy₁, y₂, hy₂, hy12⟩
        have h1 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₁ hy₁
        have h2 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₂ hy₁
        have h3 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₃ hy₁
        have h4 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₁ hy₂
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> omega
      · have hY3 : 3 ≤ (inCherry A d₁ d₂).card := by omega
        rcases exists_lt_of_two_le_card (by omega : 2 ≤ (outCherry A d₁ d₂).card) with
          ⟨x₁, hx₁, x₂, hx₂, hx12⟩
        rcases exists_lt_lt_of_three_le_card hY3 with ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h23⟩
        have h1 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₁ hy₁
        have h2 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₁ hy₂
        have h3 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₁ hy₃
        have h4 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₂ hy₁
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> omega

/-- Non-symmetric Cherry-Reflection sharpening: if `d₂ ≠ 2 * d₁`, then
`min(|X(p)|, |Y(p)|) ≤ 1`. -/
theorem cherry_reflection_min_le_one {A : Finset ℕ} (hA : IsB22 A)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : d₁ < d₂) (hns : d₂ ≠ 2 * d₁) :
    min (outCherry A d₁ d₂).card (inCherry A d₁ d₂).card ≤ 1 := by
  by_contra h
  have hX2 : 2 ≤ (outCherry A d₁ d₂).card := by omega
  have hY2 : 2 ≤ (inCherry A d₁ d₂).card := by omega
  rcases exists_lt_of_two_le_card hX2 with ⟨x₁, hx₁, x₂, hx₂, hx12⟩
  rcases exists_lt_of_two_le_card hY2 with ⟨y₁, hy₁, y₂, hy₂, hy12⟩
  have h11 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₁ hy₁
  have h12 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₁ hy₂
  have h21 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₂ hy₁
  have h22 := cherry_reflection_diff_subset hA hd₁ hd₂ hx₂ hy₂
  rcases h11 with h11 | h11 | h11 <;> rcases h12 with h12 | h12 | h12 <;>
    rcases h21 with h21 | h21 | h21 <;> rcases h22 with h22 | h22 | h22 <;> omega

/-- Cross-Band Zero-Tolerance Lock: any out-cherry inside `[0, N)` forbids all
in-cherries of the same shape in `[N, ∞)`. -/
theorem cross_band_cherry_reflection_empty {A : Finset ℕ} (hA : IsB22 A)
    {d₁ d₂ N a b : ℕ} (hd₁ : 0 < d₁) (hd₂ : d₁ < d₂)
    (ha : a ∈ outCherry A d₁ d₂) (haN : a + d₂ < N)
    (hb : b ∈ inCherry A d₁ d₂) :
    b < N := by
  rcases cherry_reflection_diff_subset hA hd₁ hd₂ ha hb with h | h | h <;> omega

/-! ### 2. 2-Fiber Box Uniqueness -/

/-- Iterated fiber `S_k(S_d(A)) = {a ∈ A : a + d, a + k, a + d + k ∈ A}`. -/
def boxFiber (A : Finset ℕ) (d k : ℕ) : Finset ℕ :=
  A.filter fun a => a + d ∈ A ∧ a + k ∈ A ∧ a + d + k ∈ A

private lemma box_fiber_not_lt {A : Finset ℕ} (hA : IsB22 A)
    {d k a₁ a₂ : ℕ} (hd : 0 < d) (hdk : d < k)
    (ha₁ : a₁ ∈ boxFiber A d k) (ha₂ : a₂ ∈ boxFiber A d k) (hlt : a₁ < a₂) :
    False := by
  simp only [boxFiber, Finset.mem_filter] at ha₁ ha₂
  rcases ha₁ with ⟨ha₁A, ha₁d, ha₁k, _⟩
  rcases ha₂ with ⟨_, ha₂d, ha₂k, ha₂dk⟩
  have h := not_three_pairs_of_isB22 hA
    ha₁A ha₂dk ha₁d ha₂k ha₁k ha₂d
    (s := a₁ + a₂ + d + k) (by omega) (by omega) (by omega)
  simp only [Sym2.eq_iff] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    omega

/-- 2-Fiber Box Uniqueness: `|S_k(S_d(A))| ≤ 1` for all `0 < d < k`. -/
theorem box_fiber_card_le_one {A : Finset ℕ} (hA : IsB22 A)
    {d k : ℕ} (hd : 0 < d) (hdk : d < k) :
    (boxFiber A d k).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a₁ ha₁ a₂ ha₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact box_fiber_not_lt hA hd hdk ha₁ ha₂ hlt
  · exact box_fiber_not_lt hA hd hdk ha₂ ha₁ hlt

/-! ### 3. Theorem 15 (Exact Rectangle-Subset Lock) & No-`P_4` Star Collapse -/

/-- Ordered cross-sum representation count `r_{A + H}(s)`. -/
def crossRep (A H : Finset ℕ) (s : ℕ) : ℕ :=
  ((A ×ˢ H).filter fun p => p.1 + p.2 = s).card

/-- All vertices of `A` participating in a representation of `s`. -/
def rectVerts (A : Finset ℕ) (s : ℕ) : Finset ℕ :=
  A.filter fun x => ∃ y ∈ A, x + y = s

/-- Saturated sums of `A` (sums with at least 2 unordered representations). -/
def satSums (A : Finset ℕ) : Finset ℕ :=
  (A.sym2.image pairSum).filter fun s =>
    2 ≤ (A.sym2.filter fun p => pairSum p = s).card

/-- Exact bijection: for `H ⊆ A`, `r_{A + H}(s) = |H ∩ rectVerts A s|`. -/
lemma crossRep_eq_card_inter_rectVerts {A H : Finset ℕ} (hHA : H ⊆ A) (s : ℕ) :
    crossRep A H s = (H ∩ rectVerts A s).card := by
  unfold crossRep
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hsum⟩
    rw [Finset.mem_inter, rectVerts, Finset.mem_filter]
    exact ⟨hp2, hHA hp2, p.1, hp1, by omega⟩
  · intro p hp q hq heq
    simp only [Finset.mem_filter, Finset.mem_product] at hp hq
    exact Prod.ext (by omega) heq
  · intro h hh
    rw [Finset.mem_inter, rectVerts, Finset.mem_filter] at hh
    rcases hh with ⟨hhH, _, a, haA, hsum⟩
    refine ⟨(a, h), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨haA, hhH⟩, by omega⟩

/-- Theorem 15 (Exact Rectangle-Subset Lock): for any `H ⊆ A`,
`∀ s, r_{A + H}(s) ≤ 2` iff `|H ∩ rectVerts A s| ≤ 2` for every saturated sum `s ∈ S_2(A)`. -/
theorem theorem15_rect_subset_lock {A H : Finset ℕ} (hHA : H ⊆ A) :
    (∀ s : ℕ, crossRep A H s ≤ 2) ↔
    (∀ s ∈ satSums A, (H ∩ rectVerts A s).card ≤ 2) := by
  constructor
  · intro h s _
    rw [← crossRep_eq_card_inter_rectVerts hHA s]
    exact h s
  · intro h s
    rw [crossRep_eq_card_inter_rectVerts hHA s]
    by_cases hs : s ∈ satSums A
    · exact h s hs
    · let R := A.sym2.filter (fun p => pairSum p = s)
      by_cases hR : R.Nonempty
      · have hs_img : s ∈ A.sym2.image pairSum := by
          rcases hR with ⟨p, hp⟩
          rw [Finset.mem_image]
          exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
        have hR1 : R.card ≤ 1 := by
          have : ¬ (2 ≤ R.card) := fun h2 => hs (Finset.mem_filter.mpr ⟨hs_img, h2⟩)
          omega
        rcases hR with ⟨p₀, hp₀⟩
        induction p₀ using Sym2.ind with
        | _ u v =>
          have hsub : rectVerts A s ⊆ {u, v} := by
            intro x hx
            rw [rectVerts, Finset.mem_filter] at hx
            rcases hx with ⟨hxA, y, hyA, hsum⟩
            have hxyR : s(x, y) ∈ R := Finset.mem_filter.mpr ⟨mk_mem_sym2 hxA hyA, hsum⟩
            have heq : s(x, y) = s(u, v) := Finset.card_le_one.mp hR1 s(x, y) hxyR s(u, v) hp₀
            rw [Sym2.eq_iff] at heq
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases heq with ⟨hxu, _⟩ | ⟨hxv, _⟩
            · exact Or.inl hxu
            · exact Or.inr hxv
          calc
            (H ∩ rectVerts A s).card ≤ (rectVerts A s).card :=
              Finset.card_le_card Finset.inter_subset_right
            _ ≤ ({u, v} : Finset ℕ).card := Finset.card_le_card hsub
            _ ≤ 2 := card_pair_le_two u v
      · have hzero : H ∩ rectVerts A s = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Finset.mem_inter, rectVerts, Finset.mem_filter] at hx
          rcases hx with ⟨_, hxA, y, hyA, hsum⟩
          exact hR ⟨s(x, y), Finset.mem_filter.mpr ⟨mk_mem_sym2 hxA hyA, hsum⟩⟩
        simp [hzero]

/-- Corollary (No-`P_4` Star Collapse): any `P_4`-free bipartite edge set `E ⊆ B × H`
satisfies `|E| ≤ |B| + |H|`. -/
theorem p4_free_bipartite_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (H : Finset β) (E : Finset (α × β))
    (hE : E ⊆ B ×ˢ H)
    (hP4 : ∀ b₁ b₂ h₁ h₂, b₁ ≠ b₂ → h₁ ≠ h₂ →
      (b₁, h₁) ∈ E → (b₁, h₂) ∈ E → (b₂, h₁) ∈ E → False) :
    E.card ≤ B.card + H.card := by
  let E₁ := E.filter fun p => (E.filter fun q => q.1 = p.1).card ≤ 1
  let E₂ := E.filter fun p => 1 < (E.filter fun q => q.1 = p.1).card
  have hsub : E ⊆ E₁ ∪ E₂ := by
    intro p hp
    rw [Finset.mem_union]
    by_cases h : (E.filter fun q => q.1 = p.1).card ≤ 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp, by omega⟩)
  have h1 : E₁.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [E₁, Finset.mem_coe, Finset.mem_filter] at hp
      simp only [Finset.mem_coe]
      exact (Finset.mem_product.mp (hE hp.1)).1
    · intro p hp q hq heq
      simp only [E₁, Finset.mem_coe, Finset.mem_filter] at hp hq
      have hp' : p ∈ E.filter (fun r => r.1 = p.1) := Finset.mem_filter.mpr ⟨hp.1, rfl⟩
      have hq' : q ∈ E.filter (fun r => r.1 = p.1) := Finset.mem_filter.mpr ⟨hq.1, heq.symm⟩
      exact Finset.card_le_one.mp hp.2 p hp' q hq'
  have h2 : E₂.card ≤ H.card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      simp only [E₂, Finset.mem_coe, Finset.mem_filter] at hp
      simp only [Finset.mem_coe]
      exact (Finset.mem_product.mp (hE hp.1)).2
    · intro p hp q hq heq
      simp only [E₂, Finset.mem_coe, Finset.mem_filter] at hp hq
      by_contra hne
      have hp1_ne : p.1 ≠ q.1 := fun h1eq => hne (Prod.ext h1eq heq)
      rcases Finset.one_lt_card.mp hp.2 with ⟨r₁, hr₁, r₂, hr₂, hrne⟩
      rw [Finset.mem_filter] at hr₁ hr₂
      have hqp : (q.1, p.2) ∈ E := by
        have hqeq : (q.1, p.2) = q := Prod.ext rfl heq.symm
        rw [hqeq]; exact hq.1
      by_cases h1p : r₁ = p
      · have hr2_snd : r₂.2 ≠ p.2 := fun hsnd =>
          hrne (h1p.trans (Prod.ext hr₂.2.symm hsnd.symm))
        have hpr2 : (p.1, r₂.2) ∈ E := by
          have hr2eq : (p.1, r₂.2) = r₂ := Prod.ext hr₂.2.symm rfl
          rw [hr2eq]; exact hr₂.1
        exact hP4 p.1 q.1 p.2 r₂.2 hp1_ne (Ne.symm hr2_snd) hp.1 hpr2 hqp
      · have hr1_snd : r₁.2 ≠ p.2 := fun hsnd =>
          h1p (Prod.ext hr₁.2 hsnd)
        have hpr1 : (p.1, r₁.2) ∈ E := by
          have hr1eq : (p.1, r₁.2) = r₁ := Prod.ext hr₁.2.symm rfl
          rw [hr1eq]; exact hr₁.1
        exact hP4 p.1 q.1 p.2 r₁.2 hp1_ne (Ne.symm hr1_snd) hp.1 hpr1 hqp
  calc
    E.card ≤ (E₁ ∪ E₂).card := Finset.card_le_card hsub
    _ ≤ E₁.card + E₂.card := Finset.card_union_le E₁ E₂
    _ ≤ B.card + H.card := Nat.add_le_add h1 h2

end Erdos158Locks
