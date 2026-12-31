import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 13: Exact Finite $S_2$-Energy Bridge for $B_2[2]$ Sets (Erdős Problem #158)

For any finite $B_2[2]$ set $A \subset \mathbb{N}$ and any window scale $N \in \mathbb{N}$, let
* $S_2(A) := \{s \in A + A : r_A(s) = 2\}$ be the set of multiplicity-2 sums, and
* $E_{\mathrm{num}}(A, N) := 2 \sum_{d=1}^{N-1} (N - d)\,r_{A-A}(d)$ be the cleared-denominator
  O'Bryant pair energy numerator ($E_{\mathrm{pair}}(N)/N = E_{\mathrm{num}}(A, N) / N^2$).

Main results (0 `sorry`s):
1. `rect_pairs_le_four_mul_satSums`:
   $\sum_{d \in D} r_{A-A}(d)(r_{A-A}(d) - 1) \le 4\,|S_2(A)|$ for any finite $D \not\ni 0$.
2. `theorem13_s2_energy_bridge`:
   $3 \cdot \max(0,\, E_{\mathrm{num}}(A, N) - N(N - 1))^2 \le 8 N (N - 1) (2 N - 1)\,|S_2(A)|$.
3. `theorem13_s2_energy_bridge_crude`:
   $\max(0,\, E_{\mathrm{num}}(A, N) - N(N - 1))^2 \le 16 N^3\,|S_2(A)|$,
   i.e. $E_{\mathrm{pair}}(N)/N \le 1 + 4\sqrt{|S_2(A)|/N}$.
-/

namespace Erdos158Thm13

/-- Unordered pair representations `a + b = s` with `a ≤ b` in `A`. -/
def unorderedSumReps (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)

/-- `A` is a `B_2[2]` set: every sum has at most 2 unordered representations. -/
def IsB22 (A : Finset ℕ) : Prop :=
  ∀ s : ℕ, (unorderedSumReps A s).card ≤ 2

/-- Difference fiber `S_d(A) = {a ∈ A : a + d ∈ A}`. -/
def fiber (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter (fun a => a + d ∈ A)

/-- Difference multiplicity `r_{A-A}(d) = |S_d(A)|`. -/
def diffCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  (fiber A d).card

/-- Multiplicity-2 sumset `S_2(A) = {s ∈ A + A : r_A(s) = 2}`. -/
def satSums (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).image (fun p => p.1 + p.2)).filter (fun s => (unorderedSumReps A s).card = 2)

/-- Cleared-denominator O'Bryant pair energy numerator: `2 * ∑_{1 ≤ d < N} (N - d) * r(d)`. -/
def ePairNum (A : Finset ℕ) (N : ℕ) : ℕ :=
  2 * ∑ d ∈ Finset.Ico 1 N, (N - d) * diffCount A d

/-! ### Elementary Arithmetic & Cauchy–Schwarz Helpers -/

private lemma nat_sum_mul_sq_le (s : Finset ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  suffices h : ((∑ i ∈ s, f i * g i : ℕ) : ℤ) ^ 2 ≤
      ((∑ i ∈ s, f i ^ 2 : ℕ) : ℤ) * ((∑ i ∈ s, g i ^ 2 : ℕ) : ℤ) by
    exact_mod_cast h
  have hnn : (0 : ℤ) ≤
      ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) * g j - (f j : ℤ) * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) * g j - (f j : ℤ) * g i) ^ 2 =
        2 * ((∑ i ∈ s, (f i : ℤ) ^ 2) * (∑ j ∈ s, (g j : ℤ) ^ 2) -
          (∑ i ∈ s, (f i : ℤ) * g i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, ((f i : ℤ) * g j - (f j : ℤ) * g i) ^ 2 =
        (f i : ℤ) ^ 2 * (∑ j ∈ s, (g j : ℤ) ^ 2) +
        (g i : ℤ) ^ 2 * (∑ j ∈ s, (f j : ℤ) ^ 2) -
        2 * ((f i : ℤ) * g i) * (∑ j ∈ s, (f j : ℤ) * g j) := by
      intro i _
      have hsub : ∀ j ∈ s, ((f i : ℤ) * g j - (f j : ℤ) * g i) ^ 2 =
          ((f i : ℤ) ^ 2 * (g j : ℤ) ^ 2 + (g i : ℤ) ^ 2 * (f j : ℤ) ^ 2) -
          2 * ((f i : ℤ) * g i) * ((f j : ℤ) * g j) := fun j _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  push_cast
  linarith

private lemma sum_Ico_eq_sum_range (N : ℕ) (f : ℕ → ℕ) (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.Ico 1 N, f k = ∑ k ∈ Finset.range N, f k := by
  induction N with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [hf0]
    | succ m =>
      rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma sum_Ico_sub_eq_sum_range (N : ℕ) (f : ℕ → ℕ) (hf0 : f 0 = 0) :
    ∑ d ∈ Finset.Ico 1 N, f (N - d) = ∑ k ∈ Finset.range N, f k := by
  rw [← sum_Ico_eq_sum_range N f hf0]
  refine Finset.sum_bij (fun d _ => N - d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_Ico] at hd ⊢
    omega
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_Ico] at hd₁ hd₂
    omega
  · intro k hk
    refine ⟨N - k, ?_, ?_⟩
    · simp only [Finset.mem_Ico] at hk ⊢
      omega
    · simp only [Finset.mem_Ico] at hk
      omega
  · intro _ _
    rfl

private lemma two_mul_sum_range (N : ℕ) :
    2 * ∑ k ∈ Finset.range N, k = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma six_mul_sum_range_sq (N : ℕ) :
    6 * ∑ k ∈ Finset.range N, k ^ 2 = N * (N - 1) * (2 * N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      rw [h1, h2]
      ring

/-! ### Rectangle-to-$S_2$ Fiber Counting -/

private lemma two_mul_card_lt_pairs (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter (fun q => q.1 < q.2)).card = S.card * (S.card - 1) := by
  let lt := (S ×ˢ S).filter (fun q => q.1 < q.2)
  let gt := (S ×ˢ S).filter (fun q => q.2 < q.1)
  have hdisj : Disjoint lt gt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [lt, gt, Finset.mem_filter] at h1 h2
    omega
  have hunion : lt ∪ gt = S.offDiag := by
    ext ⟨a, b⟩
    simp only [lt, gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hgt⟩)
      · exact ⟨ha, hb, ne_of_lt hlt⟩
      · exact ⟨ha, hb, ne_of_gt hgt⟩
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hgt⟩
  have hswap : lt.card = gt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [lt, gt, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ h
      refine ⟨(b, a), ?_, rfl⟩
      simp only [lt, gt, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hsum : lt.card + gt.card = S.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change 2 * lt.card = S.card * (S.card - 1)
  omega

private lemma pair_set_eq_of_lt {x₁ y₁ x₂ y₂ : ℕ × ℕ}
    (h1 : x₁.1 < y₁.1) (h2 : x₂.1 < y₂.1)
    (heq : ({x₁, y₁} : Finset (ℕ × ℕ)) = {x₂, y₂}) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hx1 : x₁ = x₂ ∨ x₁ = y₂ := by
    have : x₁ ∈ ({x₂, y₂} : Finset (ℕ × ℕ)) := heq ▸ Finset.mem_insert_self x₁ {y₁}
    simpa using this
  have hx2 : x₂ = x₁ ∨ x₂ = y₁ := by
    have : x₂ ∈ ({x₁, y₁} : Finset (ℕ × ℕ)) := heq.symm ▸ Finset.mem_insert_self x₂ {y₂}
    simpa using this
  have hy1 : y₁ = x₂ ∨ y₁ = y₂ := by
    have : y₁ ∈ ({x₂, y₂} : Finset (ℕ × ℕ)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    simpa using this
  have hx : x₁ = x₂ := by
    rcases hx1 with rfl | h1'
    · rfl
    · rcases hx2 with h2' | h2'
      · exact h2'.symm
      · exfalso
        have := congrArg Prod.fst h1'
        have := congrArg Prod.fst h2'
        omega
  refine ⟨hx, ?_⟩
  rcases hy1 with hy1' | hy1'
  · exfalso
    have := congrArg Prod.fst hx
    have := congrArg Prod.fst hy1'
    omega
  · exact hy1'

/-- Every positive-difference rectangle in a `B_2[2]` set maps into `S_2(A)` with
    fiber size at most 2, yielding `∑_{d ∈ D} r(d)(r(d) - 1) ≤ 4 |S_2(A)|`. -/
/-- Sums of `A` witnessed by a rectangle with difference in `D`. -/
def rectSums (A D : Finset ℕ) : Finset ℕ :=
  D.biUnion fun d =>
    ((fiber A d ×ˢ fiber A d).filter fun q => q.1 < q.2).image fun q => q.1 + q.2 + d

/-- Localized short-difference saturated sums `S_2^{(<N)}(A)` (`1 ≤ d < N`). -/
def shortSatSums (A : Finset ℕ) (N : ℕ) : Finset ℕ :=
  rectSums A (Finset.Ico 1 N)

private theorem rect_pairs_le_four_mul_rectSums_and_subset (A D : Finset ℕ)
    (hA : IsB22 A) (h0 : 0 ∉ D) :
    (∑ d ∈ D, diffCount A d * (diffCount A d - 1) ≤ 4 * (rectSums A D).card) ∧
      rectSums A D ⊆ satSums A := by
  classical
  let P : Finset (ℕ × ℕ × ℕ) :=
    D.biUnion (fun d =>
      ((fiber A d ×ˢ fiber A d).filter (fun q => q.1 < q.2)).image (fun q => (d, q)))
  have hP_mem : ∀ t : ℕ × ℕ × ℕ, t ∈ P ↔
      t.1 ∈ D ∧ t.2.1 ∈ A ∧ t.2.1 + t.1 ∈ A ∧ t.2.2 ∈ A ∧ t.2.2 + t.1 ∈ A ∧ t.2.1 < t.2.2 := by
    intro ⟨d, a₁, a₂⟩
    simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, fiber]
    constructor
    · rintro ⟨d', hd', ⟨q₁, q₂⟩, ⟨⟨⟨hq₁, hq₁d⟩, ⟨hq₂, hq₂d⟩⟩, hlt⟩, heq⟩
      cases heq
      exact ⟨hd', hq₁, hq₁d, hq₂, hq₂d, hlt⟩
    · rintro ⟨hd, ha₁, ha₁d, ha₂, ha₂d, hlt⟩
      exact ⟨d, hd, (a₁, a₂), ⟨⟨⟨ha₁, ha₁d⟩, ⟨ha₂, ha₂d⟩⟩, hlt⟩, rfl⟩
  have hP_card : 2 * P.card = ∑ d ∈ D, diffCount A d * (diffCount A d - 1) := by
    have hdisj : Set.PairwiseDisjoint (D : Set ℕ)
        (fun d => ((fiber A d ×ˢ fiber A d).filter (fun q => q.1 < q.2)).image (fun q => (d, q))) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨q₁, _, rfl⟩
      rcases hx₂ with ⟨q₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    rw [Finset.card_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact two_mul_card_lt_pairs (fiber A d)
  let f : ℕ × ℕ × ℕ → ℕ := fun t => t.2.1 + t.2.2 + t.1
  let p₁ : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.2.1, t.2.2 + t.1)
  let p₂ : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (min t.2.2 (t.2.1 + t.1), max t.2.2 (t.2.1 + t.1))
  have hreps : ∀ t ∈ P,
      ({p₁ t, p₂ t} : Finset (ℕ × ℕ)) = unorderedSumReps A (f t) ∧ (p₁ t).1 < (p₂ t).1 := by
    intro t ht
    rcases (hP_mem t).mp ht with ⟨hd, ha₁, ha₁d, ha₂, ha₂d, hlt⟩
    have hd_pos : 1 ≤ t.1 := by
      have : t.1 ≠ 0 := fun h => h0 (h ▸ hd)
      omega
    have hp1_mem : p₁ t ∈ unorderedSumReps A (f t) := by
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product, p₁, f]
      exact ⟨⟨ha₁, ha₂d⟩, by omega, by omega⟩
    have hp2_mem : p₂ t ∈ unorderedSumReps A (f t) := by
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product, p₂, f]
      rcases le_total t.2.2 (t.2.1 + t.1) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact ⟨⟨ha₂, ha₁d⟩, hle, by omega⟩
      · rw [min_eq_right hle, max_eq_left hle]
        exact ⟨⟨ha₁d, ha₂⟩, hle, by omega⟩
    have hlt_fst : (p₁ t).1 < (p₂ t).1 := by
      simp only [p₁, p₂]
      omega
    have hp_ne : p₁ t ≠ p₂ t := fun h => by
      have := congrArg Prod.fst h
      omega
    have hsub : ({p₁ t, p₂ t} : Finset (ℕ × ℕ)) ⊆ unorderedSumReps A (f t) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp1_mem
      · exact hp2_mem
    have heq : ({p₁ t, p₂ t} : Finset (ℕ × ℕ)) = unorderedSumReps A (f t) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hp_ne]; exact hA (f t))
    exact ⟨heq, hlt_fst⟩
  have hf_mem : ∀ t ∈ P, f t ∈ satSums A := by
    intro t ht
    rcases hreps t ht with ⟨heq, hlt_fst⟩
    rcases (hP_mem t).mp ht with ⟨_, ha₁, _, _, ha₂d, _⟩
    have hp_ne : p₁ t ≠ p₂ t := fun h => by
      have := congrArg Prod.fst h
      omega
    simp only [satSums, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
    refine ⟨⟨p₁ t, ⟨ha₁, ha₂d⟩, by simp only [p₁, f]; omega⟩, ?_⟩
    rw [← heq, Finset.card_pair hp_ne]
  have hfiber_le : ∀ s ∈ satSums A, (P.filter (fun t => f t = s)).card ≤ 2 := by
    intro s _
    by_cases hne : (P.filter (fun t => f t = s)).Nonempty
    · rcases hne with ⟨t₀, ht₀⟩
      rw [Finset.mem_filter] at ht₀
      rcases hreps t₀ ht₀.1 with ⟨heq₀, hlt₀⟩
      let target : Finset ℕ := {(p₂ t₀).1, (p₂ t₀).2}
      have hcard_le : (P.filter (fun t => f t = s)).card ≤ target.card := by
        refine Finset.card_le_card_of_injOn (fun t => t.2.2) ?_ ?_
        · intro t ht
          rw [Finset.mem_coe, Finset.mem_filter] at ht
          rcases hreps t ht.1 with ⟨heqt, hltt⟩
          have hset : ({p₁ t, p₂ t} : Finset (ℕ × ℕ)) = {p₁ t₀, p₂ t₀} := by
            rw [heqt, ht.2, ← ht₀.2, heq₀]
          have hp2_eq : p₂ t = p₂ t₀ := (pair_set_eq_of_lt hltt hlt₀ hset).2
          simp only [target, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          rcases le_total t.2.2 (t.2.1 + t.1) with hle | hle
          · left
            have : (p₂ t).1 = t.2.2 := by simp [p₂, min_eq_left hle]
            rw [← this, hp2_eq]
          · right
            have : (p₂ t).2 = t.2.2 := by simp [p₂, max_eq_left hle]
            rw [← this, hp2_eq]
        · intro t₁ ht₁ t₂ ht₂ ha2_eq
          rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
          rcases hreps t₁ ht₁.1 with ⟨heq₁, hlt₁⟩
          rcases hreps t₂ ht₂.1 with ⟨heq₂, hlt₂⟩
          have hset : ({p₁ t₁, p₂ t₁} : Finset (ℕ × ℕ)) = {p₁ t₂, p₂ t₂} := by
            rw [heq₁, ht₁.2, ← ht₂.2, heq₂]
          have hp1_eq : p₁ t₁ = p₁ t₂ := (pair_set_eq_of_lt hlt₁ hlt₂ hset).1
          have ha1_eq : t₁.2.1 = t₂.2.1 := by
            simpa [p₁] using congrArg Prod.fst hp1_eq
          have ha2_eq' : t₁.2.2 = t₂.2.2 := ha2_eq
          have hd_eq : t₁.1 = t₂.1 := by
            have hf12 : f t₁ = f t₂ := ht₁.2.trans ht₂.2.symm
            simp only [f] at hf12
            omega
          exact Prod.ext hd_eq (Prod.ext ha1_eq ha2_eq')
      have htarget_le : target.card ≤ 2 := by
        calc target.card ≤ ({(p₂ t₀).2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      exact hcard_le.trans htarget_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hImg_eq : P.image f = rectSums A D := by
    ext s
    simp only [Finset.mem_image, Finset.mem_biUnion, P, rectSums, f]
    constructor
    · rintro ⟨t, ⟨d, hd, q, hq, rfl⟩, rfl⟩
      exact ⟨d, hd, q, hq, rfl⟩
    · rintro ⟨d, hd, q, hq, rfl⟩
      exact ⟨(d, q), ⟨d, hd, q, hq, rfl⟩, rfl⟩
  have hImg_sub : P.image f ⊆ satSums A := Finset.image_subset_iff.mpr hf_mem
  have hP_le : P.card ≤ 2 * (P.image f).card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun t ht => Finset.mem_image_of_mem f ht)]
    calc ∑ s ∈ P.image f, (P.filter (fun t => f t = s)).card
        ≤ ∑ _s ∈ P.image f, 2 := Finset.sum_le_sum fun s hs => hfiber_le s (hImg_sub hs)
      _ = 2 * (P.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hImg_eq] at hP_le hImg_sub
  exact ⟨by omega, hImg_sub⟩

theorem rect_pairs_le_four_mul_rectSums (A D : Finset ℕ) (hA : IsB22 A) (h0 : 0 ∉ D) :
    ∑ d ∈ D, diffCount A d * (diffCount A d - 1) ≤ 4 * (rectSums A D).card :=
  (rect_pairs_le_four_mul_rectSums_and_subset A D hA h0).1

theorem rectSums_subset_satSums (A D : Finset ℕ) (hA : IsB22 A) (h0 : 0 ∉ D) :
    rectSums A D ⊆ satSums A :=
  (rect_pairs_le_four_mul_rectSums_and_subset A D hA h0).2

theorem rect_pairs_le_four_mul_satSums (A D : Finset ℕ) (hA : IsB22 A) (h0 : 0 ∉ D) :
    ∑ d ∈ D, diffCount A d * (diffCount A d - 1) ≤ 4 * (satSums A).card :=
  (rect_pairs_le_four_mul_rectSums A D hA h0).trans
    (Nat.mul_le_mul_left 4 (Finset.card_le_card (rectSums_subset_satSums A D hA h0)))

/-- Exact 2-sided lower bound: `2 * |rectSums A D| ≤ ∑_{d ∈ D} r(d)(r(d) - 1)`. -/
theorem two_mul_rectSums_le_rect_pairs (A D : Finset ℕ) :
    2 * (rectSums A D).card ≤ ∑ d ∈ D, diffCount A d * (diffCount A d - 1) := by
  calc 2 * (rectSums A D).card
      ≤ 2 * ∑ d ∈ D,
          (((fiber A d ×ˢ fiber A d).filter fun q => q.1 < q.2).image
            fun q => q.1 + q.2 + d).card :=
        Nat.mul_le_mul_left 2 Finset.card_biUnion_le
    _ ≤ 2 * ∑ d ∈ D, ((fiber A d ×ˢ fiber A d).filter fun q => q.1 < q.2).card :=
        Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun d _ => Finset.card_image_le)
    _ = ∑ d ∈ D, 2 * ((fiber A d ×ˢ fiber A d).filter fun q => q.1 < q.2).card := by
        rw [Finset.mul_sum]
    _ = ∑ d ∈ D, diffCount A d * (diffCount A d - 1) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        have h := two_mul_card_lt_pairs (fiber A d)
        dsimp only [diffCount]
        linarith

theorem shortSatSums_subset_satSums (A : Finset ℕ) (N : ℕ) (hA : IsB22 A) :
    shortSatSums A N ⊆ satSums A :=
  rectSums_subset_satSums A (Finset.Ico 1 N) hA (by simp)

theorem rect_pairs_short_le_four_mul_shortSatSums (A : Finset ℕ) (N : ℕ) (hA : IsB22 A) :
    ∑ d ∈ Finset.Ico 1 N, diffCount A d * (diffCount A d - 1) ≤ 4 * (shortSatSums A N).card :=
  rect_pairs_le_four_mul_rectSums A (Finset.Ico 1 N) hA (by simp)

theorem two_mul_shortSatSums_le_rect_pairs_short (A : Finset ℕ) (N : ℕ) :
    2 * (shortSatSums A N).card ≤ ∑ d ∈ Finset.Ico 1 N, diffCount A d * (diffCount A d - 1) :=
  two_mul_rectSums_le_rect_pairs A (Finset.Ico 1 N)

/-! ### Theorem 13: Exact Finite $S_2$-Energy Bridge -/

/-- **Theorem 13 (Exact Cleared-Denominator Form):**
    For any finite `B_2[2]` set `A ⊆ ℕ` and any window scale `N`,
    `3 * (ePairNum A N - N * (N - 1))^2 ≤ 8 * N * (N - 1) * (2 * N - 1) * |S_2(A)|`.
    Dividing by `3 * N^4` yields `E_pair(N)/N ≤ (N-1)/N + (4/√3) * √(|S_2(A)| / N)`. -/
/-- **Theorem 13 (Localized Short-Difference Form):**
    `3 * (ePairNum A N - N * (N - 1))^2 ≤ 8 * N * (N - 1) * (2 * N - 1) * |S_2^{(<N)}(A)|`. -/
theorem theorem13_short_s2_energy_bridge (A : Finset ℕ) (N : ℕ) (hA : IsB22 A) :
    3 * (ePairNum A N - N * (N - 1)) ^ 2 ≤
      8 * N * (N - 1) * (2 * N - 1) * (shortSatSums A N).card := by
  let D := Finset.Ico 1 N
  have hlin : 2 * ∑ d ∈ D, (N - d) = N * (N - 1) := by
    rw [sum_Ico_sub_eq_sum_range N (fun k => k) rfl]
    exact two_mul_sum_range N
  have hsq : 6 * ∑ d ∈ D, (N - d) ^ 2 = N * (N - 1) * (2 * N - 1) := by
    rw [sum_Ico_sub_eq_sum_range N (fun k => k ^ 2) (by simp)]
    exact six_mul_sum_range_sq N
  have hexcess : ePairNum A N - N * (N - 1) ≤
      2 * ∑ d ∈ D, (N - d) * (diffCount A d - 1) := by
    apply Nat.sub_le_of_le_add
    rw [← hlin, ePairNum, ← mul_add, ← Finset.sum_add_distrib]
    apply Nat.mul_le_mul_left 2
    refine Finset.sum_le_sum fun d _ => ?_
    have hr : diffCount A d ≤ 1 + (diffCount A d - 1) := by omega
    calc (N - d) * diffCount A d
        ≤ (N - d) * (1 + (diffCount A d - 1)) := Nat.mul_le_mul_left _ hr
      _ = (N - d) * (diffCount A d - 1) + (N - d) := by ring
  have hcs : (∑ d ∈ D, (N - d) * (diffCount A d - 1)) ^ 2 ≤
      (∑ d ∈ D, (N - d) ^ 2) * (∑ d ∈ D, (diffCount A d - 1) ^ 2) :=
    nat_sum_mul_sq_le D (fun d => N - d) (fun d => diffCount A d - 1)
  have hdiff_sq : ∑ d ∈ D, (diffCount A d - 1) ^ 2 ≤ 4 * (shortSatSums A N).card := by
    calc ∑ d ∈ D, (diffCount A d - 1) ^ 2
        ≤ ∑ d ∈ D, diffCount A d * (diffCount A d - 1) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [sq]
          exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
      _ ≤ 4 * (shortSatSums A N).card := rect_pairs_short_le_four_mul_shortSatSums A N hA
  have h6 : 2 * (3 * (ePairNum A N - N * (N - 1)) ^ 2) ≤
      2 * (8 * N * (N - 1) * (2 * N - 1) * (shortSatSums A N).card) := by
    calc 2 * (3 * (ePairNum A N - N * (N - 1)) ^ 2)
        = 6 * (ePairNum A N - N * (N - 1)) ^ 2 := by ring
      _ ≤ 6 * (2 * ∑ d ∈ D, (N - d) * (diffCount A d - 1)) ^ 2 :=
          Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hexcess 2)
      _ = 4 * (6 * (∑ d ∈ D, (N - d) * (diffCount A d - 1)) ^ 2) := by ring
      _ ≤ 4 * (6 * ((∑ d ∈ D, (N - d) ^ 2) * (∑ d ∈ D, (diffCount A d - 1) ^ 2))) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 6 hcs)
      _ = 4 * ((6 * ∑ d ∈ D, (N - d) ^ 2) * (∑ d ∈ D, (diffCount A d - 1) ^ 2)) := by ring
      _ = 4 * (N * (N - 1) * (2 * N - 1) * (∑ d ∈ D, (diffCount A d - 1) ^ 2)) := by rw [hsq]
      _ ≤ 4 * (N * (N - 1) * (2 * N - 1) * (4 * (shortSatSums A N).card)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hdiff_sq)
      _ = 2 * (8 * N * (N - 1) * (2 * N - 1) * (shortSatSums A N).card) := by ring
  exact Nat.le_of_mul_le_mul_left h6 (by decide)

/-- **Theorem 13 (Localized Crude Corollary):**
    `(ePairNum A N - N * (N - 1))^2 ≤ 16 * N^3 * |S_2^{(<N)}(A)|`. -/
theorem theorem13_short_s2_energy_bridge_crude (A : Finset ℕ) (N : ℕ) (hA : IsB22 A) :
    (ePairNum A N - N * (N - 1)) ^ 2 ≤ 16 * N ^ 3 * (shortSatSums A N).card := by
  have h3 := theorem13_short_s2_energy_bridge A N hA
  have hpoly : N * (N - 1) * (2 * N - 1) ≤ 2 * N ^ 3 := by
    calc N * (N - 1) * (2 * N - 1)
        ≤ N * N * (2 * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left N (Nat.sub_le N 1)) (Nat.sub_le (2 * N) 1)
      _ = 2 * N ^ 3 := by ring
  have h16 : 8 * N * (N - 1) * (2 * N - 1) * (shortSatSums A N).card ≤
      16 * N ^ 3 * (shortSatSums A N).card := by
    have : 8 * N * (N - 1) * (2 * N - 1) = 8 * (N * (N - 1) * (2 * N - 1)) := by ring
    rw [this]
    calc 8 * (N * (N - 1) * (2 * N - 1)) * (shortSatSums A N).card
        ≤ 8 * (2 * N ^ 3) * (shortSatSums A N).card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hpoly)
      _ = 16 * N ^ 3 * (shortSatSums A N).card := by ring
  omega

/-- **Theorem 13 (Global Form, Corollary of Localized Form):** -/
theorem theorem13_s2_energy_bridge (A : Finset ℕ) (N : ℕ) (hA : IsB22 A) :
    3 * (ePairNum A N - N * (N - 1)) ^ 2 ≤
      8 * N * (N - 1) * (2 * N - 1) * (satSums A).card :=
  (theorem13_short_s2_energy_bridge A N hA).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (shortSatSums_subset_satSums A N hA)))

/-- **Theorem 13 (Global Crude Corollary):** -/
theorem theorem13_s2_energy_bridge_crude (A : Finset ℕ) (N : ℕ) (hA : IsB22 A) :
    (ePairNum A N - N * (N - 1)) ^ 2 ≤ 16 * N ^ 3 * (satSums A).card :=
  (theorem13_short_s2_energy_bridge_crude A N hA).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (shortSatSums_subset_satSums A N hA)))

end Erdos158Thm13
