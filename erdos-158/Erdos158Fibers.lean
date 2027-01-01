import Defs

/-!
# Structural Fiber Theorems for Finite `B₂[2]` Sets (Erdős Problem #158)

This file formalizes three elementary, self-contained structural results for
finite `B₂[2]` sets over `ℤ` (equivalently `ℕ` via `Int.ofNat`):

1. **Theorem 1 (`rect_diff_identity`)**: Exact Rectangle–Difference Identity
   `∑_{d ≥ 1} C(r_d, 2) = 2 * U₂(A) + D₂(A)`.
2. **Theorem 2 (`no_nonadjacent_3ap`, `unique_4ap`, `no_5ap`, `sidon_fiber_of_no_4ap`,
   `one_deletion_sidon_fiber`)**:
   - No two non-adjacent 3-term arithmetic progressions of the same step `d ≥ 1`.
   - At most one 4-term AP of step `d ≥ 1` (hence no 5-term AP of step `d ≥ 1`).
   - Deleting the unique `a + d` from the difference fiber `S_d(A)` (if a 4-AP
     exists) leaves a strict Sidon set `S_d'(A)` of size `|S_d(A)| - 1`.
3. **Proposition (`twin_spike_is_b22`, `twin_spike_fiber_one`)**:
   For any Sidon set `B`, `A = 3B ∪ (3B + 1)` is `B₂[2]` with `S₁(A) = 3B`,
   so `r_{A-A}(1) = |B|`.

Note: This file uses standard Mathlib definitions over `ℤ` so that edge cases
such as `0 ∈ A`, empty/singleton sets, and arbitrary integer shifts are handled
uniformly without truncated natural-number subtraction.
-/

open Finset

namespace Erdos158Fibers

open Erdos158.Z

/-- Difference fiber `S_d(A) = {a ∈ A | a + d ∈ A}`. -/
def diffFiber (A : Finset ℤ) (d : ℤ) : Finset ℤ :=
  A.filter fun a => a + d ∈ A

/-- Helper: if three distinct ordered pairs `(a, b)` with `a ≤ b` in `A` sum to `s`,
then `A` is not `B₂[2]`. -/
lemma not_three_sumReps {A : Finset ℤ} (hA : IsB22 A) {s : ℤ}
    {p₁ p₂ p₃ : ℤ × ℤ}
    (hp₁ : p₁ ∈ sumReps A s) (hp₂ : p₂ ∈ sumReps A s) (hp₃ : p₃ ∈ sumReps A s)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) : False := by
  have hsub : ({p₁, p₂, p₃} : Finset (ℤ × ℤ)) ⊆ sumReps A s := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hcard : ({p₁, p₂, p₃} : Finset (ℤ × ℤ)).card = 3 := by
    simp [h12, h13, h23]
  have hle : 3 ≤ (sumReps A s).card := hcard ▸ card_le_card hsub
  exact absurd (hA s) (by omega)

/-- **Theorem 2(i) (No non-adjacent 3-APs of step `d ≥ 1`)**:
In any `B₂[2]` set `A`, if `a < b` are both starts of 3-term arithmetic progressions
of step `d ≥ 1` contained in `A`, then `b = a + d`. -/
theorem no_nonadjacent_3ap {A : Finset ℤ} (hA : IsB22 A) {d a b : ℤ} (hd : 1 ≤ d)
    (ha0 : a ∈ A) (ha1 : a + d ∈ A) (ha2 : a + 2 * d ∈ A)
    (hb0 : b ∈ A) (hb1 : b + d ∈ A) (hb2 : b + 2 * d ∈ A)
    (hab : a < b) : b = a + d := by
  by_contra hne
  have hlt_or_gt : b < a + d ∨ a + d < b := lt_or_gt_of_ne hne
  let s : ℤ := a + b + 2 * d
  have hp1 : (a, b + 2 * d) ∈ sumReps A s := by
    simp only [sumReps, mem_filter, mem_product]
    exact ⟨⟨ha0, hb2⟩, by omega, by omega⟩
  rcases hlt_or_gt with hlt | hgt
  · have hp2 : (b, a + 2 * d) ∈ sumReps A s := by
      simp only [sumReps, mem_filter, mem_product]
      exact ⟨⟨hb0, ha2⟩, by omega, by omega⟩
    have hp3 : (a + d, b + d) ∈ sumReps A s := by
      simp only [sumReps, mem_filter, mem_product]
      exact ⟨⟨ha1, hb1⟩, by omega, by omega⟩
    exact not_three_sumReps hA hp1 hp2 hp3
      (by intro h; simp only [Prod.mk.injEq] at h; omega)
      (by intro h; simp only [Prod.mk.injEq] at h; omega)
      (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · have hp2 : (a + d, b + d) ∈ sumReps A s := by
      simp only [sumReps, mem_filter, mem_product]
      exact ⟨⟨ha1, hb1⟩, by omega, by omega⟩
    have hp3 : (min (a + 2 * d) b, max (a + 2 * d) b) ∈ sumReps A s := by
      simp only [sumReps, mem_filter, mem_product]
      refine ⟨⟨?_, ?_⟩, min_le_max, by omega⟩
      · rcases min_cases (a + 2 * d) b with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, ha2, hb0]
      · rcases max_cases (a + 2 * d) b with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, ha2, hb0]
    exact not_three_sumReps hA hp1 hp2 hp3
      (by intro h; simp only [Prod.mk.injEq] at h; omega)
      (by intro h; simp only [Prod.mk.injEq] at h; omega)
      (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- **Theorem 2(ii) (Uniqueness of 4-APs of step `d ≥ 1`)**:
A `B₂[2]` set contains at most one 4-term arithmetic progression of any fixed step `d ≥ 1`. -/
theorem unique_4ap {A : Finset ℤ} (hA : IsB22 A) {d a b : ℤ} (hd : 1 ≤ d)
    (ha0 : a ∈ A) (ha1 : a + d ∈ A) (ha2 : a + 2 * d ∈ A) (ha3 : a + 3 * d ∈ A)
    (hb0 : b ∈ A) (hb1 : b + d ∈ A) (hb2 : b + 2 * d ∈ A) (hb3 : b + 3 * d ∈ A) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb_eq : b = a + d :=
      no_nonadjacent_3ap hA hd ha0 ha1 ha2 hb0 hb1 hb2 hlt
    have hcontra : b + d = a + d :=
      no_nonadjacent_3ap hA hd ha0 ha1 ha2 hb1
        (by convert hb2 using 1; ring) (by convert hb3 using 1; ring) (by omega)
    omega
  · have ha_eq : a = b + d :=
      no_nonadjacent_3ap hA hd hb0 hb1 hb2 ha0 ha1 ha2 hgt
    have hcontra : a + d = b + d :=
      no_nonadjacent_3ap hA hd hb0 hb1 hb2 ha1
        (by convert ha2 using 1; ring) (by convert ha3 using 1; ring) (by omega)
    omega

/-- **Corollary (No 5-APs of step `d ≥ 1`)**:
No `B₂[2]` set contains a 5-term arithmetic progression of step `d ≥ 1`. -/
theorem no_5ap {A : Finset ℤ} (hA : IsB22 A) {d a : ℤ} (hd : 1 ≤ d)
    (ha0 : a ∈ A) (ha1 : a + d ∈ A) (ha2 : a + 2 * d ∈ A)
    (ha3 : a + 3 * d ∈ A) (ha4 : a + 4 * d ∈ A) : False := by
  have heq : a = a + d :=
    unique_4ap hA hd ha0 ha1 ha2 ha3 ha1
      (by convert ha2 using 1; ring)
      (by convert ha3 using 1; ring)
      (by convert ha4 using 1; ring)
  omega

/-- Key collision lemma for Theorem 2(iii): any nontrivial sum collision inside
the difference fiber `S_d(A)` must come from a 4-AP `{u₁, u₁+d, u₁+2d, u₁+3d} ⊆ A`
with `u₁ < u₂ = v₂ = u₁ + d < v₁ = u₁ + 2d`. -/
theorem fiber_collision_forces_4ap {A : Finset ℤ} (hA : IsB22 A) {d u₁ v₁ u₂ v₂ : ℤ}
    (hd : 1 ≤ d)
    (hu₁ : u₁ ∈ diffFiber A d) (hv₁ : v₁ ∈ diffFiber A d)
    (hu₂ : u₂ ∈ diffFiber A d) (hv₂ : v₂ ∈ diffFiber A d)
    (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) (h12 : u₁ < u₂)
    (hsum : u₁ + v₁ = u₂ + v₂) :
    u₂ = u₁ + d ∧ v₂ = u₁ + d ∧ v₁ = u₁ + 2 * d ∧
    u₁ ∈ A ∧ u₁ + d ∈ A ∧ u₁ + 2 * d ∈ A ∧ u₁ + 3 * d ∈ A := by
  simp only [diffFiber, mem_filter] at hu₁ hv₁ hu₂ hv₂
  let s : ℤ := u₁ + v₁ + d
  have hp1 : (u₁, v₁ + d) ∈ sumReps A s := by
    simp only [sumReps, mem_filter, mem_product]
    exact ⟨⟨hu₁.1, hv₁.2⟩, by omega, by omega⟩
  have hp2 : (min (u₁ + d) v₁, max (u₁ + d) v₁) ∈ sumReps A s := by
    simp only [sumReps, mem_filter, mem_product]
    refine ⟨⟨?_, ?_⟩, min_le_max, by omega⟩
    · rcases min_cases (u₁ + d) v₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu₁.2, hv₁.1]
    · rcases max_cases (u₁ + d) v₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu₁.2, hv₁.1]
  have hp3 : (u₂, v₂ + d) ∈ sumReps A s := by
    simp only [sumReps, mem_filter, mem_product]
    exact ⟨⟨hu₂.1, hv₂.2⟩, by omega, by omega⟩
  have hp4 : (min (u₂ + d) v₂, max (u₂ + d) v₂) ∈ sumReps A s := by
    simp only [sumReps, mem_filter, mem_product]
    refine ⟨⟨?_, ?_⟩, min_le_max, by omega⟩
    · rcases min_cases (u₂ + d) v₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu₂.2, hv₂.1]
    · rcases max_cases (u₂ + d) v₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu₂.2, hv₂.1]
  have h12_ne : (u₁, v₁ + d) ≠ (min (u₁ + d) v₁, max (u₁ + d) v₁) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have h13_ne : (u₁, v₁ + d) ≠ (u₂, v₂ + d) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have h23_eq : (min (u₁ + d) v₁, max (u₁ + d) v₁) = (u₂, v₂ + d) := by
    by_contra hne
    exact not_three_sumReps hA hp1 hp2 hp3 h12_ne h13_ne hne
  have h14_ne : (u₁, v₁ + d) ≠ (min (u₂ + d) v₂, max (u₂ + d) v₂) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have h24_eq : (min (u₁ + d) v₁, max (u₁ + d) v₁) = (min (u₂ + d) v₂, max (u₂ + d) v₂) := by
    by_contra hne
    exact not_three_sumReps hA hp1 hp2 hp4 h12_ne h14_ne hne
  simp only [Prod.mk.injEq] at h23_eq h24_eq
  have hu2_eq : u₂ = u₁ + d := by omega
  have hv2_eq : v₂ = u₁ + d := by omega
  have hv1_eq : v₁ = u₁ + 2 * d := by omega
  refine ⟨hu2_eq, hv2_eq, hv1_eq, hu₁.1, ?_, ?_, ?_⟩
  · simpa [hu2_eq] using hu₂.1
  · simpa [hv1_eq] using hv₁.1
  · have : v₁ + d = u₁ + 3 * d := by omega
    simpa [this] using hv₁.2

/-- **Theorem 2(iii), Case 1**: If `A` has no 4-AP of step `d ≥ 1`, then `S_d(A)` is
already a strict Sidon set. -/
theorem sidon_fiber_of_no_4ap {A : Finset ℤ} (hA : IsB22 A) {d : ℤ} (hd : 1 ≤ d)
    (hno4 : ∀ a : ℤ, ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ a + 3 * d ∈ A)) :
    IsSidon (diffFiber A d) := by
  intro s
  by_contra hgt
  have h2 : 2 ≤ (sumReps (diffFiber A d) s).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (sumReps (diffFiber A d) s).card)
  simp only [sumReps, mem_filter, mem_product] at hp hq
  have hneq1 : p.1 ≠ q.1 := by
    intro heq
    apply hpq
    ext
    · exact heq
    · omega
  rcases lt_or_gt_of_ne hneq1 with hlt | hgt'
  · have hcol := fiber_collision_forces_4ap hA hd hp.1.1 hp.1.2 hq.1.1 hq.1.2
      hp.2.1 hq.2.1 hlt (by omega)
    exact hno4 p.1 ⟨hcol.2.2.2.1, hcol.2.2.2.2.1, hcol.2.2.2.2.2.1, hcol.2.2.2.2.2.2⟩
  · have hcol := fiber_collision_forces_4ap hA hd hq.1.1 hq.1.2 hp.1.1 hp.1.2
      hq.2.1 hp.2.1 hgt' (by omega)
    exact hno4 q.1 ⟨hcol.2.2.2.1, hcol.2.2.2.2.1, hcol.2.2.2.2.2.1, hcol.2.2.2.2.2.2⟩

/-- **Theorem 2(iii), Case 2 (1-Deletion Sidon Fiber Theorem)**:
If `{a, a+d, a+2d, a+3d} ⊆ A` is the unique 4-AP of step `d ≥ 1` in a `B₂[2]` set `A`,
then `(diffFiber A d).erase (a + d)` is a strict Sidon set of size `|diffFiber A d| - 1`. -/
theorem one_deletion_sidon_fiber {A : Finset ℤ} (hA : IsB22 A) {d a : ℤ} (hd : 1 ≤ d)
    (ha0 : a ∈ A) (ha1 : a + d ∈ A) (ha2 : a + 2 * d ∈ A) (ha3 : a + 3 * d ∈ A) :
    IsSidon ((diffFiber A d).erase (a + d)) ∧
    ((diffFiber A d).erase (a + d)).card + 1 = (diffFiber A d).card := by
  refine ⟨?_, ?_⟩
  · intro s
    by_contra hgt
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp
      (by omega : 1 < (sumReps ((diffFiber A d).erase (a + d)) s).card)
    simp only [sumReps, mem_filter, mem_product, mem_erase] at hp hq
    have hneq1 : p.1 ≠ q.1 := by
      intro heq; apply hpq; ext
      · exact heq
      · omega
    rcases lt_or_gt_of_ne hneq1 with hlt | hgt'
    · have hcol := fiber_collision_forces_4ap hA hd hp.1.1.2 hp.1.2.2 hq.1.1.2 hq.1.2.2
        hp.2.1 hq.2.1 hlt (by omega)
      have heq_a : p.1 = a := unique_4ap hA hd hcol.2.2.2.1 hcol.2.2.2.2.1
        hcol.2.2.2.2.2.1 hcol.2.2.2.2.2.2 ha0 ha1 ha2 ha3
      exact hq.1.1.1 (by omega)
    · have hcol := fiber_collision_forces_4ap hA hd hq.1.1.2 hq.1.2.2 hp.1.1.2 hp.1.2.2
        hq.2.1 hp.2.1 hgt' (by omega)
      have heq_a : q.1 = a := unique_4ap hA hd hcol.2.2.2.1 hcol.2.2.2.2.1
        hcol.2.2.2.2.2.1 hcol.2.2.2.2.2.2 ha0 ha1 ha2 ha3
      exact hp.1.1.1 (by omega)
  · have hmem : a + d ∈ diffFiber A d := by
      simp only [diffFiber, mem_filter]
      exact ⟨ha1, by convert ha2 using 1; ring⟩
    exact card_erase_add_one hmem

/-- Ordered pairs `((x₁, y₁), (x₂, y₂))` with `x₁ < x₂`, `y₁ - x₁ = y₂ - x₂ ≥ 1`, all in `A`. -/
def rectPairs (A : Finset ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q =>
    q.1.1 < q.2.1 ∧ 1 ≤ q.1.2 - q.1.1 ∧ q.1.2 - q.1.1 = q.2.2 - q.2.1

/-- Sums `s` with `r_A(s) = 2` and no diagonal representation `s = 2a` (`a ∈ A`). -/
def U2Sums (A : Finset ℤ) : Finset ℤ :=
  ((A ×ˢ A).image fun p => p.1 + p.2).filter fun s =>
    (sumReps A s).card = 2 ∧ ∀ a ∈ A, 2 * a ≠ s

/-- Sums `s` with `r_A(s) = 2` and a diagonal representation `s = 2a` (`a ∈ A`). -/
def D2Sums (A : Finset ℤ) : Finset ℤ :=
  ((A ×ˢ A).image fun p => p.1 + p.2).filter fun s =>
    (sumReps A s).card = 2 ∧ ∃ a ∈ A, 2 * a = s

/-- **Theorem 1 (Exact Rectangle–Difference Identity)**:
For any finite `B₂[2]` set `A ⊆ ℤ`,
`∑_{d ∈ (A - A)_{≥1}} C(r_d, 2) = 2 * |U₂(A)| + |D₂(A)|`.
Here the LHS is counted directly as `(rectPairs A).card`. -/
theorem rect_diff_identity {A : Finset ℤ} (hA : IsB22 A) :
    (rectPairs A).card = 2 * (U2Sums A).card + (D2Sums A).card := by
  let f : (ℤ × ℤ) × (ℤ × ℤ) → ℤ := fun q => q.1.1 + q.2.2
  have hmaps : ∀ q ∈ rectPairs A, f q ∈ U2Sums A ∪ D2Sums A := by
    intro q hq
    simp only [rectPairs, mem_filter, mem_product] at hq
    have hsum_eq : q.1.1 + q.2.2 = q.2.1 + q.1.2 := by omega
    have hp1 : (q.1.1, q.2.2) ∈ sumReps A (f q) := by
      simp only [sumReps, mem_filter, mem_product, f]
      exact ⟨⟨hq.1.1.1, hq.1.2.2⟩, by omega, trivial⟩
    have hp2 : (min q.2.1 q.1.2, max q.2.1 q.1.2) ∈ sumReps A (f q) := by
      simp only [sumReps, mem_filter, mem_product, f]
      refine ⟨⟨?_, ?_⟩, min_le_max, by omega⟩
      · rcases min_cases q.2.1 q.1.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hq.1.2.1, hq.1.1.2]
      · rcases max_cases q.2.1 q.1.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hq.1.2.1, hq.1.1.2]
    have hne : (q.1.1, q.2.2) ≠ (min q.2.1 q.1.2, max q.2.1 q.1.2) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    have hcard_ge : 2 ≤ (sumReps A (f q)).card := by
      have hsub : ({(q.1.1, q.2.2), (min q.2.1 q.1.2, max q.2.1 q.1.2)} : Finset (ℤ × ℤ)) ⊆
          sumReps A (f q) := by
        intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      exact (by simp [hne] : ({(q.1.1, q.2.2), (min q.2.1 q.1.2, max q.2.1 q.1.2)} : Finset (ℤ × ℤ)).card = 2) ▸
        card_le_card hsub
    have hcard_eq : (sumReps A (f q)).card = 2 := le_antisymm (hA (f q)) hcard_ge
    have himg : f q ∈ (A ×ˢ A).image (fun p => p.1 + p.2) := by
      exact mem_image.mpr ⟨(q.1.1, q.2.2), mem_product.mpr ⟨hq.1.1.1, hq.1.2.2⟩, rfl⟩
    by_cases hd : ∃ a ∈ A, 2 * a = f q
    · exact mem_union_right _ (mem_filter.mpr ⟨himg, hcard_eq, hd⟩)
    · push Not at hd
      exact mem_union_left _ (mem_filter.mpr ⟨himg, hcard_eq, hd⟩)
  have hdisj : Disjoint (U2Sums A) (D2Sums A) := by
    rw [disjoint_left]
    intro s hu hd
    simp only [U2Sums, D2Sums, mem_filter] at hu hd
    obtain ⟨a, ha, heq⟩ := hd.2.2
    exact hu.2.2 a ha heq
  calc (rectPairs A).card
        = ((U2Sums A ∪ D2Sums A).biUnion fun s => (rectPairs A).filter fun q => f q = s).card := by
            congr 1; ext q; simp only [mem_biUnion, mem_filter]
            exact ⟨fun hq => ⟨f q, hmaps q hq, hq, rfl⟩, fun ⟨_, _, hq, _⟩ => hq⟩
      _ = ∑ s ∈ U2Sums A ∪ D2Sums A, ((rectPairs A).filter fun q => f q = s).card := by
            rw [card_biUnion]
            intro s₁ _ s₂ _ hne
            simp only [Function.onFun, disjoint_left]; intro q h1 h2
            simp only [mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
      _ = ∑ s ∈ U2Sums A, ((rectPairs A).filter fun q => f q = s).card +
          ∑ s ∈ D2Sums A, ((rectPairs A).filter fun q => f q = s).card := by
            rw [sum_union hdisj]
      _ = ∑ _s ∈ U2Sums A, 2 + ∑ _s ∈ D2Sums A, 1 := by
            congr 1
            · apply sum_congr rfl
              intro s hs
              simp only [U2Sums, mem_filter] at hs
              obtain ⟨p₁, p₂, hne, heq_set⟩ := card_eq_two.mp hs.2.1
              have hp₁ : p₁ ∈ sumReps A s := by rw [heq_set]; simp
              have hp₂ : p₂ ∈ sumReps A s := by rw [heq_set]; simp
              simp only [sumReps, mem_filter, mem_product] at hp₁ hp₂
              have hfst_ne : p₁.1 ≠ p₂.1 := by
                intro h; apply hne; ext
                · exact h
                · omega
              wlog hlt : p₁.1 < p₂.1 generalizing p₁ p₂
              · exact this p₂ p₁ hne.symm (by rw [heq_set]; ext; simp [or_comm]) hp₂ hp₁ hfst_ne.symm
                  (lt_of_le_of_ne (le_of_not_gt hlt) hfst_ne.symm)
              have hnd1 : p₁.1 < p₁.2 := lt_of_le_of_ne hp₁.2.1 (by intro h; exact hs.2.2 p₁.1 hp₁.1.1 (by omega))
              have hnd2 : p₂.1 < p₂.2 := lt_of_le_of_ne hp₂.2.1 (by intro h; exact hs.2.2 p₂.1 hp₂.1.1 (by omega))
              let q₁ : (ℤ × ℤ) × (ℤ × ℤ) := ((p₁.1, p₂.2), (p₂.1, p₁.2))
              let q₂ : (ℤ × ℤ) × (ℤ × ℤ) := ((p₁.1, p₂.1), (p₂.2, p₁.2))
              have hq12 : q₁ ≠ q₂ := by
                intro h; simp only [q₁, q₂, Prod.mk.injEq] at h; omega
              have hfib : (rectPairs A).filter (fun q => f q = s) = {q₁, q₂} := by
                ext q
                simp only [mem_filter, rectPairs, mem_product, mem_insert, mem_singleton, f]
                constructor
                · rintro ⟨⟨⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩, hlt_x, hpos, hdiff⟩, hfs⟩
                  have h1 : (q.1.1, q.2.2) ∈ sumReps A s := by
                    simp only [sumReps, mem_filter, mem_product]
                    exact ⟨⟨hx1, hy2⟩, by omega, by omega⟩
                  have h2 : (min q.2.1 q.1.2, max q.2.1 q.1.2) ∈ sumReps A s := by
                    simp only [sumReps, mem_filter, mem_product]
                    refine ⟨⟨?_, ?_⟩, min_le_max, by omega⟩
                    · rcases min_cases q.2.1 q.1.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hx2, hy1]
                    · rcases max_cases q.2.1 q.1.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hx2, hy1]
                  rw [heq_set] at h1 h2
                  simp only [mem_insert, mem_singleton] at h1 h2
                  have h1_ne_2 : (q.1.1, q.2.2) ≠ (min q.2.1 q.1.2, max q.2.1 q.1.2) := by
                    intro h; simp only [Prod.mk.injEq] at h; omega
                  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                  · exact absurd (h1.trans h2.symm) h1_ne_2
                  · rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
                    rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
                    rcases le_total q.2.1 q.1.2 with hle | hle
                    · left
                      have hmin : min q.2.1 q.1.2 = q.2.1 := min_eq_left hle
                      have hmax : max q.2.1 q.1.2 = q.1.2 := max_eq_right hle
                      rw [hmin] at h2a; rw [hmax] at h2b
                      exact Prod.ext (Prod.ext h1a h2b) (Prod.ext h2a h1b)
                    · right
                      have hmin : min q.2.1 q.1.2 = q.1.2 := min_eq_right hle
                      have hmax : max q.2.1 q.1.2 = q.2.1 := max_eq_left hle
                      rw [hmin] at h2a; rw [hmax] at h2b
                      exact Prod.ext (Prod.ext h1a h2a) (Prod.ext h2b h1b)
                  · rcases Prod.mk.inj h1 with ⟨h1a, _⟩
                    rcases Prod.mk.inj h2 with ⟨h2a, _⟩
                    have := min_le_right q.2.1 q.1.2
                    have := min_le_left q.2.1 q.1.2
                    omega
                  · exact absurd (h1.trans h2.symm) h1_ne_2
                · rintro (rfl | rfl)
                  · dsimp only [q₁]; exact ⟨⟨⟨⟨hp₁.1.1, hp₂.1.2⟩, ⟨hp₂.1.1, hp₁.1.2⟩⟩, hlt, by omega, by omega⟩, by omega⟩
                  · dsimp only [q₂]; exact ⟨⟨⟨⟨hp₁.1.1, hp₂.1.1⟩, ⟨hp₂.1.2, hp₁.1.2⟩⟩, by omega, by omega, by omega⟩, by omega⟩
              rw [hfib, card_pair hq12]
            · apply sum_congr rfl
              intro s hs
              simp only [D2Sums, mem_filter] at hs
              obtain ⟨a, ha, h2a⟩ := hs.2.2
              obtain ⟨p₁, p₂, hne, heq_set⟩ := card_eq_two.mp hs.2.1
              have hdiag : (a, a) ∈ sumReps A s := by
                simp only [sumReps, mem_filter, mem_product]
                exact ⟨⟨ha, ha⟩, le_rfl, by omega⟩
              rw [heq_set] at hdiag
              simp only [mem_insert, mem_singleton] at hdiag
              wlog hp2_eq : p₂ = (a, a) generalizing p₁ p₂
              · rcases hdiag with h | h
                · exact this p₂ p₁ hne.symm (by rw [heq_set]; ext; simp [or_comm]) (Or.inr h) h.symm
                · exact absurd h.symm hp2_eq
              have hp₁ : p₁ ∈ sumReps A s := by rw [heq_set]; simp
              simp only [sumReps, mem_filter, mem_product] at hp₁
              have hlt : p₁.1 < a ∧ a < p₁.2 := by
                have hne_a : p₁.1 ≠ a := by
                  intro h; apply hne; rw [hp2_eq]; ext <;> omega
                omega
              let q₀ : (ℤ × ℤ) × (ℤ × ℤ) := ((p₁.1, a), (a, p₁.2))
              have hfib : (rectPairs A).filter (fun q => f q = s) = {q₀} := by
                ext q
                simp only [mem_filter, rectPairs, mem_product, mem_singleton, f]
                constructor
                · rintro ⟨⟨⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩, hlt_x, hpos, hdiff⟩, hfs⟩
                  have h1 : (q.1.1, q.2.2) ∈ sumReps A s := by
                    simp only [sumReps, mem_filter, mem_product]
                    exact ⟨⟨hx1, hy2⟩, by omega, by omega⟩
                  have h2 : (min q.2.1 q.1.2, max q.2.1 q.1.2) ∈ sumReps A s := by
                    simp only [sumReps, mem_filter, mem_product]
                    refine ⟨⟨?_, ?_⟩, min_le_max, by omega⟩
                    · rcases min_cases q.2.1 q.1.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hx2, hy1]
                    · rcases max_cases q.2.1 q.1.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hx2, hy1]
                  rw [heq_set, hp2_eq] at h1 h2
                  simp only [mem_insert, mem_singleton] at h1 h2
                  have h1_ne_2 : (q.1.1, q.2.2) ≠ (min q.2.1 q.1.2, max q.2.1 q.1.2) := by
                    intro h; simp only [Prod.mk.injEq] at h; omega
                  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                  · exact absurd (h1.trans h2.symm) h1_ne_2
                  · rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
                    rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
                    have hmin_a : min q.2.1 q.1.2 = a := h2a
                    have hmax_a : max q.2.1 q.1.2 = a := h2b
                    have hq21 : q.2.1 = a := by omega
                    have hq12 : q.1.2 = a := by omega
                    exact Prod.ext (Prod.ext h1a hq12) (Prod.ext hq21 h1b)
                  · rcases Prod.mk.inj h1 with ⟨h1a, _⟩
                    rcases Prod.mk.inj h2 with ⟨h2a, _⟩
                    have := min_le_left q.2.1 q.1.2
                    omega
                  · exact absurd (h1.trans h2.symm) h1_ne_2
                · rintro rfl
                  dsimp only [q₀]; exact ⟨⟨⟨⟨hp₁.1.1, ha⟩, ⟨ha, hp₁.1.2⟩⟩, hlt.1, by omega, by omega⟩, by omega⟩
              rw [hfib, card_singleton]
      _ = 2 * (U2Sums A).card + (D2Sums A).card := by
            simp [sum_const, mul_comm]

/-- The Twin-Spike construction `A = 3B ∪ (3B + 1)`. -/
def twinSpike (B : Finset ℤ) : Finset ℤ :=
  (B.image fun b => 3 * b) ∪ (B.image fun b => 3 * b + 1)

/-- **Proposition (Twin-Spike Obstruction)**:
For any finite Sidon set `B ⊆ ℤ`, `twinSpike B = 3B ∪ (3B + 1)` is a `B₂[2]` set. -/
theorem twin_spike_is_b22 {B : Finset ℤ} (hB : IsSidon B) :
    IsB22 (twinSpike B) := by
  intro s
  have hB_eq : ∀ b₁ b₂ c₁ c₂, b₁ ∈ B → b₂ ∈ B → c₁ ∈ B → c₂ ∈ B →
      b₁ ≤ b₂ → c₁ ≤ c₂ → b₁ + b₂ = c₁ + c₂ → (b₁, b₂) = (c₁, c₂) := by
    intro b₁ b₂ c₁ c₂ hb1 hb2 hc1 hc2 hle1 hle2 hsum
    have hp1 : (b₁, b₂) ∈ sumReps B (b₁ + b₂) := by
      simp only [sumReps, mem_filter, mem_product]; exact ⟨⟨hb1, hb2⟩, hle1, trivial⟩
    have hp2 : (c₁, c₂) ∈ sumReps B (b₁ + b₂) := by
      simp only [sumReps, mem_filter, mem_product]; exact ⟨⟨hc1, hc2⟩, hle2, hsum.symm⟩
    exact card_le_one.mp (hB (b₁ + b₂)) (b₁, b₂) hp1 (c₁, c₂) hp2
  have hmem_ts : ∀ x ∈ twinSpike B,
      (∃ b ∈ B, x = 3 * b) ∨ (∃ b ∈ B, x = 3 * b + 1) := by
    intro x hx
    simp only [twinSpike, mem_union, mem_image] at hx
    rcases hx with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · -- s ≡ 0 (mod 3): at most 1 representation (both in 3B)
    apply le_trans _ (by decide : 1 ≤ 2)
    rw [card_le_one]
    intro p hp q hq
    simp only [sumReps, mem_filter, mem_product] at hp hq
    rcases hmem_ts p.1 hp.1.1 with ⟨a1, ha1, hpa1⟩ | ⟨a1, _, hpa1⟩ <;>
    rcases hmem_ts p.2 hp.1.2 with ⟨a2, ha2, hpa2⟩ | ⟨a2, _, hpa2⟩ <;>
    rcases hmem_ts q.1 hq.1.1 with ⟨c1, hc1, hqc1⟩ | ⟨c1, _, hqc1⟩ <;>
    rcases hmem_ts q.2 hq.1.2 with ⟨c2, hc2, hqc2⟩ | ⟨c2, _, hqc2⟩ <;>
    try omega
    have heq := hB_eq a1 a2 c1 c2 ha1 ha2 hc1 hc2 (by omega) (by omega) (by omega)
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · -- s ≡ 1 (mod 3): at most 2 representations (one in 3B, one in 3B + 1)
    by_contra hgt
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ :=
      two_lt_card.mp (by omega : 2 < (sumReps (twinSpike B) s).card)
    simp only [sumReps, mem_filter, mem_product] at hp hq hr
    -- Extract the (0 mod 3, 1 mod 3) preimage pair for any such sumRep
    have extract : ∀ x ∈ sumReps (twinSpike B) s,
        ∃ u v : ℤ, u ∈ B ∧ v ∈ B ∧ u + v = (s - 1) / 3 ∧
          ((x.1 = 3 * u ∧ x.2 = 3 * v + 1) ∨ (x.1 = 3 * v + 1 ∧ x.2 = 3 * u)) := by
      intro x hx
      simp only [sumReps, mem_filter, mem_product] at hx
      rcases hmem_ts x.1 hx.1.1 with ⟨a1, ha1, h1⟩ | ⟨a1, ha1, h1⟩ <;>
      rcases hmem_ts x.2 hx.1.2 with ⟨a2, ha2, h2⟩ | ⟨a2, ha2, h2⟩ <;>
      try omega
      · exact ⟨a1, a2, ha1, ha2, by omega, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨a2, a1, ha2, ha1, by omega, Or.inr ⟨h1, h2⟩⟩
    obtain ⟨u1, v1, hu1, hv1, hs1, hp_form⟩ := extract p (by simp [sumReps, hp])
    obtain ⟨u2, v2, hu2, hv2, hs2, hq_form⟩ := extract q (by simp [sumReps, hq])
    obtain ⟨u3, v3, hu3, hv3, hs3, hr_form⟩ := extract r (by simp [sumReps, hr])
    -- By Sidon, the sorted pair (min u v, max u v) is identical across p, q, r
    have hsort12 : (min u1 v1, max u1 v1) = (min u2 v2, max u2 v2) :=
      hB_eq _ _ _ _
        (by rcases min_cases u1 v1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu1, hv1])
        (by rcases max_cases u1 v1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu1, hv1])
        (by rcases min_cases u2 v2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu2, hv2])
        (by rcases max_cases u2 v2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu2, hv2])
        min_le_max min_le_max (by omega)
    have hsort13 : (min u1 v1, max u1 v1) = (min u3 v3, max u3 v3) :=
      hB_eq _ _ _ _
        (by rcases min_cases u1 v1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu1, hv1])
        (by rcases max_cases u1 v1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu1, hv1])
        (by rcases min_cases u3 v3 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu3, hv3])
        (by rcases max_cases u3 v3 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu3, hv3])
        min_le_max min_le_max (by omega)
    simp only [Prod.mk.injEq] at hsort12 hsort13
    have hpair12 : (u2 = u1 ∧ v2 = v1) ∨ (u2 = v1 ∧ v2 = u1) := by
      rcases le_total u1 v1 with h1 | h1 <;> rcases le_total u2 v2 with h2 | h2
      · simp [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] at hsort12; exact Or.inl ⟨hsort12.1.symm, hsort12.2.symm⟩
      · simp [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2] at hsort12; exact Or.inr ⟨hsort12.2.symm, hsort12.1.symm⟩
      · simp [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2] at hsort12; exact Or.inr ⟨hsort12.1.symm, hsort12.2.symm⟩
      · simp [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2] at hsort12; exact Or.inl ⟨hsort12.2.symm, hsort12.1.symm⟩
    have hpair13 : (u3 = u1 ∧ v3 = v1) ∨ (u3 = v1 ∧ v3 = u1) := by
      rcases le_total u1 v1 with h1 | h1 <;> rcases le_total u3 v3 with h3 | h3
      · simp [min_eq_left h1, max_eq_right h1, min_eq_left h3, max_eq_right h3] at hsort13; exact Or.inl ⟨hsort13.1.symm, hsort13.2.symm⟩
      · simp [min_eq_left h1, max_eq_right h1, min_eq_right h3, max_eq_left h3] at hsort13; exact Or.inr ⟨hsort13.2.symm, hsort13.1.symm⟩
      · simp [min_eq_right h1, max_eq_left h1, min_eq_left h3, max_eq_right h3] at hsort13; exact Or.inr ⟨hsort13.1.symm, hsort13.2.symm⟩
      · simp [min_eq_right h1, max_eq_left h1, min_eq_right h3, max_eq_left h3] at hsort13; exact Or.inl ⟨hsort13.2.symm, hsort13.1.symm⟩
    -- Pigeonhole on the 2 possible sorted pairs from {(3u, 3v+1), (3v, 3u+1)}
    have hle_p : p.1 ≤ p.2 := hp.2.1
    have hle_q : q.1 ≤ q.2 := hq.2.1
    have hle_r : r.1 ≤ r.2 := hr.2.1
    have hcollapse : ∀ (x : ℤ × ℤ), x.1 ≤ x.2 →
        ∀ u v, ((u = u1 ∧ v = v1) ∨ (u = v1 ∧ v = u1)) →
        ((x.1 = 3 * u ∧ x.2 = 3 * v + 1) ∨ (x.1 = 3 * v + 1 ∧ x.2 = 3 * u)) →
        x = (min (3 * u1) (3 * v1 + 1), max (3 * u1) (3 * v1 + 1)) ∨
        x = (min (3 * v1) (3 * u1 + 1), max (3 * v1) (3 * u1 + 1)) := by
      intro x hxle u v huv hform
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hform with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Prod.ext (by omega) (by omega)
      · left; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)
    rcases hcollapse p hle_p u1 v1 (Or.inl ⟨rfl, rfl⟩) hp_form with hp1 | hp1 <;>
    rcases hcollapse q hle_q u2 v2 hpair12 hq_form with hq1 | hq1 <;>
    rcases hcollapse r hle_r u3 v3 hpair13 hr_form with hr1 | hr1
    · exact hpq (hp1.trans hq1.symm)
    · exact hpq (hp1.trans hq1.symm)
    · exact hpr (hp1.trans hr1.symm)
    · exact hqr (hq1.trans hr1.symm)
    · exact hqr (hq1.trans hr1.symm)
    · exact hpr (hp1.trans hr1.symm)
    · exact hpq (hp1.trans hq1.symm)
    · exact hpq (hp1.trans hq1.symm)
  · -- s ≡ 2 (mod 3): at most 1 representation (both in 3B + 1)
    apply le_trans _ (by decide : 1 ≤ 2)
    rw [card_le_one]
    intro p hp q hq
    simp only [sumReps, mem_filter, mem_product] at hp hq
    rcases hmem_ts p.1 hp.1.1 with ⟨a1, _, hpa1⟩ | ⟨a1, ha1, hpa1⟩ <;>
    rcases hmem_ts p.2 hp.1.2 with ⟨a2, _, hpa2⟩ | ⟨a2, ha2, hpa2⟩ <;>
    rcases hmem_ts q.1 hq.1.1 with ⟨c1, _, hqc1⟩ | ⟨c1, hc1, hqc1⟩ <;>
    rcases hmem_ts q.2 hq.1.2 with ⟨c2, _, hqc2⟩ | ⟨c2, hc2, hqc2⟩ <;>
    try omega
    have heq := hB_eq a1 a2 c1 c2 ha1 ha2 hc1 hc2 (by omega) (by omega) (by omega)
    simp only [Prod.mk.injEq] at heq
    ext <;> omega

/-- **Proposition (Exact Step-1 Fiber of Twin-Spike)**:
`S₁(twinSpike B) = 3B`, so `r_{A-A}(1) = |B|`. -/
theorem twin_spike_fiber_one (B : Finset ℤ) :
    diffFiber (twinSpike B) 1 = B.image (fun b => 3 * b) := by
  ext x
  simp only [diffFiber, twinSpike, mem_filter, mem_union, mem_image]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩, ⟨c, hc, h⟩ | ⟨c, hc, h⟩⟩ <;> try omega
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨Or.inl ⟨b, hb, rfl⟩, Or.inr ⟨b, hb, rfl⟩⟩

theorem twin_spike_diff_one_card (B : Finset ℤ) :
    (diffFiber (twinSpike B) 1).card = B.card := by
  rw [twin_spike_fiber_one, card_image_of_injective]
  intro a b h; dsimp only at h; omega



/-!
## Theorem 3: Product Multi-Spike Obstruction
For `m ≥ 3`, a Sidon set `B ⊆ ℤ`, and a Sidon set `H ⊆ [0, m)` modulo `m`,
`A = mB + H` is `B₂[2]`, every pair `h₁, h₂ ∈ H` yields `mB + h₁ ⊆ S_{h₂ - h₁}(A)`,
and every triple `h₁, h₂, h₃ ∈ H` yields `mB + h₁ ⊆ S_{h₂ - h₁}(A) ∩ S_{h₃ - h₁}(A)`.
-/

/-- `H ⊆ {0, …, m-1}` is a Sidon set modulo `m` if `h₁ + h₂ ≡ h₃ + h₄ (mod m)`
forces `{h₁, h₂} = {h₃, h₄}` (expressed on ordered pairs `h₁ ≤ h₂`, `h₃ ≤ h₄`). -/
def IsSidonMod (H : Finset ℤ) (m : ℤ) : Prop :=
  (∀ h ∈ H, 0 ≤ h ∧ h < m) ∧
  ∀ h₁ h₂ h₃ h₄, h₁ ∈ H → h₂ ∈ H → h₃ ∈ H → h₄ ∈ H →
    h₁ ≤ h₂ → h₃ ≤ h₄ → (h₁ + h₂) % m = (h₃ + h₄) % m →
    (h₁ = h₃ ∧ h₂ = h₄)

/-- Unique Euclidean decomposition inside `prodSet m B H` when `H ⊆ [0, m)`. -/
lemma prodSet_decomp_unique {m b₁ h₁ b₂ h₂ : ℤ} (hm : 1 ≤ m)
    (hh₁ : 0 ≤ h₁ ∧ h₁ < m) (hh₂ : 0 ≤ h₂ ∧ h₂ < m)
    (heq : m * b₁ + h₁ = m * b₂ + h₂) : b₁ = b₂ ∧ h₁ = h₂ := by
  have hmod : h₁ = h₂ := by
    have h1 : (m * b₁ + h₁) % m = h₁ := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hh₁.1 hh₁.2]
    have h2 : (m * b₂ + h₂) % m = h₂ := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hh₂.1 hh₂.2]
    rw [← h1, ← h2, heq]
  exact ⟨by nlinarith, hmod⟩

/-- **Theorem 3(i)**: If `B` is Sidon and `H` is Sidon mod `m` (`m ≥ 1`), then
`prodSet m B H = mB + H` is a `B₂[2]` set. -/
theorem product_multi_spike_is_b22 {m : ℤ} (hm : 1 ≤ m) {B H : Finset ℤ}
    (hB : IsSidon B) (hH : IsSidonMod H m) :
    IsB22 (prodSet m B H) := by
  intro s
  have hB_eq : ∀ b₁ b₂ c₁ c₂, b₁ ∈ B → b₂ ∈ B → c₁ ∈ B → c₂ ∈ B →
      b₁ ≤ b₂ → c₁ ≤ c₂ → b₁ + b₂ = c₁ + c₂ → (b₁, b₂) = (c₁, c₂) := by
    intro b₁ b₂ c₁ c₂ hb1 hb2 hc1 hc2 hle1 hle2 hsum
    have hp1 : (b₁, b₂) ∈ sumReps B (b₁ + b₂) := by
      simp only [sumReps, mem_filter, mem_product]; exact ⟨⟨hb1, hb2⟩, hle1, trivial⟩
    have hp2 : (c₁, c₂) ∈ sumReps B (b₁ + b₂) := by
      simp only [sumReps, mem_filter, mem_product]; exact ⟨⟨hc1, hc2⟩, hle2, hsum.symm⟩
    exact card_le_one.mp (hB (b₁ + b₂)) (b₁, b₂) hp1 (c₁, c₂) hp2
  have hmem : ∀ x ∈ prodSet m B H, ∃ b ∈ B, ∃ h ∈ H, x = m * b + h := by
    intro x hx
    simp only [prodSet, mem_image, mem_product] at hx
    rcases hx with ⟨⟨b, h⟩, ⟨hb, hh⟩, rfl⟩
    exact ⟨b, hb, h, hh, rfl⟩
  -- For fixed `p ∈ sumReps (prodSet m B H) s` with components `m*b₁+h₁` and `m*b₂+h₂`,
  -- any other representation `q` must use one of the 4 pairings of `{b₁, b₂}` and `{h₁, h₂}`.
  have hmatch : ∀ (b₁ b₂ h₁ h₂ : ℤ),
      b₁ ∈ B → b₂ ∈ B → h₁ ∈ H → h₂ ∈ H →
      m * b₁ + h₁ + (m * b₂ + h₂) = s →
      ∀ q ∈ sumReps (prodSet m B H) s,
        (q.1 = m * b₁ + h₁ ∧ q.2 = m * b₂ + h₂) ∨
        (q.1 = m * b₁ + h₂ ∧ q.2 = m * b₂ + h₁) ∨
        (q.1 = m * b₂ + h₁ ∧ q.2 = m * b₁ + h₂) ∨
        (q.1 = m * b₂ + h₂ ∧ q.2 = m * b₁ + h₁) := by
    intro b₁ b₂ h₁ h₂ hb₁ hb₂ hh₁ hh₂ hs_p q hq
    simp only [sumReps, mem_filter, mem_product] at hq
    obtain ⟨c₁, hc₁, g₁, hg₁, hq1⟩ := hmem q.1 hq.1.1
    obtain ⟨c₂, hc₂, g₂, hg₂, hq2⟩ := hmem q.2 hq.1.2
    have hs_eq : m * (b₁ + b₂) + (h₁ + h₂) = m * (c₁ + c₂) + (g₁ + g₂) := by linarith
    have hmod_eq : (h₁ + h₂) % m = (g₁ + g₂) % m := by
      have : (m * (b₁ + b₂) + (h₁ + h₂)) % m = (m * (c₁ + c₂) + (g₁ + g₂)) % m := by
        rw [hs_eq]
      simpa [Int.mul_add_emod_self_left] using this
    have hH_sort : min h₁ h₂ = min g₁ g₂ ∧ max h₁ h₂ = max g₁ g₂ :=
      hH.2 (min h₁ h₂) (max h₁ h₂) (min g₁ g₂) (max g₁ g₂)
        (by rcases min_cases h₁ h₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hh₁, hh₂])
        (by rcases max_cases h₁ h₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hh₁, hh₂])
        (by rcases min_cases g₁ g₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hg₁, hg₂])
        (by rcases max_cases g₁ g₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hg₁, hg₂])
        min_le_max min_le_max (by
          rw [min_add_max h₁ h₂, min_add_max g₁ g₂]; exact hmod_eq)
    have hsum_h : h₁ + h₂ = g₁ + g₂ := by
      rw [← min_add_max h₁ h₂, ← min_add_max g₁ g₂, hH_sort.1, hH_sort.2]
    have hsum_b : b₁ + b₂ = c₁ + c₂ := by nlinarith
    have hB_sort := hB_eq (min b₁ b₂) (max b₁ b₂) (min c₁ c₂) (max c₁ c₂)
      (by rcases min_cases b₁ b₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hb₁, hb₂])
      (by rcases max_cases b₁ b₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hb₁, hb₂])
      (by rcases min_cases c₁ c₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hc₁, hc₂])
      (by rcases max_cases c₁ c₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hc₁, hc₂])
      min_le_max min_le_max (by
        rw [min_add_max b₁ b₂, min_add_max c₁ c₂]; exact hsum_b)
    simp only [Prod.mk.injEq] at hB_sort
    have hb_cases : (c₁ = b₁ ∧ c₂ = b₂) ∨ (c₁ = b₂ ∧ c₂ = b₁) := by omega
    have hh_cases : (g₁ = h₁ ∧ g₂ = h₂) ∨ (g₁ = h₂ ∧ g₂ = h₁) := by omega
    rcases hb_cases with ⟨hc1e, hc2e⟩ | ⟨hc1e, hc2e⟩ <;>
    rcases hh_cases with ⟨hg1e, hg2e⟩ | ⟨hg1e, hg2e⟩
    · exact Or.inl ⟨by rw [hq1, hc1e, hg1e], by rw [hq2, hc2e, hg2e]⟩
    · exact Or.inr (Or.inl ⟨by rw [hq1, hc1e, hg1e], by rw [hq2, hc2e, hg2e]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hq1, hc1e, hg1e], by rw [hq2, hc2e, hg2e]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [hq1, hc1e, hg1e], by rw [hq2, hc2e, hg2e]⟩))
  -- Under `q.1 ≤ q.2`, the 4 pairings collapse to the sorted pair of elements
  -- `{min x y, max x y}` from either `{m*b₁+h₁, m*b₂+h₂}` or `{m*b₁+h₂, m*b₂+h₁}`.
  by_contra hgt
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ :=
    two_lt_card.mp (by omega : 2 < (sumReps (prodSet m B H) s).card)
  have hp' := hp; have hq' := hq; have hr' := hr
  simp only [sumReps, mem_filter, mem_product] at hp' hq' hr'
  obtain ⟨b₁, hb₁, h₁, hh₁, hp1⟩ := hmem p.1 hp'.1.1
  obtain ⟨b₂, hb₂, h₂, hh₂, hp2⟩ := hmem p.2 hp'.1.2
  have hs_p : m * b₁ + h₁ + (m * b₂ + h₂) = s := by linarith [hp'.2.2]
  have hcollapse : ∀ z ∈ sumReps (prodSet m B H) s,
      z = (min (m * b₁ + h₁) (m * b₂ + h₂), max (m * b₁ + h₁) (m * b₂ + h₂)) ∨
      z = (min (m * b₁ + h₂) (m * b₂ + h₁), max (m * b₁ + h₂) (m * b₂ + h₁)) := by
    intro z hz
    have hz' := hz; simp only [sumReps, mem_filter, mem_product] at hz'
    have hle : z.1 ≤ z.2 := hz'.2.1
    rcases hmatch b₁ b₂ h₁ h₂ hb₁ hb₂ hh₁ hh₂ hs_p z hz with ⟨h1z, h2z⟩ | ⟨h1z, h2z⟩ | ⟨h1z, h2z⟩ | ⟨h1z, h2z⟩
    · left; rw [h1z, h2z] at hle; exact Prod.ext (by rw [h1z, min_eq_left hle]) (by rw [h2z, max_eq_right hle])
    · right; rw [h1z, h2z] at hle; exact Prod.ext (by rw [h1z, min_eq_left hle]) (by rw [h2z, max_eq_right hle])
    · right; rw [h1z, h2z] at hle; exact Prod.ext (by rw [h1z, min_eq_right hle]) (by rw [h2z, max_eq_left hle])
    · left; rw [h1z, h2z] at hle; exact Prod.ext (by rw [h1z, min_eq_right hle]) (by rw [h2z, max_eq_left hle])
  rcases hcollapse p hp with hpC | hpC <;>
  rcases hcollapse q hq with hqC | hqC <;>
  rcases hcollapse r hr with hrC | hrC
  · exact hpq (hpC.trans hqC.symm)
  · exact hpq (hpC.trans hqC.symm)
  · exact hpr (hpC.trans hrC.symm)
  · exact hqr (hqC.trans hrC.symm)
  · exact hqr (hqC.trans hrC.symm)
  · exact hpr (hpC.trans hrC.symm)
  · exact hpq (hpC.trans hqC.symm)
  · exact hpq (hpC.trans hqC.symm)

/-- **Theorem 3(ii)**: For any `h₁, h₂ ∈ H`,
`mB + h₁ ⊆ diffFiber (prodSet m B H) (h₂ - h₁)`. -/
theorem product_multi_spike_fiber_subset {m : ℤ} {B H : Finset ℤ}
    {h₁ h₂ : ℤ} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    B.image (fun b => m * b + h₁) ⊆ diffFiber (prodSet m B H) (h₂ - h₁) := by
  intro x hx
  simp only [mem_image] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  unfold diffFiber prodSet
  rw [mem_filter]
  exact ⟨mem_image.mpr ⟨(b, h₁), mem_product.mpr ⟨hb, hh₁⟩, rfl⟩,
         mem_image.mpr ⟨(b, h₂), mem_product.mpr ⟨hb, hh₂⟩, by ring⟩⟩

/-- **Theorem 3(iii)**: For any triple `h₁, h₂, h₃ ∈ H`,
`mB + h₁ ⊆ S_{h₂ - h₁}(mB + H) ∩ S_{h₃ - h₁}(mB + H)`. -/
theorem product_multi_spike_overlap_subset {m : ℤ} {B H : Finset ℤ}
    {h₁ h₂ h₃ : ℤ} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (hh₃ : h₃ ∈ H) :
    B.image (fun b => m * b + h₁) ⊆
      diffFiber (prodSet m B H) (h₂ - h₁) ∩ diffFiber (prodSet m B H) (h₃ - h₁) :=
  subset_inter
    (product_multi_spike_fiber_subset hh₁ hh₂)
    (product_multi_spike_fiber_subset hh₁ hh₃)

/-!
## Theorem 4: Sharp Heavy-Difference Saturation Bound
From Theorem 1 (`rectPairs A = 2 * U₂ + D₂`) and the unordered-pair count
`U₁ + 2 * U₂ + 2 * D₂ = k * (k + 1) / 2`, we obtain
`2 * (rectPairs A).card ≤ k * (k + 1)` (equivalently `∑_{d ≥ 1} C(r_d, 2) ≤ C(k+1, 2)`).
-/

/-- **Theorem 4 (Sharp Pair-Count Bound on `rectPairs`)**:
For any finite `B₂[2]` set `A ⊆ ℤ` of size `k = A.card`,
`2 * (rectPairs A).card ≤ k * (k + 1)`. -/
theorem rect_pairs_two_mul_le_k_mul_succ {A : Finset ℤ} (hA : IsB22 A) :
    2 * (rectPairs A).card ≤ A.card * (A.card + 1) := by
  have h1 := rect_diff_identity hA
  let allReps : Finset (ℤ × ℤ) := (A ×ˢ A).filter fun p => p.1 ≤ p.2
  have hall_card : 2 * allReps.card = A.card * (A.card + 1) := by
    have hswap : allReps.card + (allReps.filter fun p => p.1 < p.2).card = (A ×ˢ A).card := by
      let gtReps : Finset (ℤ × ℤ) := (A ×ˢ A).filter fun p => p.2 < p.1
      have hdisj : Disjoint allReps gtReps := by
        rw [disjoint_left]; intro p h1 h2
        simp only [allReps, gtReps, mem_filter] at h1 h2; omega
      have hunion : allReps ∪ gtReps = A ×ˢ A := by
        ext p; simp only [allReps, gtReps, mem_union, mem_filter, mem_product]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt p.1 p.2 with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      have hcard_eq : gtReps.card = (allReps.filter fun p => p.1 < p.2).card := by
        refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [gtReps, allReps, mem_filter, mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.2, hp.1.1⟩, le_of_lt hp.2⟩, hp.2⟩
        · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
        · intro q hq; simp only [allReps, mem_filter, mem_product] at hq
          exact ⟨(q.2, q.1), by simp only [gtReps, mem_filter, mem_product]; exact ⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.2⟩, rfl⟩
      rw [← hcard_eq, ← card_union_of_disjoint hdisj, hunion]
    have hdiag : (allReps.filter fun p => p.1 < p.2).card + A.card = allReps.card := by
      let eqReps : Finset (ℤ × ℤ) := allReps.filter fun p => p.1 = p.2
      have hdisj : Disjoint (allReps.filter fun p => p.1 < p.2) eqReps := by
        rw [disjoint_left]; intro p h1 h2
        simp only [eqReps, mem_filter] at h1 h2; omega
      have hunion : (allReps.filter fun p => p.1 < p.2) ∪ eqReps = allReps := by
        ext p; simp only [eqReps, mem_union, mem_filter, allReps, mem_product]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases lt_or_eq_of_le h.2 with hlt | heq
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, heq⟩
      have heq_card : eqReps.card = A.card := by
        refine card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; simp only [eqReps, allReps, mem_filter, mem_product] at hp; exact hp.1.1.1
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [eqReps, allReps, mem_filter, mem_product] at hp₁ hp₂
          ext <;> omega
        · intro a ha
          exact ⟨(a, a), by simp only [eqReps, allReps, mem_filter, mem_product]; exact ⟨⟨⟨ha, ha⟩, le_rfl⟩, trivial⟩, rfl⟩
      rw [← heq_card, ← card_union_of_disjoint hdisj, hunion]
    rw [card_product] at hswap
    nlinarith [hswap, hdiag]
  have hsum_le : 2 * ((U2Sums A).card + (D2Sums A).card) ≤ allReps.card := by
    have hdisj : Disjoint (U2Sums A) (D2Sums A) := by
      rw [disjoint_left]; intro s hu hd
      simp only [U2Sums, D2Sums, mem_filter] at hu hd
      obtain ⟨a, ha, heq⟩ := hd.2.2; exact hu.2.2 a ha heq
    have hsub : (U2Sums A ∪ D2Sums A).biUnion (sumReps A) ⊆ allReps := by
      intro p hp
      simp only [mem_biUnion, sumReps, allReps, mem_filter, mem_product] at hp ⊢
      obtain ⟨_, _, hp1, hp2, _⟩ := hp
      exact ⟨hp1, hp2⟩
    have hbi_card : ((U2Sums A ∪ D2Sums A).biUnion (sumReps A)).card =
        2 * ((U2Sums A).card + (D2Sums A).card) := by
      rw [card_biUnion]
      · rw [sum_congr rfl (fun s hs => by
          simp only [mem_union, U2Sums, D2Sums, mem_filter] at hs
          rcases hs with h | h <;> exact h.2.1)]
        rw [sum_const, card_union_of_disjoint hdisj, smul_eq_mul, mul_comm]
      · intro s₁ _ s₂ _ hne
        simp only [Function.onFun, disjoint_left]; intro p h1 h2
        simp only [sumReps, mem_filter] at h1 h2
        exact hne (h1.2.2.symm.trans h2.2.2)
    rw [← hbi_card]
    exact card_le_card hsub
  omega

/-- **Theorem 4 (Sharp Heavy-Difference Cardinality Bound)**:
For any threshold `T : ℕ` and any finite `D : Finset ℤ` of distinct differences
`d ≥ 1` with `T ≤ (diffFiber A d).card`,
`D.card * (T * (T - 1)) ≤ A.card * (A.card + 1)`. -/
theorem heavy_diff_card_bound {A D : Finset ℤ} (hA : IsB22 A) {T : ℕ}
    (hD_pos : ∀ d ∈ D, 1 ≤ d)
    (hD_heavy : ∀ d ∈ D, T ≤ (diffFiber A d).card) :
    D.card * (T * (T - 1)) ≤ A.card * (A.card + 1) := by
  have hrect := rect_pairs_two_mul_le_k_mul_succ hA
  let fibPairs : ℤ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun d =>
    ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 < p.2).image
      fun p => ((p.1, p.1 + d), (p.2, p.2 + d))
  have hsub : D.biUnion fibPairs ⊆ rectPairs A := by
    intro q hq
    simp only [mem_biUnion, fibPairs, mem_image, mem_filter, mem_product, diffFiber] at hq
    obtain ⟨d, hd, ⟨x₁, x₂⟩, ⟨⟨⟨hx1, hx1d⟩, ⟨hx2, hx2d⟩⟩, hlt⟩, rfl⟩ := hq
    have hdp := hD_pos d hd
    simp only [rectPairs, mem_filter, mem_product]
    exact ⟨⟨⟨hx1, hx1d⟩, ⟨hx2, hx2d⟩⟩, hlt, by omega, by omega⟩
  have hdisj : (D : Set ℤ).PairwiseDisjoint fibPairs := by
    intro d₁ _ d₂ _ hne
    simp only [Function.onFun, disjoint_left]; intro q h1 h2
    simp only [fibPairs, mem_image, mem_filter, mem_product] at h1 h2
    obtain ⟨⟨x₁, x₂⟩, _, rfl⟩ := h1
    obtain ⟨⟨y₁, y₂⟩, _, heq⟩ := h2
    simp only [Prod.mk.injEq] at heq
    exact hne (by omega)
  have hfib_card : ∀ d ∈ D, T * (T - 1) ≤ 2 * (fibPairs d).card := by
    intro d hd
    have hsz : T ≤ (diffFiber A d).card := hD_heavy d hd
    have hinj : (fibPairs d).card =
        ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 < p.2).card := by
      apply card_image_of_injective
      intro p₁ p₂ h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    rw [hinj]
    have h2 : 2 * ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 < p.2).card =
        (diffFiber A d).card * ((diffFiber A d).card - 1) := by
      have hne_card : ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 ≠ p.2).card =
          (diffFiber A d).card * ((diffFiber A d).card - 1) := by
        have hdiag : ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 = p.2).card =
            (diffFiber A d).card := by
          refine card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp; simp only [mem_filter, mem_product] at hp; exact hp.1.1
          · intro p₁ hp₁ p₂ hp₂ h; simp only [mem_filter] at hp₁ hp₂; ext <;> omega
          · intro a ha; exact ⟨(a, a), by simp only [mem_filter, mem_product]; exact ⟨⟨ha, ha⟩, trivial⟩, rfl⟩
        have htot : ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 ≠ p.2).card +
            ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 = p.2).card =
            (diffFiber A d ×ˢ diffFiber A d).card := by
          rw [← card_union_of_disjoint]
          · congr 1; ext p; simp only [mem_union, mem_filter]; tauto
          · rw [disjoint_left]; intro p h1 h2; simp only [mem_filter] at h1 h2; exact h1.2 h2.2
        rw [hdiag, card_product] at htot
        have : (diffFiber A d).card * ((diffFiber A d).card - 1) + (diffFiber A d).card =
            (diffFiber A d).card * (diffFiber A d).card := by
          cases (diffFiber A d).card with
          | zero => simp
          | succ n => simp [Nat.mul_succ]
        omega
      have hsplit : ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 < p.2).card +
          ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.2 < p.1).card =
          ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 ≠ p.2).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext p; simp only [mem_union, mem_filter, mem_product]
          constructor
          · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩)
            · exact ⟨h, ne_of_lt hlt⟩
            · exact ⟨h, ne_of_gt hgt⟩
          · intro ⟨h, hne⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, hgt⟩
        · rw [disjoint_left]; intro p h1 h2; simp only [mem_filter] at h1 h2; omega
      have hsym : ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.2 < p.1).card =
          ((diffFiber A d ×ˢ diffFiber A d).filter fun p => p.1 < p.2).card := by
        refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
        · intro q hq; simp only [mem_filter, mem_product] at hq
          exact ⟨(q.2, q.1), by simp only [mem_filter, mem_product]; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
      omega
    rw [h2]
    exact Nat.mul_le_mul hsz (Nat.sub_le_sub_right hsz 1)
  have hsum : ∑ d ∈ D, T * (T - 1) ≤ 2 * (rectPairs A).card := by
    calc ∑ d ∈ D, T * (T - 1)
          ≤ ∑ d ∈ D, 2 * (fibPairs d).card := sum_le_sum hfib_card
        _ = 2 * ∑ d ∈ D, (fibPairs d).card := by rw [← mul_sum]
        _ = 2 * (D.biUnion fibPairs).card := by rw [card_biUnion hdisj]
        _ ≤ 2 * (rectPairs A).card := Nat.mul_le_mul_left 2 (card_le_card hsub)
  rw [sum_const, smul_eq_mul] at hsum
  exact le_trans hsum hrect


/-- Natural-number form of the one-deletion Sidon fiber theorem.
The Nat-to-Int bridge in Defs lets us reuse the integer proof without
changing the representation-count argument. -/
theorem nat_fiber_sidon_after_delete {A : Finset ℕ}
    (hA : Erdos158.N.Unordered.IsB22 A) (d : ℕ) (hd : 1 ≤ d) :
    ∃ x : ℕ,
      Erdos158.N.Unordered.IsSidon
        ((Erdos158.N.fiber A d).erase x) ∧
      (Erdos158.N.fiber A d).card
        ≤ ((Erdos158.N.fiber A d).erase x).card + 1 := by
  let AZ : Finset ℤ := Erdos158.N.Unordered.toIntFinset A
  have hAZ : Erdos158.Z.IsB22 AZ := by
    simpa [AZ] using Erdos158.N.Unordered.isB22_toIntFinset hA
  by_cases h4 : ∃ a : ℕ,
      a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ a + 3 * d ∈ A
  · rcases h4 with ⟨a, ha0, ha1, ha2, ha3⟩
    have hZ := one_deletion_sidon_fiber hAZ (by exact_mod_cast hd)
      (show (a : ℤ) ∈ AZ from Finset.mem_image.mpr ⟨a, ha0, rfl⟩)
      (show (a : ℤ) + (d : ℤ) ∈ AZ from
        Finset.mem_image.mpr ⟨a + d, ha1, by simp⟩)
      (show (a : ℤ) + 2 * (d : ℤ) ∈ AZ from
        Finset.mem_image.mpr ⟨a + 2 * d, ha2, by simp⟩)
      (show (a : ℤ) + 3 * (d : ℤ) ∈ AZ from
        Finset.mem_image.mpr ⟨a + 3 * d, ha3, by simp⟩)
    have hSidonZ :
        Erdos158.Z.IsSidon
          (Erdos158.N.Unordered.toIntFinset
            ((Erdos158.N.fiber A d).erase (a + d))) := by
      rw [Erdos158.N.Unordered.toIntFinset_erase,
        Erdos158.N.Unordered.toIntFinset_fiber]
      simpa [AZ, diffFiber] using hZ.1
    have hmem : a + d ∈ Erdos158.N.fiber A d := by
      simp only [Erdos158.N.fiber, Finset.mem_filter]
      refine ⟨ha1, ?_⟩
      have heq : (a + d) + d = a + 2 * d := by omega
      simpa [heq] using ha2
    refine ⟨a + d,
      Erdos158.N.Unordered.isSidon_of_toIntFinset hSidonZ, ?_⟩
    have hcard := Finset.card_erase_add_one hmem
    omega
  · have hno4Z : ∀ z : ℤ,
        ¬ (z ∈ AZ ∧ z + (d : ℤ) ∈ AZ ∧
          z + 2 * (d : ℤ) ∈ AZ ∧ z + 3 * (d : ℤ) ∈ AZ) := by
      intro z hz
      rcases Finset.mem_image.mp hz.1 with ⟨a, ha, haz⟩
      have h1 : a + d ∈ A := by
        rcases Finset.mem_image.mp hz.2.1 with ⟨b, hb, hbz⟩
        have hba : b = a + d := by
          have hcast : (b : ℤ) = ((a + d : ℕ) : ℤ) := by
            calc
              (b : ℤ) = z + (d : ℤ) := hbz
              _ = (a : ℤ) + (d : ℤ) := by rw [← haz]
              _ = ((a + d : ℕ) : ℤ) := by simp
          exact_mod_cast hcast
        simpa [hba] using hb
      have h2 : a + 2 * d ∈ A := by
        rcases Finset.mem_image.mp hz.2.2.1 with ⟨b, hb, hbz⟩
        have hba : b = a + 2 * d := by
          have hcast : (b : ℤ) = ((a + 2 * d : ℕ) : ℤ) := by
            calc
              (b : ℤ) = z + 2 * (d : ℤ) := hbz
              _ = (a : ℤ) + 2 * (d : ℤ) := by rw [← haz]
              _ = ((a + 2 * d : ℕ) : ℤ) := by simp
          exact_mod_cast hcast
        simpa [hba] using hb
      have h3 : a + 3 * d ∈ A := by
        rcases Finset.mem_image.mp hz.2.2.2 with ⟨b, hb, hbz⟩
        have hba : b = a + 3 * d := by
          have hcast : (b : ℤ) = ((a + 3 * d : ℕ) : ℤ) := by
            calc
              (b : ℤ) = z + 3 * (d : ℤ) := hbz
              _ = (a : ℤ) + 3 * (d : ℤ) := by rw [← haz]
              _ = ((a + 3 * d : ℕ) : ℤ) := by simp
          exact_mod_cast hcast
        simpa [hba] using hb
      exact h4 ⟨a, ha, h1, h2, h3⟩
    have hZsidon := sidon_fiber_of_no_4ap hAZ (by exact_mod_cast hd) hno4Z
    have hSidonZ :
        Erdos158.Z.IsSidon
          (Erdos158.N.Unordered.toIntFinset
            (Erdos158.N.fiber A d)) := by
      rw [Erdos158.N.Unordered.toIntFinset_fiber]
      simpa [AZ, diffFiber] using hZsidon
    have hNatSidon :=
      Erdos158.N.Unordered.isSidon_of_toIntFinset hSidonZ
    have hEraseSidon :
        Erdos158.N.Unordered.IsSidon
          ((Erdos158.N.fiber A d).erase 0) := by
      intro n
      have hsub :
          Erdos158.N.unorderedSumReps
              ((Erdos158.N.fiber A d).erase 0) n
            ⊆ Erdos158.N.unorderedSumReps
              (Erdos158.N.fiber A d) n := by
        intro p hp
        simp only [Erdos158.N.unorderedSumReps, Finset.mem_filter,
          Finset.mem_product] at hp ⊢
        exact ⟨⟨(Finset.mem_erase.mp hp.1.1).2,
          (Finset.mem_erase.mp hp.1.2).2⟩, hp.2.1, hp.2.2⟩
      exact (Finset.card_le_card hsub).trans (hNatSidon n)
    refine ⟨0, hEraseSidon, ?_⟩
    by_cases h0 : 0 ∈ Erdos158.N.fiber A d
    · have hcard := Finset.card_erase_add_one h0
      omega
    · have hErase :
          (Erdos158.N.fiber A d).erase 0 = Erdos158.N.fiber A d := by
        ext x
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨_, hx⟩
          exact hx
        · intro hx
          refine ⟨?_, hx⟩
          intro hEq
          subst x
          exact h0 hx
      rw [hErase]
      omega

end Erdos158Fibers
