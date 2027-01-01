import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.Chebyshev
/-
Copyright (c) 2026 Isaac (iso-h). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Erdős Problem #158 — Shared Core Definitions (`Defs.lean`)

Provides the common, verified definitions shared across:
- `Erdos158Fibers.lean`      (`Finset ℤ` via `open Erdos158.Z`)
- `Erdos158Extensions.lean`  (`Finset ℤ` via `open Erdos158.Z`)
- `Erdos158BandsAndL4.lean`  (`Finset ℕ` via `open Erdos158.N`)
- `Erdos158Duality.lean`     (`Finset ℕ` via `open Erdos158.N`)

The `ℤ` and `ℕ` formulations are intentionally placed in separate
sub-namespaces (`Erdos158.Z` and `Erdos158.N`) because they use distinct
underlying types and distinct representation predicates (unordered `sumReps`
with `a ≤ b` on `ℤ` vs. ordered `sumCount` on `ℕ`). No theorem statements
are altered or coerced.

Status: Drafted for `leanprover/lean4:v4.38.0-rc2` + Mathlib `v4.38.0-rc2`
(zero `sorry`s; awaiting batched CI verification).
-/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

open Finset

namespace Erdos158

/-! ### 1. Domain-Independent Combinatorial Helpers -/

/-- Cleared-denominator binomial identity `2 * C(k, 2) = k * (k - 1)` in `ℕ`. -/
lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  have hc := Nat.choose_two_right k
  cases k with
  | zero => simp
  | succ m =>
    have hc' : (m + 1).choose 2 = (m + 1) * m / 2 := by simpa using hc
    have heven : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
    rw [hc', Nat.mul_div_cancel' heven, Nat.add_sub_cancel]

/-- Elementary AM-GM inequality `2 * a * b ≤ a^2 + b^2` in `ℕ`. -/
lemma two_mul_le_sq_add_sq (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 2 * a * (a + k) + k ^ 2 = a ^ 2 + (a + k) ^ 2 := by ring
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 2 * (b + k) * b + k ^ 2 = (b + k) ^ 2 + b ^ 2 := by ring
    omega

/-- Uniqueness of Euclidean quotient and remainder (`M * a + r₁ = M * b + r₂` with `r₁, r₂ < M`). -/
lemma mul_add_eq_mul_add_iff {M a b r₁ r₂ : ℕ}
    (h1 : r₁ < M) (h2 : r₂ < M) (heq : M * a + r₁ = M * b + r₂) :
    a = b ∧ r₁ = r₂ := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq0 | hgt
    · have hle : M * (a + 1) ≤ M * b := Nat.mul_le_mul_left M hlt
      have hmul : M * (a + 1) = M * a + M := by ring
      omega
    · exact heq0
    · have hle : M * (b + 1) ≤ M * a := Nat.mul_le_mul_left M hgt
      have hmul : M * (b + 1) = M * b + M := by ring
      omega
  subst hab
  exact ⟨rfl, by omega⟩

/-! ### 2. Shared `ℤ` Definitions (`Erdos158Fibers`, `Erdos158Extensions`) -/

namespace Z

/-- An unordered-pair representation `(a, b)` of `n` in `A` with `a ≤ b`. -/
def sumReps (A : Finset ℤ) (n : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = n

/-- `A` is a `B₂[g]` set if every integer has at most `g` representations `a + b = n`
with `a, b ∈ A` and `a ≤ b`. -/
def IsB2g (A : Finset ℤ) (g : ℕ) : Prop :=
  ∀ n : ℤ, (sumReps A n).card ≤ g

/-- `A` is a `B₂[2]` set. -/
def IsB22 (A : Finset ℤ) : Prop := IsB2g A 2

/-- `A` is a strict Sidon (`B₂[1]`) set.
Definitionally equal to `∀ s : ℤ, (sumReps A s).card ≤ 1`. -/
def IsSidon (A : Finset ℤ) : Prop := IsB2g A 1

/-- Product set `mB + H = {m * b + h | b ∈ B, h ∈ H}`. -/
def prodSet (m : ℤ) (B H : Finset ℤ) : Finset ℤ :=
  (B ×ˢ H).image fun p => m * p.1 + p.2

end Z

/-! ### 3. Shared `ℕ` Definitions (`Erdos158BandsAndL4`, `Erdos158Duality`) -/

namespace N

/-- Number of ordered pairs `(a, b) ∈ A × A` with `b = a + d`. -/
def diffCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.2 = p.1 + d)).card

/-- Number of ordered pairs `(a, b) ∈ A × A` with `a + b = n`. -/
def sumCount (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card

/-- Diagonal sums `{2 * a : a ∈ A}`. -/
def diagSums (A : Finset ℕ) : Finset ℕ :=
  A.image (fun a => 2 * a)

/-- Finite `B₂[2]` predicate in ordered representation form:
every diagonal sum `2a` (`a ∈ A`) has at most 3 ordered representations,
and every non-diagonal sum has at most 4 ordered representations. -/
def IsB22 (A : Finset ℕ) : Prop :=
  (∀ n ∈ diagSums A, sumCount A n ≤ 3) ∧
  (∀ n ∉ diagSums A, sumCount A n ≤ 4)

/-- Finite Sidon (`B₂[1]`) predicate. -/
def IsSidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Unordered-pair representations `(a, b) ∈ A × A` of `s` with `a ≤ b`. -/
def unorderedSumReps (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)

/-- Difference fiber `S_d(A) = {a ∈ A : a + d ∈ A}`. -/
def fiber (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter (fun a => a + d ∈ A)

/-- Ordered cross-sum representations `(a, b) ∈ A × B` with `a + b = s`. -/
def crossSumReps (A B : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter (fun p => p.1 + p.2 = s)

/-- Cross-sum `A + B` has at most `2` ordered representations at every sum `s`. -/
def CrossB22 (A B : Finset ℕ) : Prop :=
  ∀ s : ℕ, (crossSumReps A B s).card ≤ 2

/-- Strict ordered pairs `(a, b) ∈ A × A` with `a < b`. -/
def strictPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 < p.2)

/-- Positive difference set `(A - A)⁺ = {b - a : a < b ∈ A}`. -/
def posDiffs (A : Finset ℕ) : Finset ℕ :=
  (strictPairs A).image (fun p => p.2 - p.1)

/-- Product set `mB + H = {m * b + h : b ∈ B, h ∈ H}`. -/
def prodSet (m : ℕ) (B H : Finset ℕ) : Finset ℕ :=
  (B ×ˢ H).image (fun p => m * p.1 + p.2)

namespace Unordered

/-- `A` is a `B₂[2]` set (unordered representation form). -/
def IsB22 (A : Finset ℕ) : Prop :=
  ∀ s : ℕ, (unorderedSumReps A s).card ≤ 2

/-- `A` is a Sidon (`B₂[1]`) set (unordered representation form). -/
def IsSidon (A : Finset ℕ) : Prop :=
  ∀ s : ℕ, (unorderedSumReps A s).card ≤ 1

/-- Difference multiplicity `r_{A-A}(d) = |S_d(A)|` via `fiber`. -/
def diffCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  (fiber A d).card

/-- A finite nonnegative-integer set viewed inside the integers. -/
def toIntFinset (A : Finset ℕ) : Finset ℤ :=
  Finset.image (fun a : ℕ => (a : ℤ)) A

/-- The unordered B₂[2] property is preserved by the canonical embedding
of a finite natural-number set into the integers. -/
theorem isB22_toIntFinset {A : Finset ℕ}
    (hA : Unordered.IsB22 A) :
    Z.IsB22 (toIntFinset A) := by
  intro s
  by_cases hs : 0 ≤ s
  · let n : ℕ := s.toNat
    have hs_cast : (n : ℤ) = s := Int.toNat_of_nonneg hs
    have hle :
        (Z.sumReps (toIntFinset A) s).card
          ≤ (unorderedSumReps A n).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ =>
        (p.1.toNat, p.2.toNat))
      · intro p hp
        simp only [Finset.mem_coe, Z.sumReps, toIntFinset, Finset.mem_filter,
          Finset.mem_product, Finset.mem_image] at hp
        rcases hp.1.1 with ⟨a, ha, hpa⟩
        rcases hp.1.2 with ⟨b, hb, hpb⟩
        have hp' := hp
        rw [← hpa, ← hpb] at hp'
        have hsum : ((a + b : ℕ) : ℤ) = (n : ℤ) := by
          calc
            ((a + b : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) := by simp
            _ = s := hp'.2.2
            _ = (n : ℤ) := hs_cast.symm
        have hleNat : a ≤ b := by exact_mod_cast hp'.2.1
        have hsumNat : a + b = n := by exact_mod_cast hsum
        have hmem : (a, b) ∈ unorderedSumReps A n := by
          simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨ha, hb⟩, hleNat, hsumNat⟩
        change (p.1.toNat, p.2.toNat) ∈ unorderedSumReps A n
        simpa [← hpa, ← hpb] using hmem
      · intro p hp q hq heq
        rcases p with ⟨x, y⟩
        rcases q with ⟨u, v⟩
        simp only [Finset.mem_coe, Z.sumReps, toIntFinset, Finset.mem_filter,
          Finset.mem_product, Finset.mem_image] at hp hq
        rcases hp.1.1 with ⟨a, ha, hpa⟩
        rcases hp.1.2 with ⟨b, hb, hpb⟩
        rcases hq.1.1 with ⟨c, hc, hqc⟩
        rcases hq.1.2 with ⟨d, hd, hqd⟩
        have heqNat : (a, b) = (c, d) := by
          simpa [← hpa, ← hpb, ← hqc, ← hqd] using heq
        rcases heqNat with ⟨rfl, rfl⟩
        apply Prod.ext
        · exact hpa.symm.trans hqc
        · exact hpb.symm.trans hqd
    exact hle.trans (hA n)
  · have hne : ¬ (Z.sumReps (toIntFinset A) s).Nonempty := by
      rintro ⟨p, hp⟩
      simp only [Finset.mem_coe, Z.sumReps, toIntFinset, Finset.mem_filter,
        Finset.mem_product, Finset.mem_image] at hp
      rcases hp.1.1 with ⟨a, ha, hpa⟩
      rcases hp.1.2 with ⟨b, hb, hpb⟩
      have hp' := hp
      rw [← hpa, ← hpb] at hp'
      omega
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    simp


/-- Sidonicity also transfers from the integer image back to naturals. -/
theorem isSidon_of_toIntFinset {A : Finset ℕ}
    (hS : Z.IsSidon (toIntFinset A)) : Unordered.IsSidon A := by
  intro n
  have hle :
      (unorderedSumReps A n).card
        ≤ (Z.sumReps (toIntFinset A) (n : ℤ)).card := by
    apply Finset.card_le_card_of_injOn
      (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))
    · intro p hp
      simp only [Finset.mem_coe, unorderedSumReps, Finset.mem_filter,
        Finset.mem_product] at hp
      simp only [Finset.mem_coe, Z.sumReps, toIntFinset,
        Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_image.mpr ⟨p.1, hp.1.1, rfl⟩,
        Finset.mem_image.mpr ⟨p.2, hp.1.2, rfl⟩⟩, ?_, ?_⟩
      · exact_mod_cast hp.2.1
      · exact_mod_cast hp.2.2
    · intro p hp q hq heq
      apply Prod.ext
      · have hfst : (p.1 : ℤ) = (q.1 : ℤ) := by
          simpa using congrArg Prod.fst heq
        exact_mod_cast hfst
      · have hsnd : (p.2 : ℤ) = (q.2 : ℤ) := by
          simpa using congrArg Prod.snd heq
        exact_mod_cast hsnd
  exact hle.trans (hS (n : ℤ))

/-- Erasing one natural number commutes with the embedding into integers. -/
theorem toIntFinset_erase (A : Finset ℕ) (a : ℕ) :
    toIntFinset (A.erase a) = (toIntFinset A).erase (a : ℤ) := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨b, hb, hbz⟩
    rcases Finset.mem_erase.mp hb with ⟨hba, hbA⟩
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_image.mpr ⟨b, hbA, hbz⟩⟩
    intro hza
    have hEq : b = a := by exact_mod_cast hbz.trans hza
    exact hba hEq
  · intro hz
    rcases Finset.mem_erase.mp hz with ⟨hza, hzA⟩
    rcases Finset.mem_image.mp hzA with ⟨b, hb, hbz⟩
    have hba : b ≠ a := by
      intro hEq
      apply hza
      simpa [hEq] using hbz.symm
    exact Finset.mem_image.mpr
      ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, hbz⟩

/-- The natural difference fiber embeds exactly as the corresponding
integer difference fiber. -/
theorem toIntFinset_fiber (A : Finset ℕ) (d : ℕ) :
    toIntFinset (Erdos158.N.fiber A d) =
      (toIntFinset A).filter (fun z => z + (d : ℤ) ∈ toIntFinset A) := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, haz⟩
    have ha' : a ∈ A ∧ a + d ∈ A := by
      simpa [Erdos158.N.fiber] using ha
    rw [← haz]
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨a, ha'.1, rfl⟩,
      Finset.mem_image.mpr ⟨a + d, ha'.2, by simp⟩⟩
  · intro hz
    rcases Finset.mem_filter.mp hz with ⟨hzA, hzad⟩
    rcases Finset.mem_image.mp hzA with ⟨a, ha, haz⟩
    rcases Finset.mem_image.mp hzad with ⟨b, hb, hbad⟩
    have hcast : (b : ℤ) = ((a + d : ℕ) : ℤ) := by
      calc
        (b : ℤ) = z + (d : ℤ) := hbad
        _ = (a : ℤ) + (d : ℤ) := by rw [← haz]
        _ = ((a + d : ℕ) : ℤ) := by simp
    have hba : b = a + d := by exact_mod_cast hcast
    subst b
    apply Finset.mem_image.mpr ⟨a, ?_, haz⟩
    simpa [Erdos158.N.fiber] using And.intro ha hb

end Unordered

/-! #### Ordered ↔ Unordered Bridge Theorems -/

/-- Ordered difference count equals fiber cardinality (`Unordered.diffCount`). -/
theorem diffCount_eq_unordered (A : Finset ℕ) (d : ℕ) :
    diffCount A d = Unordered.diffCount A d := by
  unfold diffCount Unordered.diffCount fiber
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨hp.1.1, by rw [← hp.2]; exact hp.1.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    obtain ⟨_, h1⟩ := hp₁
    obtain ⟨_, h2⟩ := hp₂
    exact Prod.ext heq (by omega)
  · intro a ha
    simp only [Finset.mem_filter] at ha
    refine ⟨(a, a + d), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha.1, ha.2⟩, trivial⟩

/-- The 4-variable Sidon predicate is equivalent to having at most `1` unordered sum representation per sum. -/
theorem IsSidon_iff_unordered (A : Finset ℕ) :
    IsSidon A ↔ Unordered.IsSidon A := by
  constructor
  · intro hS s
    rcases (unorderedSumReps A s).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le 1
    · have hsub : unorderedSumReps A s ⊆ {p₀} := by
        intro p hp
        rw [Finset.mem_singleton]
        simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hp hp₀
        obtain ⟨⟨hp1, hp2⟩, hple, hpsum⟩ := hp
        obtain ⟨⟨hq1, hq2⟩, hqle, hqsum⟩ := hp₀
        rcases hS p.1 hp1 p.2 hp2 p₀.1 hq1 p₀.2 hq2 (hpsum.trans hqsum.symm) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact Prod.ext (by omega) (by omega)
      calc (unorderedSumReps A s).card
          ≤ ({p₀} : Finset (ℕ × ℕ)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton p₀
  · intro hU a ha b hb c hc d hd heq
    have hmem : ∀ x y, x ∈ A → y ∈ A → x ≤ y → x + y = a + b →
        (x, y) ∈ unorderedSumReps A (a + b) := by
      intro x y hx hy hle hsum
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, hle, hsum⟩
    have huniq : ∀ p q, p ∈ unorderedSumReps A (a + b) → q ∈ unorderedSumReps A (a + b) → p = q := by
      intro p q hp hq
      by_contra hne
      have hsub : ({p, q} : Finset (ℕ × ℕ)) ⊆ unorderedSumReps A (a + b) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp
        · exact hq
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hle
      have h1 := hU (a + b)
      omega
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · have hpq := huniq (a, b) (c, d) (hmem a b ha hb hab rfl) (hmem c d hc hd hcd heq.symm)
      left; exact Prod.mk.inj hpq
    · have hpq := huniq (a, b) (d, c) (hmem a b ha hb hab rfl) (hmem d c hd hc hdc (by omega))
      right; exact Prod.mk.inj hpq
    · have hpq := huniq (b, a) (c, d) (hmem b a hb ha hba (by omega)) (hmem c d hc hd hcd heq.symm)
      right; exact ⟨(Prod.mk.inj hpq).2, (Prod.mk.inj hpq).1⟩
    · have hpq := huniq (b, a) (d, c) (hmem b a hb ha hba (by omega)) (hmem d c hd hc hdc (by omega))
      left; exact ⟨(Prod.mk.inj hpq).2, (Prod.mk.inj hpq).1⟩

private lemma sumCount_add_diag_eq_two_mul (A : Finset ℕ) (n : ℕ) :
    sumCount A n + ((A ×ˢ A).filter (fun p => p.1 = p.2 ∧ p.1 + p.2 = n)).card =
      2 * (unorderedSumReps A n).card := by
  let L := (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 = n)
  let D := (A ×ˢ A).filter (fun p => p.1 = p.2 ∧ p.1 + p.2 = n)
  let R := (A ×ˢ A).filter (fun p => p.2 < p.1 ∧ p.1 + p.2 = n)
  have hU : unorderedSumReps A n = L ∪ D := by
    ext p
    simp only [unorderedSumReps, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hp, hle, hsum⟩
      by_cases heq : p.1 = p.2
      · exact Or.inr ⟨hp, heq, hsum⟩
      · exact Or.inl ⟨hp, by omega, hsum⟩
    · rintro (⟨hp, hlt, hsum⟩ | ⟨hp, heq, hsum⟩)
      · exact ⟨hp, by omega, hsum⟩
      · exact ⟨hp, by omega, hsum⟩
  have hLD : Disjoint L D := by
    rw [Finset.disjoint_left]
    intro p hL hD
    simp only [L, D, Finset.mem_filter] at hL hD
    obtain ⟨_, hlt, _⟩ := hL
    obtain ⟨_, heq, _⟩ := hD
    omega
  have hS : (A ×ˢ A).filter (fun p => p.1 + p.2 = n) = unorderedSumReps A n ∪ R := by
    ext p
    simp only [unorderedSumReps, R, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hp, hsum⟩
      by_cases hle : p.1 ≤ p.2
      · exact Or.inl ⟨hp, hle, hsum⟩
      · exact Or.inr ⟨hp, by omega, hsum⟩
    · rintro (⟨hp, _, hsum⟩ | ⟨hp, _, hsum⟩)
      · exact ⟨hp, hsum⟩
      · exact ⟨hp, hsum⟩
  have hUR : Disjoint (unorderedSumReps A n) R := by
    rw [Finset.disjoint_left]
    intro p hP hR
    simp only [unorderedSumReps, R, Finset.mem_filter] at hP hR
    obtain ⟨_, hle, _⟩ := hP
    obtain ⟨_, hgt, _⟩ := hR
    omega
  have hLR : R.card = L.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [R, L, Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨hp1, hp2⟩, hgt, hsum⟩ := hp
      exact ⟨⟨hp2, hp1⟩, hgt, by omega⟩
    · intro p₁ _ p₂ _ heq
      have h := Prod.mk.inj heq
      exact Prod.ext h.2 h.1
    · intro p hp
      simp only [L, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hlt, hsum⟩ := hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [R, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp2, hp1⟩, hlt, by omega⟩
  have hcardU : (unorderedSumReps A n).card = L.card + D.card := by
    rw [hU, Finset.card_union_of_disjoint hLD]
  have hcardS : sumCount A n = (unorderedSumReps A n).card + R.card := by
    unfold sumCount
    rw [hS, Finset.card_union_of_disjoint hUR]
  change sumCount A n + D.card = 2 * (unorderedSumReps A n).card
  omega

/-- For any diagonal sum `n ∈ diagSums A`, `sumCount A n + 1 = 2 * |unorderedSumReps A n|`. -/
theorem sumCount_add_one_of_mem_diagSums (A : Finset ℕ) {n : ℕ} (hn : n ∈ diagSums A) :
    sumCount A n + 1 = 2 * (unorderedSumReps A n).card := by
  have hbase := sumCount_add_diag_eq_two_mul A n
  simp only [diagSums, Finset.mem_image] at hn
  obtain ⟨a, ha, h2a⟩ := hn
  have hD : (A ×ˢ A).filter (fun p => p.1 = p.2 ∧ p.1 + p.2 = n) = {(a, a)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨_, heq, hsum⟩
      exact Prod.ext (by omega) (by omega)
    · rintro rfl
      exact ⟨⟨ha, ha⟩, rfl, by omega⟩
  rw [hD, Finset.card_singleton] at hbase
  exact hbase

/-- For any non-diagonal sum `n ∉ diagSums A`, `sumCount A n = 2 * |unorderedSumReps A n|`. -/
theorem sumCount_of_not_mem_diagSums (A : Finset ℕ) {n : ℕ} (hn : n ∉ diagSums A) :
    sumCount A n = 2 * (unorderedSumReps A n).card := by
  have hbase := sumCount_add_diag_eq_two_mul A n
  have hD : (A ×ˢ A).filter (fun p => p.1 = p.2 ∧ p.1 + p.2 = n) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hp1, _⟩, heq, hsum⟩
      exfalso
      apply hn
      simp only [diagSums, Finset.mem_image]
      exact ⟨p.1, hp1, by omega⟩
    · intro hp
      simp at hp
  rw [hD, Finset.card_empty, add_zero] at hbase
  exact hbase

/-- Ordered `B₂[2]` predicate is equivalent to having at most `2` unordered sum representations per sum. -/
theorem IsB22_iff_unordered (A : Finset ℕ) :
    IsB22 A ↔ Unordered.IsB22 A := by
  constructor
  · rintro ⟨hdiag, hnondiag⟩ s
    by_cases hs : s ∈ diagSums A
    · have h1 := sumCount_add_one_of_mem_diagSums A hs
      have h2 := hdiag s hs
      omega
    · have h1 := sumCount_of_not_mem_diagSums A hs
      have h2 := hnondiag s hs
      omega
  · intro hU
    refine ⟨?_, ?_⟩
    · intro n hn
      have h1 := sumCount_add_one_of_mem_diagSums A hn
      have h2 := hU n
      omega
    · intro n hn
      have h1 := sumCount_of_not_mem_diagSums A hn
      have h2 := hU n
      omega

end N

end Erdos158
