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

end Unordered

end N

end Erdos158
