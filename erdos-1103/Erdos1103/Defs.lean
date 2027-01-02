import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos1103

/-- Finite set with pairwise (including diagonal) squarefree sums. -/
def HasSquarefreeSums (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)

/-- Infinite sequence with pairwise (including diagonal) squarefree sums. -/
def HasSquarefreeSumsSeq (f : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, Squarefree (f i + f j)

/-- True iff some element of A causes p² to divide a + x. -/
def BadPrime (p : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  ∃ a ∈ A, p ^ 2 ∣ a + x

/-- Target lower-bound growth rate |A ∩ [0, N]| ≥ c (log N)² for all large N. -/
def AsymptoticLogSq (f : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (Real.log (N : ℝ)) ^ 2 ≤
      (((Finset.range (N + 1)).filter (fun n => ∃ i, f i = n)).card : ℝ)

/-- Equivalent inverse growth rate f(j) ≤ exp(C √j) for all j. -/
def SubExpSqrtGrowth (f : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, (f j : ℝ) ≤ Real.exp (C * Real.sqrt (j : ℝ))

lemma hasSquarefreeSums_empty : HasSquarefreeSums ∅ := by
  intro a ha
  exact absurd ha (Finset.not_mem_empty a)

lemma hasSquarefreeSums_singleton_one : HasSquarefreeSums {1} := by
  intro a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst ha hb
  norm_num [Squarefree]
  intro x hx
  have hle : x ≤ 2 := Nat.le_of_dvd (by decide) (dvd_trans (dvd_mul_right x x) hx)
  interval_cases x <;> simp_all

lemma hasSquarefreeSums_insert {A : Finset ℕ} {x : ℕ}
    (hA : HasSquarefreeSums A)
    (hx : Squarefree (x + x))
    (hAx : ∀ a ∈ A, Squarefree (a + x)) :
    HasSquarefreeSums (insert x A) := by
  intro a ha b hb
  simp only [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact hx
  · rw [add_comm]; exact hAx b hb
  · exact hAx a ha
  · exact hA a ha b hb

end Erdos1103
