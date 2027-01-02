import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace Erdos1103

/-- Finite set of primes p ≤ z. -/
def primesUpTo (z : ℕ) : Finset ℕ :=
  (Finset.range (z + 1)).filter Nat.Prime

/-- Number of primes p ≤ z. -/
def primeCount (z : ℕ) : ℕ :=
  (primesUpTo z).card

/-- Square of the primorial: Q(z) = ∏_{p ≤ z} p². -/
def primorialSq (z : ℕ) : ℕ :=
  ∏ p ∈ primesUpTo z, p ^ 2

/-- Chebyshev theta function: ϑ(z) = ∑_{p ≤ z} log p. -/
noncomputable def theta (z : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo z, Real.log (p : ℝ)

lemma primorialSq_pos (z : ℕ) : 0 < primorialSq z := by
  unfold primorialSq
  apply Finset.prod_pos
  intro p hp
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  exact pow_pos hpr.pos 2

/-- Exact identity: Q(z) = exp(2 * ϑ(z)). -/
lemma primorialSq_eq_exp_two_theta (z : ℕ) :
    (primorialSq z : ℝ) = Real.exp (2 * theta z) := by
  unfold primorialSq theta
  rw [Finset.mul_sum, Real.exp_sum]
  push_cast
  apply Finset.prod_congr rfl
  intro p hp
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  rw [show (2 : ℝ) * Real.log (p : ℝ) = ((2 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hpos]

/--
Classical prime number theory inputs isolated cleanly with zero axioms/sorry.
Each field is provable from elementary Chebyshev estimates and partial summation.
-/
structure PrimeBounds : Prop where
  theta_le : ∀ z : ℕ, theta z ≤ 2 * (z : ℝ)
  pi_o_id : ∀ ε : ℝ, 0 < ε → ∃ Z₀ : ℕ, ∀ z ≥ Z₀, (primeCount z : ℝ) ≤ ε * (z : ℝ)
  tail_inv_p2 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ Z₁ : ℕ, ∀ z ≥ Z₁, ∀ W : ℕ, z ≤ W →
    (∑ p ∈ (Finset.Ioc z W).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      C₁ / ((z : ℝ) * Real.log (z : ℝ))

/-- From ϑ(z) ≤ 2z, we immediately get Q(z) ≤ exp(4z). -/
theorem primorialSq_le_exp (hb : PrimeBounds) (z : ℕ) :
    (primorialSq z : ℝ) ≤ Real.exp (4 * (z : ℝ)) := by
  rw [primorialSq_eq_exp_two_theta]
  apply Real.exp_le_exp.mpr
  have := hb.theta_le z
  linarith

/-- For any z₁ with 16 * z₁ ≤ log X, we have Q(z₁) ≤ exp((1/4) * log X). -/
theorem primorialSq_le_exp_quarter (hb : PrimeBounds) {z₁ : ℕ} {X : ℝ}
    (hz : 16 * (z₁ : ℝ) ≤ Real.log X) :
    (primorialSq z₁ : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * Real.log X) := by
  refine le_trans (primorialSq_le_exp hb z₁) ?_
  apply Real.exp_le_exp.mpr
  linarith

/--
Finite upper bound on the Brun error-term sum ∑_{j=0}^{K-1} S^j / j! ≤ K * S^K
valid whenever S ≥ 1.
-/
lemma sum_pow_div_fact_le_mul_pow {S : ℝ} (hS : 1 ≤ S) (K : ℕ) :
    (∑ j ∈ Finset.range K, S ^ j / (Nat.factorial j : ℝ)) ≤ (K : ℝ) * S ^ K := by
  calc (∑ j ∈ Finset.range K, S ^ j / (Nat.factorial j : ℝ))
      ≤ ∑ _j ∈ Finset.range K, S ^ K := by
        apply Finset.sum_le_sum
        intro j hj
        have hlt : j ≤ K := le_of_lt (Finset.mem_range.mp hj)
        have hfact : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by
          exact_mod_cast Nat.factorial_pos j
        calc S ^ j / (Nat.factorial j : ℝ)
            ≤ S ^ j / 1 := by
              exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) j) zero_lt_one hfact
          _ = S ^ j := div_one _
          _ ≤ S ^ K := pow_le_pow_right₀ hS hlt
    _ = (K : ℝ) * S ^ K := by simp

end Erdos1103
