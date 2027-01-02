import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Sum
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

/-- Primorial: ∏_{p ≤ z} p. -/
def primorial (z : ℕ) : ℕ :=
  ∏ p ∈ primesUpTo z, p

/-- Square of the primorial: Q(z) = ∏_{p ≤ z} p². -/
def primorialSq (z : ℕ) : ℕ :=
  ∏ p ∈ primesUpTo z, p ^ 2

/-- Chebyshev theta function: ϑ(z) = ∑_{p ≤ z} log p. -/
noncomputable def theta (z : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo z, Real.log (p : ℝ)

lemma primorial_pos (z : ℕ) : 0 < primorial z := by
  unfold primorial
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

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

private lemma prod_primes_dvd_of_forall_dvd (s : Finset ℕ) (n : ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ n) :
    (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
    have ha_dvd : a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    have hs_dvd : (∏ p ∈ s, p) ∣ n := ih hs_prime (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [ha_prime.coprime_iff_not_dvd]
      intro hdiv
      have hex : ∃ p ∈ s, a ∣ p := by
        clear hdvd hs_dvd ha_dvd ha ih
        induction s using Finset.induction_on with
        | empty =>
          simp at hdiv
          exact absurd hdiv (by have := ha_prime.two_le; omega)
        | insert b t hb iht =>
          rw [Finset.prod_insert hb] at hdiv
          rcases ha_prime.dvd_mul.mp hdiv with h1 | h2
          · exact ⟨b, Finset.mem_insert_self b t, h1⟩
          · rcases iht (fun p hp => hs_prime p (Finset.mem_insert_of_mem hp)) h2 with ⟨p, hp, hdp⟩
            exact ⟨p, Finset.mem_insert_of_mem hp, hdp⟩
      rcases hex with ⟨p, hp, hap⟩
      have hp_prime : p.Prime := hs_prime p hp
      have heq : a = p := (Nat.prime_dvd_prime_iff_eq ha_prime hp_prime).mp hap
      subst heq
      exact ha hp
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma prod_primes_Ioc_le_four_pow (m : ℕ) :
    (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ≤ 4 ^ m := by
  have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣
      Nat.choose (2 * m + 1) m := by
    apply prod_primes_dvd_of_forall_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hpr : p.Prime := hp1.2
      have hbounds := Finset.mem_Ioc.mp hp1.1
      have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
      rw [show 2 * m + 1 - m = m + 1 by omega, mul_assoc] at hfac
      have hp_top : p ∣ (2 * m + 1).factorial := hpr.dvd_factorial.mpr hbounds.2
      rw [← hfac] at hp_top
      have hp_not_m : ¬ p ∣ m.factorial := by
        rw [hpr.dvd_factorial]; omega
      have hp_not_m1 : ¬ p ∣ (m + 1).factorial := by
        rw [hpr.dvd_factorial]; omega
      rcases hpr.dvd_mul.mp hp_top with h1 | h2
      · exact h1
      · rcases hpr.dvd_mul.mp h2 with h3 | h4
        · exact absurd h3 hp_not_m
        · exact absurd h4 hp_not_m1
  have hle_choose : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ≤
      Nat.choose (2 * m + 1) m :=
    Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd
  have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
    have hsum := Nat.sum_range_choose (2 * m + 1)
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    have hle1 : ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k ≤ 2 ^ (2 * m + 1) := by
      calc ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k
          ≤ ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ = 2 ^ (2 * m + 1) := hsum
    rw [Finset.sum_pair (by omega)] at hle1
    have hsymm := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega] at hsymm
    rw [hsymm] at hle1
    have h4 : 2 ^ 2 = 4 := by norm_num
    have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ, pow_mul, h4]
      ring
    omega
  exact le_trans hle_choose hchoose_le

/-- Elementary Chebyshev bound: ∏_{p ≤ n} p ≤ 4^n. -/
theorem primorial_le_four_pow (n : ℕ) : primorial n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      by_cases heven : (n + 3) % 2 = 0
      · set m := (n + 3) / 2
        have hnm : n + 3 = 2 * m := by omega
        have hm2 : 2 ≤ m := by omega
        rw [hnm]
        have hnotp : ¬ (2 * m).Prime := by
          intro hp
          have hdvd : 2 ∣ 2 * m := ⟨m, rfl⟩
          rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
        have heq : primesUpTo (2 * m) = primesUpTo (2 * m - 1) := by
          ext p
          simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨h1, hp⟩
            refine ⟨?_, hp⟩
            by_contra hge
            have hpeq : p = 2 * m := by omega
            subst hpeq
            exact hnotp hp
          · rintro ⟨h1, hp⟩
            exact ⟨by omega, hp⟩
        have hprim : primorial (2 * m) = primorial (2 * m - 1) := by
          unfold primorial; rw [heq]
        rw [hprim]
        calc primorial (2 * m - 1) ≤ 4 ^ (2 * m - 1) := ih (2 * m - 1) (by omega)
          _ ≤ 4 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · set m := (n + 3) / 2
        have hnm : n + 3 = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        rw [hnm]
        have hunion : primesUpTo (2 * m + 1) =
            primesUpTo (m + 1) ∪ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [primesUpTo, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
          constructor
          · rintro ⟨h1, hp⟩
            by_cases h2 : p < m + 2
            · exact Or.inl ⟨h2, hp⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
          · rintro (⟨h1, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨by omega, hp⟩
            · exact ⟨by omega, hp⟩
        have hdisj : Disjoint (primesUpTo (m + 1))
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
          omega
        have hsplit : primorial (2 * m + 1) =
            primorial (m + 1) * ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p := by
          unfold primorial
          rw [hunion, Finset.prod_union hdisj]
        rw [hsplit]
        calc primorial (m + 1) * ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul (ih (m + 1) (by omega)) (prod_primes_Ioc_le_four_pow m)
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  rw [h2]
  nlinarith

/-- Elementary Chebyshev bound: ϑ(z) ≤ 2z. -/
theorem theta_le_two_mul (z : ℕ) : theta z ≤ 2 * (z : ℝ) := by
  have hpos : (0 : ℝ) < (primorial z : ℝ) := Nat.cast_pos.mpr (primorial_pos z)
  have hlog : theta z = Real.log (primorial z : ℝ) := by
    unfold theta primorial
    push_cast
    rw [Real.log_prod]
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    exact Nat.cast_ne_zero.mpr hpr.ne_zero
  rw [hlog]
  have hle : (primorial z : ℝ) ≤ (4 : ℝ) ^ z := by
    exact_mod_cast primorial_le_four_pow z
  calc Real.log (primorial z : ℝ)
      ≤ Real.log ((4 : ℝ) ^ z) := Real.log_le_log hpos hle
    _ = (z : ℝ) * Real.log 4 := Real.log_pow 4 z
    _ ≤ (z : ℝ) * 2 := mul_le_mul_of_nonneg_left log_four_le_two (Nat.cast_nonneg z)
    _ = 2 * (z : ℝ) := by ring

/-- Chebyshev upper bound on π(z): π(z) ≤ 8z / log z for all z ≥ 2. -/
theorem primeCount_le_eight_div_log {z : ℕ} (hz : 2 ≤ z) :
    (primeCount z : ℝ) ≤ 8 * (z : ℝ) / Real.log (z : ℝ) := by
  set s := Nat.sqrt z
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos hz1
  have hs_pos : 1 ≤ s := by
    change 1 ≤ Nat.sqrt z
    rw [Nat.le_sqrt]
    omega
  have hs_real_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_le : (s : ℝ) * (s : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast Nat.sqrt_le z
  have hz_lt : (z : ℝ) < ((s : ℝ) + 1) * ((s : ℝ) + 1) := by
    exact_mod_cast Nat.lt_succ_sqrt z
  set A := (primesUpTo z).filter (· ≤ s)
  set B := (primesUpTo z).filter (fun p => ¬ (p ≤ s))
  have hcard : primeCount z = A.card + B.card := by
    unfold primeCount
    exact (Finset.filter_card_add_filter_neg_card_eq_card (s := primesUpTo z) (p := (· ≤ s))).symm
  have hA_le : A.card ≤ s := by
    have hsub : A ⊆ Finset.Icc 1 s := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp1.1).2
      exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hp1.2⟩
    calc A.card ≤ (Finset.Icc 1 s).card := Finset.card_le_card hsub
      _ = s := by simp
  have hB_mul : (B.card : ℝ) * Real.log (z : ℝ) ≤ 4 * (z : ℝ) := by
    have hsum1 : (B.card : ℝ) * Real.log (z : ℝ) = ∑ _p ∈ B, Real.log (z : ℝ) := by simp
    rw [hsum1]
    have hsum2 : ∑ _p ∈ B, Real.log (z : ℝ) ≤ ∑ p ∈ B, 2 * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hps : s + 1 ≤ p := by omega
      have hz_le_p2 : (z : ℝ) ≤ (p : ℝ) ^ 2 := by
        have h1 : ((s : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast hps
        nlinarith
      have hlog_le : Real.log (z : ℝ) ≤ Real.log ((p : ℝ) ^ 2) :=
        Real.log_le_log (by linarith) hz_le_p2
      rw [Real.log_pow] at hlog_le
      simpa using hlog_le
    have hsum3 : ∑ p ∈ B, 2 * Real.log (p : ℝ) ≤ 2 * theta z := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold theta
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      exact Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have htheta := theta_le_two_mul z
    linarith
  have hs_mul : (s : ℝ) * Real.log (z : ℝ) ≤ 4 * (z : ℝ) := by
    have hz_le_4s2 : (z : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
      nlinarith
    have hlog_s_le : Real.log (s : ℝ) ≤ (s : ℝ) := by
      have h1 := Real.add_one_le_exp (Real.log (s : ℝ))
      rw [Real.exp_log hs_real_pos] at h1
      linarith
    have hlog_z_le : Real.log (z : ℝ) ≤ 4 * (s : ℝ) := by
      have h1 : Real.log (z : ℝ) ≤ Real.log (4 * (s : ℝ) ^ 2) :=
        Real.log_le_log (by linarith) hz_le_4s2
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h4 := log_four_le_two
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
      push_cast at h1
      linarith
    nlinarith
  rw [le_div_iff₀ hlogz_pos]
  have hA_real : (A.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hA_le
  have hcard_real : (primeCount z : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hcard
  rw [hcard_real, add_mul]
  have hA_mul : (A.card : ℝ) * Real.log (z : ℝ) ≤ (s : ℝ) * Real.log (z : ℝ) :=
    mul_le_mul_of_nonneg_right hA_real hlogz_pos.le
  linarith

/-- Elementary π(z) = o(z) bound. -/
theorem pi_o_id_proved :
    ∀ ε : ℝ, 0 < ε → ∃ Z₀ : ℕ, ∀ z ≥ Z₀, (primeCount z : ℝ) ≤ ε * (z : ℝ) := by
  intro ε hε
  refine ⟨max 2 (Nat.ceil (Real.exp (8 / ε))), ?_⟩
  intro z hz
  have hz2 : 2 ≤ z := le_trans (le_max_left _ _) hz
  have hz_exp : Real.exp (8 / ε) ≤ (z : ℝ) := by
    have h1 : Nat.ceil (Real.exp (8 / ε)) ≤ z := le_trans (le_max_right _ _) hz
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hlog_ge : 8 / ε ≤ Real.log (z : ℝ) := by
    rw [← Real.log_exp (8 / ε)]
    exact Real.log_le_log (Real.exp_pos _) hz_exp
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hpc := primeCount_le_eight_div_log hz2
  have hdiv : 8 * (z : ℝ) / Real.log (z : ℝ) ≤ ε * (z : ℝ) := by
    rw [div_le_iff₀ hlog_pos]
    have h8 : 8 ≤ ε * Real.log (z : ℝ) := by
      have := (div_le_iff₀ hε).mp hlog_ge
      linarith
    have hmul := mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg z)
    linarith
  exact le_trans hpc hdiv

private lemma sum_half_pow_eq (K : ℕ) :
    (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_Ioc_dyadic_eq (f : ℕ → ℝ) (z K : ℕ) :
    (∑ p ∈ (Finset.Ioc z (2 ^ K * z)).filter Nat.Prime, f p) =
      ∑ k ∈ Finset.range K,
        ∑ p ∈ (Finset.Ioc (2 ^ k * z) (2 ^ (k + 1) * z)).filter Nat.Prime, f p := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hpow_le : z ≤ 2 ^ K * z := Nat.le_mul_of_pos_left z Nat.one_le_two_pow
    have hpow_le2 : 2 ^ K * z ≤ 2 ^ (K + 1) * z :=
      Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hunion : (Finset.Ioc z (2 ^ (K + 1) * z)).filter Nat.Prime =
        (Finset.Ioc z (2 ^ K * z)).filter Nat.Prime ∪
          (Finset.Ioc (2 ^ K * z) (2 ^ (K + 1) * z)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ 2 ^ K * z
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc z (2 ^ K * z)).filter Nat.Prime)
        ((Finset.Ioc (2 ^ K * z) (2 ^ (K + 1) * z)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hunion, Finset.sum_union hdisj]

private lemma dyadic_block_inv_p2_le {z : ℕ} (hz : 2 ≤ z) (k : ℕ) :
    (∑ p ∈ (Finset.Ioc (2 ^ k * z) (2 ^ (k + 1) * z)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      (16 / ((z : ℝ) * Real.log (z : ℝ))) * (1 / 2 : ℝ) ^ k := by
  set B := (Finset.Ioc (2 ^ k * z) (2 ^ (k + 1) * z)).filter Nat.Prime
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hterm : ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      (B.card : ℝ) * (1 / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2) := by
    calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ _p ∈ B, (1 : ℝ) / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hgt : 2 ^ k * z < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hle : (2 : ℝ) ^ k * (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt.le
          have hsq : ((2 : ℝ) ^ k * (z : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
          exact one_div_le_one_div_of_le (by positivity) hsq
      _ = (B.card : ℝ) * (1 / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2) := by simp
  have hB_card : (B.card : ℝ) ≤ (primeCount (2 ^ (k + 1) * z) : ℝ) := by
    have hsub : B ⊆ primesUpTo (2 ^ (k + 1) * z) := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hle := (Finset.mem_Ioc.mp hp1.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp1.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hN2 : 2 ≤ 2 ^ (k + 1) * z := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    nlinarith
  have hpc := primeCount_le_eight_div_log hN2
  have hlog_ge : Real.log (z : ℝ) ≤ Real.log ((2 ^ (k + 1) * z : ℕ) : ℝ) := by
    apply Real.log_le_log hz_pos
    have h1 : z ≤ 2 ^ (k + 1) * z := Nat.le_mul_of_pos_left z Nat.one_le_two_pow
    exact_mod_cast h1
  have hB_bound : (B.card : ℝ) ≤ 8 * ((2 : ℝ) ^ (k + 1) * (z : ℝ)) / Real.log (z : ℝ) := by
    calc (B.card : ℝ)
        ≤ 8 * ((2 ^ (k + 1) * z : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) * z : ℕ) : ℝ) :=
          le_trans hB_card hpc
      _ ≤ 8 * ((2 ^ (k + 1) * z : ℕ) : ℝ) / Real.log (z : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogz_pos hlog_ge
      _ = 8 * ((2 : ℝ) ^ (k + 1) * (z : ℝ)) / Real.log (z : ℝ) := by push_cast; rfl
  calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ (B.card : ℝ) * (1 / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2) := hterm
    _ ≤ (8 * ((2 : ℝ) ^ (k + 1) * (z : ℝ)) / Real.log (z : ℝ)) *
          (1 / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hB_bound (by positivity)
    _ = (16 / ((z : ℝ) * Real.log (z : ℝ))) * (1 / 2 : ℝ) ^ k := by
        have h1 : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, one_div]
        rw [h1, pow_succ]
        field_simp
        ring

/-- Elementary dyadic tail bound: ∑_{z < p ≤ W} 1/p² ≤ 32 / (z log z) for z ≥ 2. -/
theorem tail_inv_p2_proved :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ Z₁ : ℕ, ∀ z ≥ Z₁, ∀ W : ℕ, z ≤ W →
      (∑ p ∈ (Finset.Ioc z W).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) ≤
        C₁ / ((z : ℝ) * Real.log (z : ℝ)) := by
  refine ⟨32, by norm_num, 2, ?_⟩
  intro z hz W _hW
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hW_le : W ≤ 2 ^ W * z := by
    have h1 : W < 2 ^ W := Nat.lt_two_pow_self
    have h2 : 1 ≤ z := by omega
    nlinarith
  have hsub : (Finset.Ioc z W).filter Nat.Prime ⊆ (Finset.Ioc z (2 ^ W * z)).filter Nat.Prime := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hbounds := Finset.mem_Ioc.mp hp1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbounds.1, le_trans hbounds.2 hW_le⟩, hp1.2⟩
  calc (∑ p ∈ (Finset.Ioc z W).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2)
      ≤ ∑ p ∈ (Finset.Ioc z (2 ^ W * z)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro _ _ _
        positivity
    _ = ∑ k ∈ Finset.range W,
          ∑ p ∈ (Finset.Ioc (2 ^ k * z) (2 ^ (k + 1) * z)).filter Nat.Prime,
            (1 : ℝ) / (p : ℝ) ^ 2 :=
        sum_Ioc_dyadic_eq (fun p => (1 : ℝ) / (p : ℝ) ^ 2) z W
    _ ≤ ∑ k ∈ Finset.range W, (16 / ((z : ℝ) * Real.log (z : ℝ))) * (1 / 2 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        exact dyadic_block_inv_p2_le hz k
    _ = (16 / ((z : ℝ) * Real.log (z : ℝ))) * ∑ k ∈ Finset.range W, (1 / 2 : ℝ) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (16 / ((z : ℝ) * Real.log (z : ℝ))) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [sum_half_pow_eq]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity
        linarith
    _ = 32 / ((z : ℝ) * Real.log (z : ℝ)) := by ring

/-- Unconditional discharge of all three PrimeBounds fields. -/
theorem primeBounds_proved : PrimeBounds where
  theta_le := theta_le_two_mul
  pi_o_id := pi_o_id_proved
  tail_inv_p2 := tail_inv_p2_proved

end Erdos1103
