import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Erdos1103.Defs
import Erdos1103.BrunSieve
import Erdos1103.AnalyticBounds
import Erdos1103.GreedyStep
import Erdos1103.CRTCounting
import Erdos1103.BrunEstimates
import Erdos1103.HalfSets

namespace Erdos1103

/-- Single-residue interval count approximation with unconditional error <= 1 for any M > 0. -/
lemma card_Icc_filter_mod_eq_approx {X M r : ℕ} (hM : 0 < M) (hr : r < M) :
    |(((Finset.Icc 1 X).filter (fun x => x % M = r)).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  have hR : ({r} : Finset ℕ) ⊆ Finset.range M := by
    intro a ha
    simp only [Finset.mem_singleton] at ha
    subst ha
    exact Finset.mem_range.mpr hr
  have h := card_Icc_filter_mod_approx (X := X) hM hR
  have hfilt : (Finset.Icc 1 X).filter (fun x => x % M ∈ ({r} : Finset ℕ)) =
      (Finset.Icc 1 X).filter (fun x => x % M = r) := by
    ext x; simp
  rw [hfilt, Finset.card_singleton] at h
  simpa [one_div_mul_eq_div] using h

/-- Unique CRT residue combining x % Q = r with x % p^2 = res p for distinct primes p in J. -/
theorem crt_single_prime_sq_system {Q r : ℕ} (hQ : 0 < Q) (hr : r < Q)
    (J : Finset ℕ) (res : ℕ → ℕ)
    (hJ_prime : ∀ p ∈ J, p.Prime)
    (hJ_cop : ∀ p ∈ J, Nat.Coprime Q (p ^ 2))
    (hres : ∀ p ∈ J, res p < p ^ 2) :
    ∃ r1 < Q * ∏ p ∈ J, p ^ 2,
      ∀ x : ℕ, (x % Q = r ∧ ∀ p ∈ J, x % p ^ 2 = res p) ↔
        x % (Q * ∏ p ∈ J, p ^ 2) = r1 := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨r, by simpa using hr, fun x => by simp⟩
  | insert q s hq ih =>
    have hq_pr : q.Prime := hJ_prime q (Finset.mem_insert_self q s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hJ_prime p (Finset.mem_insert_of_mem hp)
    have hs_cop : ∀ p ∈ s, Nat.Coprime Q (p ^ 2) := fun p hp => hJ_cop p (Finset.mem_insert_of_mem hp)
    have hs_res : ∀ p ∈ s, res p < p ^ 2 := fun p hp => hres p (Finset.mem_insert_of_mem hp)
    have hq_res : res q < q ^ 2 := hres q (Finset.mem_insert_self q s)
    rcases ih hs_pr hs_cop hs_res with ⟨r0, hr0_lt, hr0_iff⟩
    set M0 := Q * ∏ p ∈ s, p ^ 2
    have hM0_pos : 0 < M0 := Nat.mul_pos hQ (Finset.prod_pos fun p hp => pow_pos (hs_pr p hp).pos 2)
    have hq2_pos : 0 < q ^ 2 := pow_pos hq_pr.pos 2
    have hcop : Nat.Coprime (q ^ 2) M0 := by
      dsimp only [M0]
      apply Nat.Coprime.mul_right
      · exact (hJ_cop q (Finset.mem_insert_self q s)).symm
      · apply Nat.Coprime.prod_right
        intro p hp
        have hne : q ≠ p := fun h => hq (h ▸ hp)
        exact ((Nat.coprime_primes hq_pr (hs_pr p hp)).mpr hne).pow 2 2
    let cr := Nat.chineseRemainder hcop (res q) r0
    have hmul_eq : Q * ∏ p ∈ insert q s, p ^ 2 = q ^ 2 * M0 := by
      rw [Finset.prod_insert hq]; dsimp only [M0]; ring
    have hprod_pos : 0 < q ^ 2 * M0 := Nat.mul_pos hq2_pos hM0_pos
    set r1 := cr.val % (q ^ 2 * M0)
    have hr1_lt : r1 < q ^ 2 * M0 := Nat.mod_lt _ hprod_pos
    have hr1_q : r1 % q ^ 2 = res q := by
      dsimp only [r1]
      rw [Nat.mod_mul_right_mod]
      have h := cr.property.1
      change cr.val % q ^ 2 = res q % q ^ 2 at h
      rw [h, Nat.mod_eq_of_lt hq_res]
    have hr1_M0 : r1 % M0 = r0 := by
      dsimp only [r1]
      rw [Nat.mod_mul_left_mod]
      have h := cr.property.2
      change cr.val % M0 = r0 % M0 at h
      rw [h, Nat.mod_eq_of_lt hr0_lt]
    refine ⟨r1, hmul_eq.symm ▸ hr1_lt, fun x => ?_⟩
    rw [hmul_eq]
    constructor
    · rintro ⟨hxQ, hxall⟩
      have hxq : x % q ^ 2 = res q := hxall q (Finset.mem_insert_self q s)
      have hxM0 : x % M0 = r0 := (hr0_iff x).mp ⟨hxQ, fun p hp => hxall p (Finset.mem_insert_of_mem hp)⟩
      have h1 : x ≡ r1 [MOD q ^ 2] := by change x % q ^ 2 = r1 % q ^ 2; rw [hxq, hr1_q]
      have h2 : x ≡ r1 [MOD M0] := by change x % M0 = r1 % M0; rw [hxM0, hr1_M0]
      have hmul : x ≡ r1 [MOD q ^ 2 * M0] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      change x % (q ^ 2 * M0) = r1 % (q ^ 2 * M0) at hmul
      rwa [Nat.mod_eq_of_lt hr1_lt] at hmul
    · intro hx
      have hmul : x ≡ r1 [MOD q ^ 2 * M0] := by
        change x % (q ^ 2 * M0) = r1 % (q ^ 2 * M0)
        rw [hx, Nat.mod_eq_of_lt hr1_lt]
      have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmul
      have hxq : x % q ^ 2 = res q := by
        have h := h12.1; change x % q ^ 2 = r1 % q ^ 2 at h; rw [h, hr1_q]
      have hxM0 : x % M0 = r0 := by
        have h := h12.2; change x % M0 = r1 % M0 at h; rw [h, hr1_M0]
      rcases (hr0_iff x).mpr hxM0 with ⟨hxQ, hxs⟩
      refine ⟨hxQ, fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact hxq
      · exact hxs p hps

/-- Elementary Stirling bound: k^k <= k! * exp(k). -/
lemma pow_le_factorial_mul_exp (k : ℕ) :
    (k : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (k : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hsingle : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) := by
    refine le_trans ?_ hsum
    exact Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rwa [div_le_iff₀ hpos, mul_comm] at hsingle

/-- Elementary Stirling corollary: u^k / k! <= (3 u / k)^k for u >= 0, k >= 1. -/
lemma pow_div_factorial_le_stirling {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : 1 ≤ k) :
    u ^ k / (Nat.factorial k : ℝ) ≤ (3 * u / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hek : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
    have h1 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul]; simp
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 k
  have hst := pow_le_factorial_mul_exp k
  have hle : (k : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * (3 : ℝ) ^ k := by nlinarith
  rw [div_pow, mul_pow, div_le_div_iff₀ hfact_pos (pow_pos hk_pos k)]
  have hunn : 0 ≤ u ^ k := pow_nonneg hu k
  have hmul := mul_le_mul_of_nonneg_left hle hunn
  linarith

private lemma sum_half_pow_range_le_two (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) ≤ 2 := by
  have h : (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Bonferroni tail bound for small parameter 0 <= u <= 1/2 and K >= 1. -/
theorem sum_pow_div_fact_Ico_small {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    {K N : ℕ} (hK : 1 ≤ K) :
    (∑ j ∈ Finset.Ico K (N + 1), u ^ j / (Nat.factorial j : ℝ)) ≤
      2 * (3 * u / (K : ℝ)) ^ K := by
  by_cases hKN : K ≤ N + 1
  · have hbij : (∑ j ∈ Finset.Ico K (N + 1), u ^ j / (Nat.factorial j : ℝ)) =
        ∑ i ∈ Finset.range (N + 1 - K), u ^ (K + i) / (Nat.factorial (K + i) : ℝ) := by
      apply Finset.sum_nbij (fun j => j - K)
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)
      · intro j1 hj1 j2 hj2 heq
        have h1 := Finset.mem_Ico.mp hj1; have h2 := Finset.mem_Ico.mp hj2; omega
      · intro i hi
        have hi1 := Finset.mem_range.mp hi
        exact ⟨K + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; have h1 := Finset.mem_Ico.mp hj; congr 1 <;> omega
    rw [hbij]
    have hterm : ∀ i ∈ Finset.range (N + 1 - K),
        u ^ (K + i) / (Nat.factorial (K + i) : ℝ) ≤
          (u ^ K / (Nat.factorial K : ℝ)) * (1 / 2 : ℝ) ^ i := by
      intro i _
      have hfact_le : (Nat.factorial K : ℝ) ≤ (Nat.factorial (K + i) : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hfact_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
      have hpow_le : u ^ i ≤ (1 / 2 : ℝ) ^ i := pow_le_pow_left₀ hu0 hu1 i
      calc u ^ (K + i) / (Nat.factorial (K + i) : ℝ)
          ≤ u ^ (K + i) / (Nat.factorial K : ℝ) :=
            div_le_div_of_nonneg_left (pow_nonneg hu0 _) hfact_pos hfact_le
        _ = (u ^ K / (Nat.factorial K : ℝ)) * u ^ i := by rw [pow_add, mul_div_right_comm]
        _ ≤ (u ^ K / (Nat.factorial K : ℝ)) * (1 / 2 : ℝ) ^ i :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc ∑ i ∈ Finset.range (N + 1 - K), u ^ (K + i) / (Nat.factorial (K + i) : ℝ)
        ≤ ∑ i ∈ Finset.range (N + 1 - K), (u ^ K / (Nat.factorial K : ℝ)) * (1 / 2 : ℝ) ^ i :=
          Finset.sum_le_sum hterm
      _ = (u ^ K / (Nat.factorial K : ℝ)) * ∑ i ∈ Finset.range (N + 1 - K), (1 / 2 : ℝ) ^ i :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (u ^ K / (Nat.factorial K : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_range_le_two _) (by positivity)
      _ ≤ (3 * u / (K : ℝ)) ^ K * 2 :=
          mul_le_mul_of_nonneg_right (pow_div_factorial_le_stirling hu0 hK) (by norm_num)
      _ = 2 * (3 * u / (K : ℝ)) ^ K := by ring
  · have hempty : Finset.Ico K (N + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

/--
Master Bonferroni approximation for |T*(B, T)| on an arithmetic progression T = {x in [1, X] : x % Q = r}.
-/
theorem card_Tstar_ap_approx {X Q r t : ℕ} {B : Finset ℕ}
    (hQ : 0 < Q) (hr : r < Q)
    (hB_prime : ∀ p ∈ B, p.Prime)
    (hB_cop : ∀ p ∈ B, Nat.Coprime Q (p ^ 2)) :
    |((Tstar B ((Finset.Icc 1 X).filter (fun x => x % Q = r))).card : ℝ) -
        ((X : ℝ) / (Q : ℝ)) * ∏ p ∈ B, (1 - (1 : ℝ) / (p : ℝ) ^ 2)| ≤
      ((X : ℝ) / (Q : ℝ)) *
        (∑ j ∈ Finset.Ico (2 * t) (B.card + 1),
          (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)) +
      ((2 * t + 1 : ℕ) : ℝ) * (max 1 (B.card : ℝ)) ^ (2 * t + 1) := by
  classical
  set T := (Finset.Icc 1 X).filter (fun x => x % Q = r)
  set g : ℕ → ℝ := fun p => (1 : ℝ) / (p : ℝ) ^ 2
  set μ : ℝ := ∑ p ∈ B, g p
  have hTstar_eq : Tstar B T = T.filter (fun x => ∀ p ∈ B, ¬ BadPrime p {0} x) := by
    ext x
    simp only [Tstar, Finset.mem_filter, BadPrime, Finset.mem_singleton, exists_eq_left, zero_add,
      Nat.dvd_iff_mod_eq_zero]
  have hJ_approx : ∀ J ∈ B.powerset,
      |((T.filter (fun x => ∀ p ∈ J, BadPrime p {0} x)).card : ℝ) -
          ((X : ℝ) / (Q : ℝ)) * ∏ p ∈ J, g p| ≤ 1 := by
    intro J hJ
    have hJsub : J ⊆ B := Finset.mem_powerset.mp hJ
    have hJpr : ∀ p ∈ J, p.Prime := fun p hp => hB_prime p (hJsub hp)
    have hJcop : ∀ p ∈ J, Nat.Coprime Q (p ^ 2) := fun p hp => hB_cop p (hJsub hp)
    have hJres : ∀ p ∈ J, 0 < p ^ 2 := fun p hp => pow_pos (hJpr p hp).pos 2
    rcases crt_single_prime_sq_system hQ hr J (fun _ => 0) hJpr hJcop hJres with ⟨r1, hr1_lt, hr1_iff⟩
    have hM_pos : 0 < Q * ∏ p ∈ J, p ^ 2 :=
      Nat.mul_pos hQ (Finset.prod_pos fun p hp => hJres p hp)
    have hfilt : T.filter (fun x => ∀ p ∈ J, BadPrime p {0} x) =
        (Finset.Icc 1 X).filter (fun x => x % (Q * ∏ p ∈ J, p ^ 2) = r1) := by
      ext x
      simp only [T, Finset.mem_filter, BadPrime, Finset.mem_singleton, exists_eq_left, zero_add,
        Nat.dvd_iff_mod_eq_zero]
      rw [and_assoc, hr1_iff x]
    rw [hfilt]
    have happrox := card_Icc_filter_mod_eq_approx (X := X) hM_pos hr1_lt
    have hmain : (X : ℝ) / ((Q * ∏ p ∈ J, p ^ 2 : ℕ) : ℝ) = ((X : ℝ) / (Q : ℝ)) * ∏ p ∈ J, g p := by
      push_cast
      dsimp only [g]
      rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_eq_div_div, mul_one_div]
    rwa [hmain] at happrox
  have htrunc : ∀ K : ℕ,
      |(∑ J ∈ B.powerset.filter (fun J => J.card < K), (-1 : ℝ) ^ J.card * ∏ p ∈ J, g p) -
          (∏ p ∈ B, (1 - g p))| ≤
        ∑ j ∈ Finset.Ico K (B.card + 1), μ ^ j / (Nat.factorial j : ℝ) := by
    intro K
    rw [prod_one_sub_eq_sum_powerset]
    have hsplit := (Finset.sum_filter_add_sum_filter_not B.powerset (fun J => J.card < K)
      (fun J => (-1 : ℝ) ^ J.card * ∏ p ∈ J, g p)).symm
    have hdiff : (∑ J ∈ B.powerset.filter (fun J => J.card < K), (-1 : ℝ) ^ J.card * ∏ p ∈ J, g p) -
        (∑ J ∈ B.powerset, (-1 : ℝ) ^ J.card * ∏ p ∈ J, g p) =
        -(∑ J ∈ B.powerset.filter (fun J => ¬ J.card < K), (-1 : ℝ) ^ J.card * ∏ p ∈ J, g p) := by
      linarith
    rw [hdiff, abs_neg]
    calc |∑ J ∈ B.powerset.filter (fun J => ¬ J.card < K), (-1 : ℝ) ^ J.card * ∏ p ∈ J, g p|
        ≤ ∑ J ∈ B.powerset.filter (fun J => ¬ J.card < K), |(-1 : ℝ) ^ J.card * ∏ p ∈ J, g p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ J ∈ B.powerset.filter (fun J => ¬ J.card < K), ∏ p ∈ J, g p := by
          apply Finset.sum_congr rfl
          intro J _
          have hnn : 0 ≤ ∏ p ∈ J, g p := Finset.prod_nonneg fun p _ => by dsimp only [g]; positivity
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn]
      _ = ∑ j ∈ Finset.Ico K (B.card + 1), ∑ J ∈ B.powersetCard j, ∏ p ∈ J, g p :=
          sum_powerset_filter_ge_eq B K (fun J => ∏ p ∈ J, g p)
      _ ≤ ∑ j ∈ Finset.Ico K (B.card + 1), μ ^ j / (Nat.factorial j : ℝ) :=
          Finset.sum_le_sum fun j _ => sum_powersetCard_prod_le B g (fun _ _ => by dsimp only [g]; positivity) j
  have herr_sum : ∀ K : ℕ,
      (∑ J ∈ B.powerset.filter (fun J => J.card < K), (1 : ℝ)) ≤
        (K : ℝ) * (max 1 (B.card : ℝ)) ^ K := by
    intro K
    have h := brun_error_sum_le B (fun _ => (1 : ℝ)) K (fun _ _ => zero_le_one)
      (le_max_left 1 _) (by simp [le_max_right])
    simpa using h
  have hsum_approx : ∀ K : ℕ,
      |(∑ J ∈ B.powerset.filter (fun J => J.card < K),
          (-1 : ℝ) ^ J.card * ((T.filter (fun x => ∀ p ∈ J, BadPrime p {0} x)).card : ℝ)) -
        ((X : ℝ) / (Q : ℝ)) * (∑ J ∈ B.powerset.filter (fun J => J.card < K),
          (-1 : ℝ) ^ J.card * ∏ p ∈ J, g p)| ≤
      (K : ℝ) * (max 1 (B.card : ℝ)) ^ K := by
    intro K
    have hfactor : ((X : ℝ) / (Q : ℝ)) * (∑ J ∈ B.powerset.filter (fun J => J.card < K),
        (-1 : ℝ) ^ J.card * ∏ p ∈ J, g p) =
        ∑ J ∈ B.powerset.filter (fun J => J.card < K),
          (-1 : ℝ) ^ J.card * (((X : ℝ) / (Q : ℝ)) * ∏ p ∈ J, g p) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro J _; ring
    rw [hfactor, ← Finset.sum_sub_distrib]
    calc |∑ J ∈ B.powerset.filter (fun J => J.card < K),
          ((-1 : ℝ) ^ J.card * ((T.filter (fun x => ∀ p ∈ J, BadPrime p {0} x)).card : ℝ) -
           (-1 : ℝ) ^ J.card * (((X : ℝ) / (Q : ℝ)) * ∏ p ∈ J, g p))|
        ≤ ∑ J ∈ B.powerset.filter (fun J => J.card < K),
            |(-1 : ℝ) ^ J.card * (((T.filter (fun x => ∀ p ∈ J, BadPrime p {0} x)).card : ℝ) -
              ((X : ℝ) / (Q : ℝ)) * ∏ p ∈ J, g p)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          apply Finset.sum_le_sum; intro J _; rw [mul_sub]
      _ ≤ ∑ J ∈ B.powerset.filter (fun J => J.card < K), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro J hJ
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hJ_approx J (Finset.mem_filter.mp hJ).1
      _ ≤ (K : ℝ) * (max 1 (B.card : ℝ)) ^ K := herr_sum K
  rw [hTstar_eq, abs_le]
  have hXQ_nn : 0 ≤ (X : ℝ) / (Q : ℝ) := by positivity
  constructor
  · have hlow_int := brun_avg_lower T B {0} t
    have hlow : (∑ J ∈ B.powerset.filter (fun J => J.card < 2 * t),
        (-1 : ℝ) ^ J.card * ((T.filter (fun x => ∀ p ∈ J, BadPrime p {0} x)).card : ℝ)) ≤
        ((T.filter (fun x => ∀ p ∈ B, ¬ BadPrime p {0} x)).card : ℝ) := by
      have hc : ((∑ J ∈ B.powerset.filter (fun J => J.card < 2 * t),
          (-1 : ℤ) ^ J.card * ((T.filter (fun x => ∀ p ∈ J, BadPrime p {0} x)).card : ℤ) : ℤ) : ℝ) ≤
          (((T.filter (fun x => ∀ p ∈ B, ¬ BadPrime p {0} x)).card : ℤ) : ℝ) := by
        exact_mod_cast hlow_int
      push_cast at hc; exact hc
    have h1 := (abs_le.mp (hsum_approx (2 * t))).1
    have h2 := (abs_le.mp (htrunc (2 * t))).1
    have h2m := mul_le_mul_of_nonneg_left h2 hXQ_nn
    have hKmono : ((2 * t : ℕ) : ℝ) * (max 1 (B.card : ℝ)) ^ (2 * t) ≤
        ((2 * t + 1 : ℕ) : ℝ) * (max 1 (B.card : ℝ)) ^ (2 * t + 1) := by
      have hpow : (max 1 (B.card : ℝ)) ^ (2 * t) ≤ (max 1 (B.card : ℝ)) ^ (2 * t + 1) :=
        pow_le_pow_right₀ (le_max_left 1 _) (Nat.le_succ _)
      have hcoef : ((2 * t : ℕ) : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact mul_le_mul hcoef hpow (by positivity) (by positivity)
    linarith
  · have hup_int := brun_avg_upper T B {0} t
    have hup : ((T.filter (fun x => ∀ p ∈ B, ¬ BadPrime p {0} x)).card : ℝ) ≤
        ∑ J ∈ B.powerset.filter (fun J => J.card < 2 * t + 1),
          (-1 : ℝ) ^ J.card * ((T.filter (fun x => ∀ p ∈ J, BadPrime p {0} x)).card : ℝ) := by
      have hc : (((T.filter (fun x => ∀ p ∈ B, ¬ BadPrime p {0} x)).card : ℤ) : ℝ) ≤
          ((∑ J ∈ B.powerset.filter (fun J => J.card < 2 * t + 1),
          (-1 : ℤ) ^ J.card * ((T.filter (fun x => ∀ p ∈ J, BadPrime p {0} x)).card : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hup_int
      push_cast at hc; exact hc
    have h1 := (abs_le.mp (hsum_approx (2 * t + 1))).2
    have h2 := (abs_le.mp (htrunc (2 * t + 1))).2
    have h2m := mul_le_mul_of_nonneg_left h2 hXQ_nn
    have htail_sub : (∑ j ∈ Finset.Ico (2 * t + 1) (B.card + 1), μ ^ j / (Nat.factorial j : ℝ)) ≤
        ∑ j ∈ Finset.Ico (2 * t) (B.card + 1), μ ^ j / (Nat.factorial j : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j _ _; have hμnn : 0 ≤ μ := Finset.sum_nonneg fun _ _ => by dsimp only [g]; positivity
        positivity
    have htail_m := mul_le_mul_of_nonneg_left htail_sub hXQ_nn
    linarith

private lemma signedRes_pos_lt {p u : ℕ} (hp : p.Prime) (hne2 : p ≠ 2)
    (hu1 : 1 ≤ u) (hu2 : u ≤ halfCount p) (b : Bool) :
    0 < signedRes p u b ∧ signedRes p u b < p ^ 2 := by
  have h2m := two_mul_halfCount_add_one hp hne2
  unfold signedRes
  cases b <;> simp <;> omega

/-- Cancellation bound on |deltaCount I (Tstar B T) u| via Bonferroni + sum_sign_prod_eq_zero. -/
theorem abs_deltaCount_ap_le {X Q r t : ℕ} {B I : Finset ℕ}
    (hQ : 0 < Q) (hr : r < Q)
    (hB_odd : ∀ p ∈ B, p.Prime ∧ p ≠ 2)
    (hB_cop : ∀ p ∈ B, Nat.Coprime Q (p ^ 2))
    (hI_sub : I ⊆ B) (hI_ne : I.Nonempty) (u : PairTuple I) :
    |deltaCount I (Tstar B ((Finset.Icc 1 X).filter (fun x => x % Q = r))) u| ≤
      (2 : ℝ) ^ I.card *
        (((X : ℝ) / ((Q * ∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) *
          (∑ j ∈ Finset.Ico (2 * t) ((B \ I).card + 1),
            (∑ p ∈ B \ I, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)) +
         ((2 * t + 1 : ℕ) : ℝ) * (max 1 ((B \ I).card : ℝ)) ^ (2 * t + 1)) := by
  classical
  set T := (Finset.Icc 1 X).filter (fun x => x % Q = r)
  set B1 := B \ I
  set QI := ∏ p ∈ I, p ^ 2
  set M0 : ℝ := ((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * ∏ p ∈ B1, (1 - (1 : ℝ) / (p : ℝ) ^ 2)
  set Tail : ℝ := ∑ j ∈ Finset.Ico (2 * t) (B1.card + 1),
    (∑ p ∈ B1, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)
  set Err : ℝ := ((2 * t + 1 : ℕ) : ℝ) * (max 1 (B1.card : ℝ)) ^ (2 * t + 1)
  have hI_odd : ∀ p ∈ I, p.Prime ∧ p ≠ 2 := fun p hp => hB_odd p (hI_sub hp)
  have hTstar_nz : ∀ x ∈ Tstar B T, ∀ p ∈ I, x % p ^ 2 ≠ 0 := by
    intro x hx p hp
    exact (Finset.mem_filter.mp hx).2 p (hI_sub hp)
  rw [deltaCount_eq_sum_signs I (Tstar B T) u hI_odd hTstar_nz]
  have hcancel : (∑ σ : (p : I) → Bool, (∏ p : I, if σ p then (1 : ℝ) else -1) * M0) = 0 := by
    rw [← Finset.sum_mul, sum_sign_prod_eq_zero hI_ne, zero_mul]
  have hrew : (∑ σ : (p : I) → Bool,
      (∏ p : I, if σ p then (1 : ℝ) else -1) *
      (((Tstar B T).filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))).card : ℝ)) =
      ∑ σ : (p : I) → Bool,
        (∏ p : I, if σ p then (1 : ℝ) else -1) *
        ((((Tstar B T).filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))).card : ℝ) - M0) := by
    have hsub : (∑ σ : (p : I) → Bool,
        (∏ p : I, if σ p then (1 : ℝ) else -1) *
        ((((Tstar B T).filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))).card : ℝ) - M0)) =
        (∑ σ : (p : I) → Bool,
          (∏ p : I, if σ p then (1 : ℝ) else -1) *
          (((Tstar B T).filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))).card : ℝ)) -
        (∑ σ : (p : I) → Bool, (∏ p : I, if σ p then (1 : ℝ) else -1) * M0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro σ _; ring
    linarith
  rw [hrew]
  have hterm : ∀ σ : (p : I) → Bool,
      |(((Tstar B T).filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))).card : ℝ) - M0| ≤
        ((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail + Err := by
    intro σ
    let res : ℕ → ℕ := fun p => if h : p ∈ I then signedRes p ((u ⟨p, h⟩).1 + 1) (σ ⟨p, h⟩) else 0
    have hI_pr : ∀ p ∈ I, p.Prime := fun p hp => (hI_odd p hp).1
    have hI_cop : ∀ p ∈ I, Nat.Coprime Q (p ^ 2) := fun p hp => hB_cop p (hI_sub hp)
    have hres_lt : ∀ p ∈ I, res p < p ^ 2 := by
      intro p hp
      dsimp only [res]; rw [dif_pos hp]
      exact (signedRes_pos_lt (hI_odd p hp).1 (hI_odd p hp).2 (by omega) (u ⟨p, hp⟩).2 _).2
    have hres_pos : ∀ p ∈ I, 0 < res p := by
      intro p hp
      dsimp only [res]; rw [dif_pos hp]
      exact (signedRes_pos_lt (hI_odd p hp).1 (hI_odd p hp).2 (by omega) (u ⟨p, hp⟩).2 _).1
    rcases crt_single_prime_sq_system hQ hr I res hI_pr hI_cop hres_lt with ⟨r1, hr1_lt, hr1_iff⟩
    have hQ1_pos : 0 < Q * QI := Nat.mul_pos hQ (Finset.prod_pos fun p hp => pow_pos (hI_pr p hp).pos 2)
    have hB1_pr : ∀ p ∈ B1, p.Prime := fun p hp => (hB_odd p (Finset.mem_sdiff.mp hp).1).1
    have hB1_cop : ∀ p ∈ B1, Nat.Coprime (Q * QI) (p ^ 2) := by
      intro p hp
      have hpB := (Finset.mem_sdiff.mp hp).1
      have hpI := (Finset.mem_sdiff.mp hp).2
      apply Nat.Coprime.mul_left (hB_cop p hpB)
      dsimp only [QI]
      apply Nat.Coprime.prod_left
      intro q hq
      have hne : q ≠ p := fun h => hpI (h ▸ hq)
      exact ((Nat.coprime_primes (hI_pr q hq) (hB1_pr p hp)).mpr hne).pow 2 2
    have hfilt_eq : (Tstar B T).filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p)) =
        Tstar B1 ((Finset.Icc 1 X).filter (fun x => x % (Q * QI) = r1)) := by
      ext x
      simp only [Tstar, T, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hxIcc, hxQ⟩, hxB⟩, hxI⟩
        refine ⟨⟨hxIcc, (hr1_iff x).mp ⟨hxQ, ?_⟩⟩, fun p hp => hxB p (Finset.mem_sdiff.mp hp).1⟩
        intro p hp
        dsimp only [res]; rw [dif_pos hp]
        exact hxI ⟨p, hp⟩
      · rintro ⟨⟨hxIcc, hxr1⟩, hxB1⟩
        rcases (hr1_iff x).mpr hxr1 with ⟨hxQ, hxres⟩
        refine ⟨⟨⟨hxIcc, hxQ⟩, ?_⟩, ?_⟩
        · intro p hpB
          by_cases hpI : p ∈ I
          · have h1 := hxres p hpI
            have h2 := hres_pos p hpI
            omega
          · exact hxB1 p (Finset.mem_sdiff.mpr ⟨hpB, hpI⟩)
        · intro p
          have h1 := hxres p.1 p.2
          dsimp only [res] at h1; rw [dif_pos p.2] at h1
          exact h1
    rw [hfilt_eq]
    exact card_Tstar_ap_approx (X := X) (Q := Q * QI) (r := r1) (t := t) hQ1_pos hr1_lt hB1_pr hB1_cop
  calc |∑ σ : (p : I) → Bool,
        (∏ p : I, if σ p then (1 : ℝ) else -1) *
        ((((Tstar B T).filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))).card : ℝ) - M0)|
      ≤ ∑ σ : (p : I) → Bool,
          |(∏ p : I, if σ p then (1 : ℝ) else -1) *
           ((((Tstar B T).filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))).card : ℝ) - M0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : (p : I) → Bool, (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail + Err) := by
        apply Finset.sum_le_sum
        intro σ _
        have hsgn : |∏ p : I, if σ p then (1 : ℝ) else -1| = 1 := by
          rw [Finset.abs_prod]
          apply Finset.prod_eq_one
          intro p _; cases σ p <;> norm_num
        rw [abs_mul, hsgn, one_mul]
        exact hterm σ
    _ = (2 : ℝ) ^ I.card * (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail + Err) := by
        simp [Fintype.card_fun]

/-- Cardinality upper bound on PairTuple I: |PairTuple I| <= Q_I / 2^|I|. -/
lemma card_pairTuple_le {I : Finset ℕ} (hI : ∀ p ∈ I, p.Prime ∧ p ≠ 2) :
    (Fintype.card (PairTuple I) : ℝ) ≤ ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ I.card := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ I.card := by positivity
  rw [le_div_iff₀ hpos]
  have hcard : (Fintype.card (PairTuple I) : ℝ) = ∏ p ∈ I, (halfCount p : ℝ) := by
    unfold PairTuple
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Nat.cast_prod]
    exact Finset.prod_coe_sort I (fun p => (halfCount p : ℝ))
  rw [hcard, mul_comm, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  push_cast
  apply Finset.prod_le_prod
  · intro _ _; positivity
  · intro p hp
    have h2m := two_mul_halfCount_add_one (hI p hp).1 (hI p hp).2
    have hle : 2 * halfCount p ≤ p ^ 2 := by omega
    exact_mod_cast hle

/-- Small-I sum-of-squares bound on sum_u Delta_{T*}(I; u)^2. -/
theorem sum_delta_sq_ap_le {X Q r t : ℕ} {B I : Finset ℕ}
    (hQ : 0 < Q) (hr : r < Q)
    (hB_odd : ∀ p ∈ B, p.Prime ∧ p ≠ 2)
    (hB_cop : ∀ p ∈ B, Nat.Coprime Q (p ^ 2))
    (hI_sub : I ⊆ B) (hI_ne : I.Nonempty) :
    (∑ u : PairTuple I, (deltaCount I (Tstar B ((Finset.Icc 1 X).filter (fun x => x % Q = r))) u) ^ 2) ≤
      2 * ((2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) * ((X : ℝ) / (Q : ℝ)) ^ 2 *
        (∑ j ∈ Finset.Ico (2 * t) ((B \ I).card + 1),
          (∑ p ∈ B \ I, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)) ^ 2 +
      2 * (2 : ℝ) ^ I.card * ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) *
        (((2 * t + 1 : ℕ) : ℝ) * (max 1 ((B \ I).card : ℝ)) ^ (2 * t + 1)) ^ 2 := by
  set QI := ∏ p ∈ I, p ^ 2
  set B1 := B \ I
  set Tail : ℝ := ∑ j ∈ Finset.Ico (2 * t) (B1.card + 1),
    (∑ p ∈ B1, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)
  set Err : ℝ := ((2 * t + 1 : ℕ) : ℝ) * (max 1 (B1.card : ℝ)) ^ (2 * t + 1)
  have hI_odd : ∀ p ∈ I, p.Prime ∧ p ≠ 2 := fun p hp => hB_odd p (hI_sub hp)
  have hQI_pos : (0 : ℝ) < (QI : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => pow_pos (hI_odd p hp).1.pos 2
  have hsq_u : ∀ u : PairTuple I,
      (deltaCount I (Tstar B ((Finset.Icc 1 X).filter (fun x => x % Q = r))) u) ^ 2 ≤
        (4 : ℝ) ^ I.card * (2 * (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail) ^ 2 + 2 * Err ^ 2) := by
    intro u
    have habs := abs_deltaCount_ap_le (X := X) (Q := Q) (r := r) (t := t) hQ hr hB_odd hB_cop hI_sub hI_ne u
    have hsq1 : (deltaCount I (Tstar B ((Finset.Icc 1 X).filter (fun x => x % Q = r))) u) ^ 2 ≤
        ((2 : ℝ) ^ I.card * (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail + Err)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h4 : ((2 : ℝ) ^ I.card) ^ 2 = (4 : ℝ) ^ I.card := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2ab : (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail + Err) ^ 2 ≤
        2 * (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail) ^ 2 + 2 * Err ^ 2 := by nlinarith [sq_nonneg (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail - Err)]
    rw [mul_pow, h4] at hsq1
    exact le_trans hsq1 (mul_le_mul_of_nonneg_left h2ab (by positivity))
  have hsum : (∑ u : PairTuple I, (deltaCount I (Tstar B ((Finset.Icc 1 X).filter (fun x => x % Q = r))) u) ^ 2) ≤
      ((QI : ℝ) / (2 : ℝ) ^ I.card) *
        ((4 : ℝ) ^ I.card * (2 * (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail) ^ 2 + 2 * Err ^ 2)) := by
    calc _ ≤ ∑ _u : PairTuple I,
            ((4 : ℝ) ^ I.card * (2 * (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail) ^ 2 + 2 * Err ^ 2)) :=
          Finset.sum_le_sum fun u _ => hsq_u u
      _ = (Fintype.card (PairTuple I) : ℝ) *
            ((4 : ℝ) ^ I.card * (2 * (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail) ^ 2 + 2 * Err ^ 2)) := by simp
      _ ≤ ((QI : ℝ) / (2 : ℝ) ^ I.card) *
            ((4 : ℝ) ^ I.card * (2 * (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail) ^ 2 + 2 * Err ^ 2)) :=
          mul_le_mul_of_nonneg_right (card_pairTuple_le hI_odd) (by positivity)
  have hsimp : ((QI : ℝ) / (2 : ℝ) ^ I.card) *
        ((4 : ℝ) ^ I.card * (2 * (((X : ℝ) / ((Q * QI : ℕ) : ℝ)) * Tail) ^ 2 + 2 * Err ^ 2)) =
      2 * ((2 : ℝ) ^ I.card / (QI : ℝ)) * ((X : ℝ) / (Q : ℝ)) ^ 2 * Tail ^ 2 +
      2 * (2 : ℝ) ^ I.card * (QI : ℝ) * Err ^ 2 := by
    have h2ne : (2 : ℝ) ^ I.card ≠ 0 := by positivity
    have hQne : (Q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hQ)
    have hQIne : (QI : ℝ) ≠ 0 := ne_of_gt hQI_pos
    have h4eq : (4 : ℝ) ^ I.card = (2 : ℝ) ^ I.card * (2 : ℝ) ^ I.card := by
      rw [← mul_pow]; norm_num
    rw [h4eq]
    push_cast
    field_simp [h2ne, hQne, hQIne]
    ring
  linarith

end Erdos1103
