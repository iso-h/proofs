import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Erdos1103.Defs
import Erdos1103.BrunSieve
import Erdos1103.AnalyticBounds
import Erdos1103.GreedyStep
import Erdos1103.CRTCounting

namespace Erdos1103

private lemma pow_add_ge_linear {X x : ℝ} (hX : 0 ≤ X) (hx : 0 ≤ x) (j : ℕ) :
    X ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * x * X ^ j ≤ (X + x) ^ (j + 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have h1 : (X + x) ^ (j + 2) = (X + x) * (X + x) ^ (j + 1) := by ring
    rw [h1]
    have hmul : (X + x) * (X ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * x * X ^ j) ≤
        (X + x) * (X + x) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hrem : 0 ≤ ((j + 1 : ℕ) : ℝ) * x ^ 2 * X ^ j := by positivity
    push_cast at hmul hrem ⊢
    nlinarith

/-- Elementary symmetric polynomial upper bound: ∑_{|S|=j} ∏_{p∈S} f(p) ≤ (∑ f)^j / j!. -/
theorem sum_powersetCard_prod_le (M : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ M, 0 ≤ f p) (j : ℕ) :
    (∑ S ∈ M.powersetCard j, ∏ p ∈ S, f p) ≤
      (∑ p ∈ M, f p) ^ j / (Nat.factorial j : ℝ) := by
  induction M using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j =>
      simp [Finset.powersetCard_empty]
  | insert a s ha ih =>
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : ∀ p ∈ s, 0 ≤ f p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hX_nn : 0 ≤ ∑ p ∈ s, f p := Finset.sum_nonneg hs_nn
    cases j with
    | zero => simp
    | succ j =>
      set P := (insert a s).powersetCard (j + 1)
      set P_in := P.filter (fun S => a ∈ S)
      set P_out := P.filter (fun S => a ∉ S)
      have hsplit : ∑ S ∈ P, ∏ p ∈ S, f p =
          (∑ S ∈ P_in, ∏ p ∈ S, f p) + (∑ S ∈ P_out, ∏ p ∈ S, f p) := by
        exact (Finset.sum_filter_add_sum_filter_not P (fun S => a ∈ S) (fun S => ∏ p ∈ S, f p)).symm
      have hP_out : P_out = s.powersetCard (j + 1) := by
        ext S
        simp only [P_out, P, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, hcard⟩, hna⟩
          refine ⟨?_, hcard⟩
          intro x hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hxs
          · exact absurd hx hna
          · exact hxs
        · rintro ⟨hsub, hcard⟩
          exact ⟨⟨Finset.Subset.trans hsub (Finset.subset_insert a s), hcard⟩, fun h => ha (hsub h)⟩
      have hP_in : P_in = (s.powersetCard j).image (insert a) := by
        ext S
        simp only [P_in, P, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
        constructor
        · rintro ⟨⟨hsub, hcard⟩, haS⟩
          refine ⟨S.erase a, ⟨?_, ?_⟩, Finset.insert_erase haS⟩
          · intro x hx
            have hxne := (Finset.mem_erase.mp hx).1
            have hxS := (Finset.mem_erase.mp hx).2
            rcases Finset.mem_insert.mp (hsub hxS) with rfl | hxs
            · exact absurd rfl hxne
            · exact hxs
          · rw [Finset.card_erase_of_mem haS, hcard]; simp
        · rintro ⟨T, ⟨hsub, hcard⟩, rfl⟩
          have haT : a ∉ T := fun h => ha (hsub h)
          refine ⟨⟨Finset.insert_subset_insert a hsub, ?_⟩, Finset.mem_insert_self a T⟩
          rw [Finset.card_insert_of_not_mem haT, hcard]
      have hinj : Set.InjOn (insert a) (s.powersetCard j : Set (Finset ℕ)) := by
        intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
        have ha₂ : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
        have h1 : (insert a T₁).erase a = T₁ := Finset.erase_insert ha₁
        have h2 : (insert a T₂).erase a = T₂ := Finset.erase_insert ha₂
        rw [← h1, ← h2, heq]
      have hsum_in : ∑ S ∈ P_in, ∏ p ∈ S, f p = f a * ∑ T ∈ s.powersetCard j, ∏ p ∈ T, f p := by
        rw [hP_in, Finset.sum_image hinj, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
        exact Finset.prod_insert haT
      rw [hsplit, hsum_in, hP_out, Finset.sum_insert ha]
      have ih1 := ih hs_nn (j + 1)
      have ih0 := ih hs_nn j
      have hfact : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfact_pos : (0 : ℝ) < (Nat.factorial (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hcomb : f a * ((∑ p ∈ s, f p) ^ j / (Nat.factorial j : ℝ)) +
          (∑ p ∈ s, f p) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) =
          ((∑ p ∈ s, f p) ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * f a * (∑ p ∈ s, f p) ^ j) /
            (Nat.factorial (j + 1) : ℝ) := by
        have hjne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfjne : (Nat.factorial j : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos j))
        rw [hfact]
        field_simp [hjne, hfjne]
        ring
      calc f a * (∑ T ∈ s.powersetCard j, ∏ p ∈ T, f p) + ∑ S ∈ s.powersetCard (j + 1), ∏ p ∈ S, f p
          ≤ f a * ((∑ p ∈ s, f p) ^ j / (Nat.factorial j : ℝ)) +
              (∑ p ∈ s, f p) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left ih0 ha_nn) ih1
        _ = ((∑ p ∈ s, f p) ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * f a * (∑ p ∈ s, f p) ^ j) /
              (Nat.factorial (j + 1) : ℝ) := hcomb
        _ ≤ (f a + ∑ p ∈ s, f p) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
            rw [add_comm (f a)]
            exact div_le_div_of_nonneg_right (pow_add_ge_linear hX_nn ha_nn j) hfact_pos.le

/-- Product expansion: ∏_{p ∈ M} (1 - g p) = ∑_{S ⊆ M} (-1)^|S| ∏_{p ∈ S} g p. -/
theorem prod_one_sub_eq_sum_powerset (M : Finset ℕ) (g : ℕ → ℝ) :
    (∏ p ∈ M, (1 - g p)) = ∑ S ∈ M.powerset, (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    set P := (insert a s).powerset
    have hsplit : ∑ S ∈ P, (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p =
        (∑ S ∈ P.filter (fun S => a ∈ S), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) +
        (∑ S ∈ P.filter (fun S => a ∉ S), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) := by
      exact (Finset.sum_filter_add_sum_filter_not P (fun S => a ∈ S) _).symm
    have hP_out : P.filter (fun S => a ∉ S) = s.powerset := by
      ext S
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hna⟩ x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hxs
        · exact absurd hx hna
        · exact hxs
      · intro hsub
        exact ⟨Finset.Subset.trans hsub (Finset.subset_insert a s), fun h => ha (hsub h)⟩
    have hP_in : P.filter (fun S => a ∈ S) = s.powerset.image (insert a) := by
      ext S
      simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hsub, haS⟩
        refine ⟨S.erase a, ?_, Finset.insert_erase haS⟩
        intro x hx
        have hxne := (Finset.mem_erase.mp hx).1
        rcases Finset.mem_insert.mp (hsub (Finset.mem_erase.mp hx).2) with rfl | hxs
        · exact absurd rfl hxne
        · exact hxs
      · rintro ⟨T, hsub, rfl⟩
        exact ⟨Finset.insert_subset_insert a hsub, Finset.mem_insert_self a T⟩
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have ha₁ : a ∉ T₁ := fun h => ha ((Finset.mem_powerset.mp hT₁) h)
      have ha₂ : a ∉ T₂ := fun h => ha ((Finset.mem_powerset.mp hT₂) h)
      have h1 : (insert a T₁).erase a = T₁ := Finset.erase_insert ha₁
      have h2 : (insert a T₂).erase a = T₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, heq]
    have hsum_in : ∑ S ∈ P.filter (fun S => a ∈ S), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p =
        -g a * ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p := by
      rw [hP_in, Finset.sum_image hinj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      have haT : a ∉ T := fun h => ha ((Finset.mem_powerset.mp hT) h)
      rw [Finset.card_insert_of_not_mem haT, Finset.prod_insert haT, pow_succ]
      ring
    rw [hsplit, hsum_in, hP_out]
    ring

/-- Elementary product lower bound: ∏ (1 - g p) ≥ exp(-2 ∑ g p) when 0 ≤ g p ≤ 1/2. -/
theorem prod_one_sub_ge_exp_neg_two_sum (M : Finset ℕ) (g : ℕ → ℝ)
    (hg0 : ∀ p ∈ M, 0 ≤ g p) (hg1 : ∀ p ∈ M, g p ≤ 1 / 2) :
    Real.exp (-2 * ∑ p ∈ M, g p) ≤ ∏ p ∈ M, (1 - g p) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro _ _; exact (Real.exp_pos _).le
  · intro p hp
    have h0 := hg0 p hp
    have h1 := hg1 p hp
    have hexp : 1 + 2 * g p ≤ Real.exp (2 * g p) := by linarith [Real.add_one_le_exp (2 * g p)]
    have hprod : 1 ≤ Real.exp (2 * g p) * (1 - g p) := by
      have h1sub : 0 ≤ 1 - g p := by linarith
      calc (1 : ℝ) ≤ (1 + 2 * g p) * (1 - g p) := by nlinarith
        _ ≤ Real.exp (2 * g p) * (1 - g p) := mul_le_mul_of_nonneg_right hexp h1sub
    have hpos : 0 < Real.exp (2 * g p) := Real.exp_pos _
    rw [show -2 * g p = -(2 * g p) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
    linarith

private lemma sum_half_pow_le_two (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) ≤ 2 := by
  have h : (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Elementary tail bound on ∑_{j=K}^{N} μ^j / j! ≤ (1/4) * exp(-2μ) whenever 6μ + 2 ≤ K. -/
theorem sum_pow_div_fact_Ico_le {μ : ℝ} (hμ : 0 ≤ μ) {K N : ℕ}
    (hK : 6 * μ + 2 ≤ (K : ℝ)) :
    (∑ j ∈ Finset.Ico K (N + 1), μ ^ j / (Nat.factorial j : ℝ)) ≤
      (1 / 4 : ℝ) * Real.exp (-2 * μ) := by
  have he1_lo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he1_hi : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have he2_lo : (4 : ℝ) ≤ Real.exp 2 := by nlinarith
  have he2_hi : Real.exp 2 < 9 := by nlinarith [Real.exp_pos (1 : ℝ)]
  have heneg2_le : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    rw [div_le_iff₀ hpos]
    linarith
  have hterm : ∀ j : ℕ, μ ^ j / (Nat.factorial j : ℝ) ≤
      Real.exp (Real.exp 2 * μ) * (Real.exp (-2)) ^ j := by
    intro j
    have hu : 0 ≤ Real.exp 2 * μ := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu (j + 1)
    have hsingle : (Real.exp 2 * μ) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (Real.exp 2 * μ) := by
      refine le_trans ?_ hsum
      exact Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))
    have hmul : (Real.exp 2 * μ) ^ j = (Real.exp 2) ^ j * μ ^ j := mul_pow _ _ j
    rw [hmul, mul_div_assoc] at hsingle
    have hinv : (Real.exp (-2)) ^ j = ((Real.exp 2) ^ j)⁻¹ := by
      rw [Real.exp_neg, inv_pow]
    rw [hinv, mul_comm (Real.exp _), ← div_eq_inv_mul]
    have hpos : (0 : ℝ) < (Real.exp 2) ^ j := by positivity
    rw [le_div_iff₀ hpos]
    linarith
  have h1 : (∑ j ∈ Finset.Ico K (N + 1), μ ^ j / (Nat.factorial j : ℝ)) ≤
      Real.exp (Real.exp 2 * μ) * ∑ j ∈ Finset.Ico K (N + 1), (Real.exp (-2)) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm j
  have h2 : ∑ j ∈ Finset.Ico K (N + 1), (Real.exp (-2)) ^ j ≤ 2 * Real.exp (-2 * (K : ℝ)) := by
    by_cases hKN : K ≤ N + 1
    · have hbij : ∑ j ∈ Finset.Ico K (N + 1), (Real.exp (-2)) ^ j =
          ∑ i ∈ Finset.range (N + 1 - K), (Real.exp (-2)) ^ (K + i) := by
        apply Finset.sum_nbij (fun j => j - K)
        · intro j hj
          have hj1 := Finset.mem_Ico.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1i := Finset.mem_Ico.mp hj₁
          have h2i := Finset.mem_Ico.mp hj₂
          omega
        · intro i hi
          have hi1 := Finset.mem_range.mp hi
          refine ⟨K + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hj1 := Finset.mem_Ico.mp hj
          congr 1; omega
      rw [hbij]
      have hfac : ∑ i ∈ Finset.range (N + 1 - K), (Real.exp (-2)) ^ (K + i) =
          (Real.exp (-2)) ^ K * ∑ i ∈ Finset.range (N + 1 - K), (Real.exp (-2)) ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add]
      rw [hfac]
      have hpow_eq : (Real.exp (-2)) ^ K = Real.exp (-2 * (K : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow_eq]
      have hsum_le : ∑ i ∈ Finset.range (N + 1 - K), (Real.exp (-2)) ^ i ≤ 2 := by
        calc ∑ i ∈ Finset.range (N + 1 - K), (Real.exp (-2)) ^ i
            ≤ ∑ i ∈ Finset.range (N + 1 - K), (1 / 2 : ℝ) ^ i := by
              apply Finset.sum_le_sum
              intro i _
              exact pow_le_pow_left₀ (Real.exp_pos _).le heneg2_le i
          _ ≤ 2 := sum_half_pow_le_two _
      nlinarith [Real.exp_pos (-2 * (K : ℝ))]
    · have hempty : Finset.Ico K (N + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  have h3 : Real.exp (Real.exp 2 * μ) * (2 * Real.exp (-2 * (K : ℝ))) ≤
      (1 / 4 : ℝ) * Real.exp (-2 * μ) := by
    have he4_lo : (16 : ℝ) ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith
    have hexp_le : Real.exp (Real.exp 2 * μ + (-2 * (K : ℝ))) ≤ Real.exp (-2 * μ - 4) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsplit : Real.exp (-2 * μ - 4) = Real.exp (-2 * μ) / Real.exp 4 := by
      rw [Real.exp_sub]
    calc Real.exp (Real.exp 2 * μ) * (2 * Real.exp (-2 * (K : ℝ)))
        = 2 * Real.exp (Real.exp 2 * μ + (-2 * (K : ℝ))) := by rw [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-2 * μ - 4) := by linarith
      _ = 2 * (Real.exp (-2 * μ) / Real.exp 4) := by rw [hsplit]
      _ ≤ 2 * (Real.exp (-2 * μ) / 16) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) he4_lo
      _ ≤ (1 / 4 : ℝ) * Real.exp (-2 * μ) := by linarith [Real.exp_pos (-2 * μ)]
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h3)

/-- Partition sum over powerset subsets of size < K by cardinality. -/
lemma sum_powerset_filter_lt_eq (M : Finset ℕ) (K : ℕ) (h : Finset ℕ → ℝ) :
    (∑ S ∈ M.powerset.filter (fun S => S.card < K), h S) =
      ∑ j ∈ Finset.range K, ∑ S ∈ M.powersetCard j, h S := by
  have hbi : M.powerset.filter (fun S => S.card < K) =
      (Finset.range K).biUnion (fun j => M.powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hlt⟩; exact ⟨S.card, hlt, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, hj⟩
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint (fun j => M.powersetCard j) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (c1.symm.trans c2)
  rw [hbi, Finset.sum_biUnion hdisj]

/-- Partition sum over powerset subsets of size ≥ K by cardinality. -/
lemma sum_powerset_filter_ge_eq (M : Finset ℕ) (K : ℕ) (h : Finset ℕ → ℝ) :
    (∑ S ∈ M.powerset.filter (fun S => ¬ S.card < K), h S) =
      ∑ j ∈ Finset.Ico K (M.card + 1), ∑ S ∈ M.powersetCard j, h S := by
  have hbi : M.powerset.filter (fun S => ¬ S.card < K) =
      (Finset.Ico K (M.card + 1)).biUnion (fun j => M.powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_Ico, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hge⟩
      have hle : S.card ≤ M.card := Finset.card_le_card hsub
      exact ⟨S.card, ⟨by omega, by omega⟩, hsub, rfl⟩
    · rintro ⟨j, ⟨hge, _⟩, hsub, rfl⟩
      exact ⟨hsub, by omega⟩
  have hdisj : (Finset.Ico K (M.card + 1) : Set ℕ).PairwiseDisjoint (fun j => M.powersetCard j) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (c1.symm.trans c2)
  rw [hbi, Finset.sum_biUnion hdisj]

/-- Brun main-term approximation: |T(K) - W| ≤ (1/4) * W whenever 6μ + 2 ≤ K. -/
theorem brun_main_term_approx (M : Finset ℕ) (g : ℕ → ℝ) (K : ℕ)
    (hg0 : ∀ p ∈ M, 0 ≤ g p) (hg1 : ∀ p ∈ M, g p ≤ 1 / 2)
    (hK : 6 * (∑ p ∈ M, g p) + 2 ≤ (K : ℝ)) :
    |(∑ S ∈ M.powerset.filter (fun S => S.card < K), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) -
        (∏ p ∈ M, (1 - g p))| ≤
      (1 / 4 : ℝ) * (∏ p ∈ M, (1 - g p)) := by
  rw [prod_one_sub_eq_sum_powerset]
  have hsplit := (Finset.sum_filter_add_sum_filter_not M.powerset (fun S => S.card < K)
    (fun S => (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p)).symm
  have hdiff : (∑ S ∈ M.powerset.filter (fun S => S.card < K), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) -
      (∑ S ∈ M.powerset, (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) =
      -(∑ S ∈ M.powerset.filter (fun S => ¬ S.card < K), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) := by
    linarith
  rw [hdiff, abs_neg]
  have habs : |∑ S ∈ M.powerset.filter (fun S => ¬ S.card < K), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p| ≤
      ∑ S ∈ M.powerset.filter (fun S => ¬ S.card < K), ∏ p ∈ S, g p := by
    calc |∑ S ∈ M.powerset.filter (fun S => ¬ S.card < K), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p|
        ≤ ∑ S ∈ M.powerset.filter (fun S => ¬ S.card < K), |(-1 : ℝ) ^ S.card * ∏ p ∈ S, g p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ M.powerset.filter (fun S => ¬ S.card < K), ∏ p ∈ S, g p := by
          apply Finset.sum_congr rfl
          intro S hS
          have hsub : S ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hnn : 0 ≤ ∏ p ∈ S, g p := Finset.prod_nonneg fun p hp => hg0 p (hsub hp)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn]
  have hμ : 0 ≤ ∑ p ∈ M, g p := Finset.sum_nonneg hg0
  calc |∑ S ∈ M.powerset.filter (fun S => ¬ S.card < K), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p|
      ≤ ∑ S ∈ M.powerset.filter (fun S => ¬ S.card < K), ∏ p ∈ S, g p := habs
    _ = ∑ j ∈ Finset.Ico K (M.card + 1), ∑ S ∈ M.powersetCard j, ∏ p ∈ S, g p :=
        sum_powerset_filter_ge_eq M K (fun S => ∏ p ∈ S, g p)
    _ ≤ ∑ j ∈ Finset.Ico K (M.card + 1), (∑ p ∈ M, g p) ^ j / (Nat.factorial j : ℝ) :=
        Finset.sum_le_sum fun j _ => sum_powersetCard_prod_le M g hg0 j
    _ ≤ (1 / 4 : ℝ) * Real.exp (-2 * ∑ p ∈ M, g p) := sum_pow_div_fact_Ico_le hμ hK
    _ ≤ (1 / 4 : ℝ) * (∏ p ∈ M, (1 - g p)) := by
        rw [← prod_one_sub_eq_sum_powerset]
        exact mul_le_mul_of_nonneg_left (prod_one_sub_ge_exp_neg_two_sum M g hg0 hg1) (by norm_num)

/-- Bound on Brun error sum ∑_{|S|<K} ∏_{p∈S} f(p) ≤ K * B^K. -/
theorem brun_error_sum_le (M : Finset ℕ) (f : ℕ → ℝ) (K : ℕ) {B : ℝ}
    (hf : ∀ p ∈ M, 0 ≤ f p) (hB1 : 1 ≤ B) (hsum : (∑ p ∈ M, f p) ≤ B) :
    (∑ S ∈ M.powerset.filter (fun S => S.card < K), ∏ p ∈ S, f p) ≤ (K : ℝ) * B ^ K := by
  rw [sum_powerset_filter_lt_eq]
  have hnn : 0 ≤ ∑ p ∈ M, f p := Finset.sum_nonneg hf
  calc ∑ j ∈ Finset.range K, ∑ S ∈ M.powersetCard j, ∏ p ∈ S, f p
      ≤ ∑ j ∈ Finset.range K, (∑ p ∈ M, f p) ^ j / (Nat.factorial j : ℝ) :=
        Finset.sum_le_sum fun j _ => sum_powersetCard_prod_le M f hf j
    _ ≤ ∑ j ∈ Finset.range K, B ^ j / (Nat.factorial j : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hsum j) (Nat.cast_nonneg _)
    _ ≤ (K : ℝ) * B ^ K := sum_pow_div_fact_le_mul_pow hB1 K

/-- Band 1 Brun lower bound on surviving candidates in smallSafePool. -/
theorem brun_band1_lower {z₁ X r : ℕ} {A A₀ M₁ : Finset ℕ} {B : ℝ}
    (hz : 2 ≤ z₁) (hM₁_prime : ∀ p ∈ M₁, p.Prime) (hM₁_disj : Disjoint (primesUpTo z₁) M₁)
    (hg1 : ∀ p ∈ M₁, ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 2)
    (hK : 6 * (∑ p ∈ M₁, ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2) + 2 ≤ ((2 * r : ℕ) : ℝ))
    (hB1 : 1 ≤ B) (hBsum : (∑ p ∈ M₁, ((badResModSq p A₀).card : ℝ)) ≤ B)
    [∀ p x, Decidable (BadPrime p A₀ x)] :
    (3 / 4 : ℝ) * safePoolDensity z₁ A * (X : ℝ) *
        (∏ p ∈ M₁, (1 - ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2)) -
      safePoolDensity z₁ A * (primorialSq z₁ : ℝ) * ((2 * r : ℕ) : ℝ) * B ^ (2 * r) ≤
    (((smallSafePool z₁ X A).filter (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℝ) := by
  set g : ℕ → ℝ := fun p => ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2
  set W := ∏ p ∈ M₁, (1 - g p)
  set δ := safePoolDensity z₁ A
  have hδ_nn : 0 ≤ δ := by
    unfold δ safePoolDensity
    apply div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbrun_int := brun_avg_lower (smallSafePool z₁ X A) M₁ A₀ r
  have hbrun : (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r),
      (-1 : ℝ) ^ S.card * (((smallSafePool z₁ X A).filter (fun x => ∀ p ∈ S, BadPrime p A₀ x)).card : ℝ)) ≤
      (((smallSafePool z₁ X A).filter (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℝ) := by
    have hcast : ((∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r),
        (-1 : ℤ) ^ S.card * (((smallSafePool z₁ X A).filter (fun x => ∀ p ∈ S, BadPrime p A₀ x)).card : ℤ) : ℤ) : ℝ) ≤
        ((((smallSafePool z₁ X A).filter (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℤ) : ℝ) := by
      exact_mod_cast hbrun_int
    push_cast at hcast
    exact hcast
  have hsplit : (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r),
      δ * (∏ p ∈ S, g p) * (X : ℝ) * (-1 : ℝ) ^ S.card) -
      (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r),
      δ * (primorialSq z₁ : ℝ) * (∏ p ∈ S, ((badResModSq p A₀).card : ℝ))) ≤
      ∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r),
      (-1 : ℝ) ^ S.card * (((smallSafePool z₁ X A).filter (fun x => ∀ p ∈ S, BadPrime p A₀ x)).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro S hS
    have hsub : S ⊆ M₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have happrox := card_smallSafePool_filter_bad_approx (X := X) (A := A) (A₀ := A₀) hz
      (fun p hp => hM₁_prime p (hsub hp)) (Finset.disjoint_of_subset_right hsub hM₁_disj)
    have habs := abs_le.mp happrox
    rcases Nat.even_or_odd S.card with he | ho
    · rw [he.neg_one_pow]; linarith
    · rw [ho.neg_one_pow]; linarith
  have hmain_eq : (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r),
      δ * (∏ p ∈ S, g p) * (X : ℝ) * (-1 : ℝ) ^ S.card) =
      δ * (X : ℝ) * (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _; ring
  have hmain_approx := brun_main_term_approx M₁ g (2 * r) (fun p _ => by positivity) hg1 hK
  have hmain_ge : (3 / 4 : ℝ) * W ≤
      ∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p := by
    have := (abs_le.mp hmain_approx).1
    linarith
  have herr_le : (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r),
      δ * (primorialSq z₁ : ℝ) * (∏ p ∈ S, ((badResModSq p A₀).card : ℝ))) ≤
      δ * (primorialSq z₁ : ℝ) * ((2 * r : ℕ) : ℝ) * B ^ (2 * r) := by
    rw [← Finset.mul_sum, mul_assoc (δ * _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact brun_error_sum_le M₁ (fun p => ((badResModSq p A₀).card : ℝ)) (2 * r)
      (fun _ _ => Nat.cast_nonneg _) hB1 hBsum
  have hmain_mul : (3 / 4 : ℝ) * δ * (X : ℝ) * W ≤
      δ * (X : ℝ) * (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) := by
    have := mul_le_mul_of_nonneg_left hmain_ge (show 0 ≤ δ * (X : ℝ) by positivity)
    linarith
  linarith

/-- Band 2 Brun upper bound for a single prime q ∉ primesUpTo z₁ ∪ M₁. -/
theorem brun_band2_upper_single {z₁ X r q : ℕ} {A A₀ M₁ : Finset ℕ} {B : ℝ}
    (hz : 2 ≤ z₁) (hq_prime : q.Prime) (hq_not_z1 : q ∉ primesUpTo z₁) (hq_not_M1 : q ∉ M₁)
    (hM₁_prime : ∀ p ∈ M₁, p.Prime) (hM₁_disj : Disjoint (primesUpTo z₁) M₁)
    (hg1 : ∀ p ∈ M₁, ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 2)
    (hK : 6 * (∑ p ∈ M₁, ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2) + 2 ≤ ((2 * r : ℕ) : ℝ))
    (hB1 : 1 ≤ B) (hBsum : (∑ p ∈ M₁, ((badResModSq p A₀).card : ℝ)) ≤ B)
    [∀ p x, Decidable (BadPrime p A₀ x)] :
    ((((smallSafePool z₁ X A).filter (fun x => BadPrime q A₀ x)).filter
        (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℝ) ≤
    (5 / 4 : ℝ) * safePoolDensity z₁ A * (X : ℝ) *
        (∏ p ∈ M₁, (1 - ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2)) *
        (((badResModSq q A₀).card : ℝ) / (q : ℝ) ^ 2) +
      safePoolDensity z₁ A * (primorialSq z₁ : ℝ) * ((badResModSq q A₀).card : ℝ) *
        ((2 * r + 1 : ℕ) : ℝ) * B ^ (2 * r + 1) := by
  set g : ℕ → ℝ := fun p => ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2
  set W := ∏ p ∈ M₁, (1 - g p)
  set δ := safePoolDensity z₁ A
  set Pq := (smallSafePool z₁ X A).filter (fun x => BadPrime q A₀ x)
  have hδ_nn : 0 ≤ δ := by
    unfold δ safePoolDensity
    apply div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbrun_int := brun_avg_upper Pq M₁ A₀ r
  have hbrun : ((Pq.filter (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℝ) ≤
      ∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1),
      (-1 : ℝ) ^ S.card * ((Pq.filter (fun x => ∀ p ∈ S, BadPrime p A₀ x)).card : ℝ) := by
    have hcast : (((Pq.filter (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℤ) : ℝ) ≤
        ((∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1),
        (-1 : ℤ) ^ S.card * ((Pq.filter (fun x => ∀ p ∈ S, BadPrime p A₀ x)).card : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hbrun_int
    push_cast at hcast
    exact hcast
  have hsplit : (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1),
      (-1 : ℝ) ^ S.card * ((Pq.filter (fun x => ∀ p ∈ S, BadPrime p A₀ x)).card : ℝ)) ≤
      (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1),
      δ * (g q * ∏ p ∈ S, g p) * (X : ℝ) * (-1 : ℝ) ^ S.card) +
      (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1),
      δ * (primorialSq z₁ : ℝ) * (((badResModSq q A₀).card : ℝ) * ∏ p ∈ S, ((badResModSq p A₀).card : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    have hsub : S ⊆ M₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hqS : q ∉ S := fun h => hq_not_M1 (hsub h)
    have hfilt : Pq.filter (fun x => ∀ p ∈ S, BadPrime p A₀ x) =
        (smallSafePool z₁ X A).filter (fun x => ∀ p ∈ insert q S, BadPrime p A₀ x) := by
      ext x
      simp only [Pq, Finset.mem_filter, Finset.mem_insert]
      tauto
    rw [hfilt]
    have hins_prime : ∀ p ∈ insert q S, p.Prime := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact hq_prime
      · exact hM₁_prime p (hsub hpS)
    have hins_disj : Disjoint (primesUpTo z₁) (insert q S) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨hq_not_z1, Finset.disjoint_of_subset_right hsub hM₁_disj⟩
    have happrox := card_smallSafePool_filter_bad_approx (X := X) (A := A) (A₀ := A₀) hz hins_prime hins_disj
    rw [Finset.prod_insert hqS, Finset.prod_insert hqS] at happrox
    have habs := abs_le.mp happrox
    rcases Nat.even_or_odd S.card with he | ho
    · rw [he.neg_one_pow]; linarith
    · rw [ho.neg_one_pow]; linarith
  have hmain_eq : (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1),
      δ * (g q * ∏ p ∈ S, g p) * (X : ℝ) * (-1 : ℝ) ^ S.card) =
      δ * (X : ℝ) * g q * (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _; ring
  have hK1 : 6 * (∑ p ∈ M₁, g p) + 2 ≤ ((2 * r + 1 : ℕ) : ℝ) := by
    push_cast at hK ⊢; linarith
  have hmain_approx := brun_main_term_approx M₁ g (2 * r + 1) (fun p _ => by positivity) hg1 hK1
  have hmain_le : (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) ≤
      (5 / 4 : ℝ) * W := by
    have := (abs_le.mp hmain_approx).2
    linarith
  have herr_le : (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1),
      δ * (primorialSq z₁ : ℝ) * (((badResModSq q A₀).card : ℝ) * ∏ p ∈ S, ((badResModSq p A₀).card : ℝ))) ≤
      δ * (primorialSq z₁ : ℝ) * ((badResModSq q A₀).card : ℝ) * ((2 * r + 1 : ℕ) : ℝ) * B ^ (2 * r + 1) := by
    have hfac : (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1),
        δ * (primorialSq z₁ : ℝ) * (((badResModSq q A₀).card : ℝ) * ∏ p ∈ S, ((badResModSq p A₀).card : ℝ))) =
        δ * (primorialSq z₁ : ℝ) * ((badResModSq q A₀).card : ℝ) *
          (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1), ∏ p ∈ S, ((badResModSq p A₀).card : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _; ring
    rw [hfac, mul_assoc (δ * _ * _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact brun_error_sum_le M₁ (fun p => ((badResModSq p A₀).card : ℝ)) (2 * r + 1)
      (fun _ _ => Nat.cast_nonneg _) hB1 hBsum
  have hmain_mul : δ * (X : ℝ) * g q * (∑ S ∈ M₁.powerset.filter (fun S => S.card < 2 * r + 1),
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) ≤ (5 / 4 : ℝ) * δ * (X : ℝ) * W * g q := by
    have := mul_le_mul_of_nonneg_left hmain_le (show 0 ≤ δ * (X : ℝ) * g q by positivity)
    linarith
  linarith

end Erdos1103
