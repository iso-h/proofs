import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Erdos1103.Defs
import Erdos1103.HalfSets
import Erdos1103.APVariance
import Erdos1103.EpochStep

namespace Erdos1103

/-- Target open growth rate: |f(N) ∩ [0, N]| >= c * (log N)^2 * log(log N) for all large N. -/
def AsymptoticLogSqLogLog (f : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) ≤
      (((Finset.range (N + 1)).filter (fun n => ∃ i, f i = n)).card : ℝ)

/-- Equivalent inverse growth rate: f(j) <= exp(C * sqrt(j / log j)) for all j >= 2. -/
def SubExpSqrtDivLogGrowth (f : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j →
    (f j : ℝ) ≤ Real.exp (C * Real.sqrt ((j : ℝ) / Real.log (j : ℝ)))

/-- Strictly increasing enumeration of any unbounded subset S of ℕ. -/
private noncomputable def enumSet (S : Set ℕ) (hS : ∀ n, ∃ x, x ∈ S ∧ n ≤ x) : ℕ → ℕ
  | 0 => by classical exact Nat.find (hS 0)
  | k + 1 => by classical exact Nat.find (hS (enumSet S hS k + 1))

private lemma enumSet_mem (S : Set ℕ) (hS : ∀ n, ∃ x, x ∈ S ∧ n ≤ x) (k : ℕ) :
    enumSet S hS k ∈ S := by
  classical
  cases k with
  | zero => exact (Nat.find_spec (hS 0)).1
  | succ k => exact (Nat.find_spec (hS (enumSet S hS k + 1))).1

private lemma enumSet_strictMono (S : Set ℕ) (hS : ∀ n, ∃ x, x ∈ S ∧ n ≤ x) :
    StrictMono (enumSet S hS) := by
  classical
  apply strictMono_nat_of_lt_succ
  intro k
  have h := (Nat.find_spec (hS (enumSet S hS k + 1))).2
  change enumSet S hS k < Nat.find (hS (enumSet S hS k + 1))
  omega

private lemma enumSet_surj (S : Set ℕ) (hS : ∀ n, ∃ x, x ∈ S ∧ n ≤ x) {a : ℕ} (ha : a ∈ S) :
    ∃ k : ℕ, enumSet S hS k = a := by
  classical
  have hex : ∃ k : ℕ, a ≤ enumSet S hS k := ⟨a, (enumSet_strictMono S hS).id_le a⟩
  set k := Nat.find hex
  have hle : a ≤ enumSet S hS k := Nat.find_spec hex
  cases hk : k with
  | zero =>
    have h0 : enumSet S hS 0 ≤ a := by
      by_contra hgt
      exact Nat.find_min (hS 0) (Nat.lt_of_not_ge hgt) ⟨ha, Nat.zero_le a⟩
    rw [hk] at hle
    exact ⟨0, by omega⟩
  | succ m =>
    have hlt : enumSet S hS m < a := by
      have hnot := Nat.find_min hex (show m < k by omega)
      omega
    have h1 : enumSet S hS (m + 1) ≤ a := by
      by_contra hgt
      exact Nat.find_min (hS (enumSet S hS m + 1)) (Nat.lt_of_not_ge hgt) ⟨ha, by omega⟩
    rw [hk] at hle
    exact ⟨m + 1, by omega⟩

private lemma strictMono_le_of_finset_card_gt {f : ℕ → ℕ} (hf : StrictMono f)
    {A : Finset ℕ} {j X : ℕ} (hsub : ∀ a ∈ A, ∃ i, f i = a)
    (hX : ∀ a ∈ A, a ≤ X) (hcard : j < A.card) :
    f j ≤ X := by
  by_contra hgt
  have hlt : X < f j := Nat.lt_of_not_ge hgt
  have hAsub : A ⊆ (Finset.range j).image f := by
    intro a ha
    rcases hsub a ha with ⟨i, rfl⟩
    have hfi_lt : f i < f j := lt_of_le_of_lt (hX (f i) ha) hlt
    have hij : i < j := hf.lt_iff_lt.mp hfi_lt
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hij, rfl⟩
  have hc : A.card ≤ j := by
    calc A.card ≤ ((Finset.range j).image f).card := Finset.card_le_card hAsub
      _ ≤ (Finset.range j).card := Finset.card_image_le
      _ = j := Finset.card_range j
  omega

private noncomputable def chainEpoch {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0)
    {ω : (p : ℕ) → HalfChoice p} (hgood : ∀ m, EpochGood L0 m ω) :
    (m : ℕ) → { A : Finset ℕ // A.card = epochK L0 m ∧ EpochInv L0 ω m A }
  | 0 =>
    let hEx := epoch_fill hL0 (hgood 0) (epochInv_empty (L0 := L0) (ω := ω))
    ⟨Classical.choose hEx, (Classical.choose_spec hEx).2.1, (Classical.choose_spec hEx).2.2⟩
  | m + 1 =>
    let prev := chainEpoch hL0 hgood m
    let hEx := epoch_fill hL0 (hgood (m + 1)) (epochInv_advance hL0 prev.2.2)
    ⟨Classical.choose hEx, (Classical.choose_spec hEx).2.1, (Classical.choose_spec hEx).2.2⟩

private lemma chainEpoch_subset {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0)
    {ω : (p : ℕ) → HalfChoice p} (hgood : ∀ m, EpochGood L0 m ω)
    {m n : ℕ} (hmn : m ≤ n) :
    (chainEpoch hL0 hgood m).1 ⊆ (chainEpoch hL0 hgood n).1 := by
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | @step k hmk ih =>
    exact Finset.Subset.trans ih
      (Classical.choose_spec (epoch_fill hL0 (hgood (k + 1))
        (epochInv_advance hL0 (chainEpoch hL0 hgood k).2.2))).1

private lemma epochK_ge_half {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) (m : ℕ) :
    (epochL L0 m) ^ 2 * Real.log (epochL L0 m) / (2 * (10 ^ 10 : ℝ)) ≤ (epochK L0 m : ℝ) := by
  have hLm := epochL_ge hL0 m
  have hlog20 := log_ge_twenty hLm
  have hlo := le_of_lt (Nat.sub_one_lt_floor ((epochL L0 m) ^ 2 * Real.log (epochL L0 m) / (10 ^ 10 : ℝ)))
  have hge2 : (2 : ℝ) ≤ (epochL L0 m) ^ 2 * Real.log (epochL L0 m) / (10 ^ 10 : ℝ) := by nlinarith
  linarith

/--
Main unconditional theorem for Erdos Problem #1103 (resolving van Doorn & Tao open target):
There exists a strictly increasing infinite sequence f : ℕ → ℕ with squarefree pairwise sums
(including diagonal sums 2 * f(i)) such that:
  1. |f(ℕ) ∩ [0, N]| >= c * (log N)^2 * log(log N) for all sufficiently large N;
  2. f(j) <= exp(C * sqrt(j / log j)) for all j >= 2.
-/
theorem erdos_1103_logSq_logLog :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Function.Injective f ∧ HasSquarefreeSumsSeq f ∧
      AsymptoticLogSqLogLog f ∧ SubExpSqrtDivLogGrowth f := by
  classical
  let L0 : ℝ := (10 ^ 12 : ℝ)
  have hL0 : (10 ^ 12 : ℝ) ≤ L0 := le_rfl
  rcases exists_eternal_good_config hL0 with ⟨ω, hgood⟩
  let A : ℕ → Finset ℕ := fun m => (chainEpoch hL0 hgood m).1
  have hA_card : ∀ m, (A m).card = epochK L0 m := fun m => (chainEpoch hL0 hgood m).2.1
  have hA_inv : ∀ m, EpochInv L0 ω m (A m) := fun m => (chainEpoch hL0 hgood m).2.2
  have hA_mono : ∀ {m n}, m ≤ n → A m ⊆ A n := fun h => chainEpoch_subset hL0 hgood h
  let S : Set ℕ := {x | ∃ m, x ∈ A m}
  have hK_gt : ∀ m, m < epochK L0 m := by
    intro m
    have hLm := epochL_ge hL0 m
    have hlog20 := log_ge_twenty hLm
    have h2m : (m + 1 : ℕ) ≤ 2 ^ m := Nat.lt_two_pow_self
    have h2mr : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m
    have hLeq : epochL L0 m = (2 : ℝ) ^ m * L0 := rfl
    have hkh := epochK_ge_half hL0 m
    have hmr : ((m + 1 : ℕ) : ℝ) ≤ (epochK L0 m : ℝ) := by nlinarith
    have hm_le : m + 1 ≤ epochK L0 m := by exact_mod_cast hmr
    omega
  have hS_unb : ∀ n, ∃ x, x ∈ S ∧ n ≤ x := by
    intro n
    by_contra hnone
    push_neg at hnone
    have hsub : A n ⊆ Finset.range n := by
      intro x hx
      exact Finset.mem_range.mpr (hnone x ⟨n, hx⟩)
    have hc : (A n).card ≤ n := le_trans (Finset.card_le_card hsub) (by simp)
    have hlt := hK_gt n
    rw [hA_card n] at hc
    omega
  let f : ℕ → ℕ := enumSet S hS_unb
  have hf_mono : StrictMono f := enumSet_strictMono S hS_unb
  have hf_inj : Function.Injective f := hf_mono.injective
  have hf_mem : ∀ i, f i ∈ S := enumSet_mem S hS_unb
  have hf_surj : ∀ {a}, a ∈ S → ∃ i, f i = a := fun ha => enumSet_surj S hS_unb ha
  have hf_sqfree : HasSquarefreeSumsSeq f := by
    intro i j
    rcases hf_mem i with ⟨m1, hm1⟩
    rcases hf_mem j with ⟨m2, hm2⟩
    let m := max m1 m2
    have hi : f i ∈ A m := hA_mono (le_max_left m1 m2) hm1
    have hj : f j ∈ A m := hA_mono (le_max_right m1 m2) hm2
    exact (hA_inv m).1 (f i) hi (f j) hj
  have hX_gt : ∀ n, n < epochX L0 n := by
    intro n
    have h2n : (n + 1 : ℕ) ≤ 2 ^ n := Nat.lt_two_pow_self
    have h2nr : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2n
    have hLeq : epochL L0 n = (2 : ℝ) ^ n * L0 := rfl
    have hexp := Real.add_one_le_exp (epochL L0 n)
    have hlo := le_of_lt (Nat.sub_one_lt_floor (Real.exp (epochL L0 n)))
    have hnr : ((n + 1 : ℕ) : ℝ) ≤ (epochX L0 n : ℝ) := by push_cast at h2nr ⊢; nlinarith
    have hn_le : n + 1 ≤ epochX L0 n := by exact_mod_cast hnr
    omega
  have hf_asymp : AsymptoticLogSqLogLog f := by
    refine ⟨1 / (16 * (10 ^ 10 : ℝ)), by positivity, epochX L0 0, ?_⟩
    intro N hN
    have hex : ∃ k, N < epochX L0 k := ⟨N, hX_gt N⟩
    set m1 := Nat.find hex
    have hm1_gt : N < epochX L0 m1 := Nat.find_spec hex
    have hm1_pos : 0 < m1 := by
      by_contra h0
      have heq : m1 = 0 := by omega
      rw [heq] at hm1_gt; omega
    set m := m1 - 1
    have hm_succ : m + 1 = m1 := by omega
    have hXm_le : epochX L0 m ≤ N := by
      have hnot := Nat.find_min hex (show m < m1 by omega)
      omega
    have hN_lt : N < epochX L0 (m + 1) := by rwa [hm_succ]
    have hsub : A m ⊆ (Finset.range (N + 1)).filter (fun n => ∃ i, f i = n) := by
      intro a ha
      have ha_le : a ≤ N := le_trans ((hA_inv m).2.2.1 a ha) hXm_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le), hf_surj ⟨m, ha⟩⟩
    have hcard_ge : (epochK L0 m : ℝ) ≤
        (((Finset.range (N + 1)).filter (fun n => ∃ i, f i = n)).card : ℝ) := by
      rw [← hA_card m]
      exact_mod_cast Finset.card_le_card hsub
    have hLm := epochL_ge hL0 m
    have hlog20 := log_ge_twenty hLm
    have hN_ge_e : Real.exp 1 ≤ (N : ℝ) := by
      have hX0_lo := le_of_lt (Nat.sub_one_lt_floor (Real.exp (epochL L0 0)))
      have hL0eq : epochL L0 0 = L0 := by unfold epochL; simp
      have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have hexpL0 : L0 + 1 ≤ Real.exp L0 := by linarith [Real.add_one_le_exp L0]
      have hX0_le_N : (epochX L0 0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [hL0eq] at hX0_lo
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hN_ge_e
    have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) hN_ge_e
    have hN_le_exp : (N : ℝ) ≤ Real.exp (2 * epochL L0 m) := by
      have h1 : (N : ℝ) ≤ (epochX L0 (m + 1) : ℝ) := by exact_mod_cast le_of_lt hN_lt
      have h2 : (epochX L0 (m + 1) : ℝ) ≤ Real.exp (epochL L0 (m + 1)) := Nat.floor_le (Real.exp_pos _).le
      have h3 : epochL L0 (m + 1) = 2 * epochL L0 m := by unfold epochL; rw [pow_succ]; ring
      rw [← h3]; exact le_trans h1 h2
    have hlogN_le : Real.log (N : ℝ) ≤ 2 * epochL L0 m := by
      calc Real.log (N : ℝ) ≤ Real.log (Real.exp (2 * epochL L0 m)) := Real.log_le_log hN_pos hN_le_exp
        _ = 2 * epochL L0 m := Real.log_exp _
    have hllN_le : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (epochL L0 m) := by
      calc Real.log (Real.log (N : ℝ))
          ≤ Real.log (2 * epochL L0 m) := Real.log_le_log (by linarith) hlogN_le
        _ = Real.log 2 + Real.log (epochL L0 m) := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 * Real.log (epochL L0 m) := by linarith [log_two_le_one]
    have hllN_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlogN_ge1
    have hsq_le : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (epochL L0 m) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by linarith) hlogN_le 2
      linarith
    have hprod_le : (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) ≤
        8 * (epochL L0 m) ^ 2 * Real.log (epochL L0 m) := by
      have h1 := mul_le_mul hsq_le hllN_le hllN_nn (by positivity)
      linarith
    have hkh := epochK_ge_half hL0 m
    linarith
  have hf_subexp : SubExpSqrtDivLogGrowth f := by
    refine ⟨L0, by positivity, ?_⟩
    intro j hj
    have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
    have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos hj1
    have hlogj_le_j : Real.log (j : ℝ) ≤ (j : ℝ) := by
      have h1 := Real.add_one_le_exp (Real.log (j : ℝ))
      rw [Real.exp_log (by linarith)] at h1
      linarith
    have hex : ∃ k, j < epochK L0 k := ⟨j, hK_gt j⟩
    set m := Nat.find hex
    have hm_gt : j < epochK L0 m := Nat.find_spec hex
    have hfj_le_X : f j ≤ epochX L0 m := by
      apply strictMono_le_of_finset_card_gt hf_mono (A := A m)
      · intro a ha; exact hf_surj ⟨m, ha⟩
      · intro a ha; exact (hA_inv m).2.2.1 a ha
      · rwa [hA_card m]
    have hfj_le_exp : (f j : ℝ) ≤ Real.exp (epochL L0 m) := by
      have h1 : (f j : ℝ) ≤ (epochX L0 m : ℝ) := by exact_mod_cast hfj_le_X
      exact le_trans h1 (Nat.floor_le (Real.exp_pos _).le)
    refine le_trans hfj_le_exp (Real.exp_le_exp.mpr ?_)
    cases hm : m with
    | zero =>
      have hL0eq : epochL L0 0 = L0 := by unfold epochL; simp
      rw [hL0eq]
      have hdiv_ge1 : (1 : ℝ) ≤ (j : ℝ) / Real.log (j : ℝ) := by
        rw [one_le_div hlogj_pos]; exact hlogj_le_j
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((j : ℝ) / Real.log (j : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdiv_ge1
      nlinarith
    | succ k =>
      have hk_le : epochK L0 k ≤ j := by
        have hnot := Nat.find_min hex (show k < m by omega)
        omega
      have hj_lt : j < epochK L0 (k + 1) := by rwa [← hm]
      set L := epochL L0 k
      have hLk := epochL_ge hL0 k
      have hlog20 := log_ge_twenty hLk
      have hlog_sm := log_le_div_10000 hLk
      have hLsucc : epochL L0 (k + 1) = 2 * L := by unfold L epochL; rw [pow_succ]; ring
      rw [hLsucc]
      have hj_lo : L ^ 2 * Real.log L / (2 * (10 ^ 10 : ℝ)) ≤ (j : ℝ) :=
        le_trans (epochK_ge_half hL0 k) (by exact_mod_cast hk_le)
      have hj_hi : (j : ℝ) ≤ L ^ 3 := by
        have h1 : (j : ℝ) ≤ (epochK L0 (k + 1) : ℝ) := by exact_mod_cast le_of_lt hj_lt
        have h2 : (epochK L0 (k + 1) : ℝ) ≤ (epochL L0 (k + 1)) ^ 2 * Real.log (epochL L0 (k + 1)) / (10 ^ 10 : ℝ) :=
          Nat.floor_le (by positivity)
        rw [hLsucc] at h2
        have hlog2L : Real.log (2 * L) ≤ 2 * Real.log L := by
          rw [Real.log_mul (by norm_num) (by linarith)]; linarith [log_two_le_one]
        have h3 : (2 * L) ^ 2 * Real.log (2 * L) ≤ 8 * L ^ 2 * Real.log L := by nlinarith [sq_nonneg L]
        nlinarith [sq_nonneg L]
      have hlogj_le : Real.log (j : ℝ) ≤ 3 * Real.log L := by
        calc Real.log (j : ℝ) ≤ Real.log (L ^ 3) := Real.log_le_log (by linarith) hj_hi
          _ = 3 * Real.log L := by rw [Real.log_pow]; norm_num
      have hsq_goal : (2 * L / L0) ^ 2 ≤ (j : ℝ) / Real.log (j : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) hlogj_pos]
        have hlhs : (2 * L) ^ 2 * Real.log (j : ℝ) ≤ 12 * L ^ 2 * Real.log L := by nlinarith [sq_nonneg L]
        have hrhs : 12 * L ^ 2 * Real.log L ≤ (j : ℝ) * L0 ^ 2 := by nlinarith [sq_nonneg L]
        linarith
      have hsqrt : 2 * L / L0 ≤ Real.sqrt ((j : ℝ) / Real.log (j : ℝ)) :=
        Real.le_sqrt_of_sq_le hsq_goal
      have hmul := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ L0 by positivity)
      have hcancel : L0 * (2 * L / L0) = 2 * L := by field_simp [show L0 ≠ 0 by positivity]
      linarith
  exact ⟨f, hf_mono, hf_inj, hf_sqfree, hf_asymp, hf_subexp⟩

end Erdos1103
