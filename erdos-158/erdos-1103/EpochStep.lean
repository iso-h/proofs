import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Erdos1103.Defs
import Erdos1103.SmallPrimes
import Erdos1103.BrunSieve
import Erdos1103.AnalyticBounds
import Erdos1103.GreedyStep
import Erdos1103.CRTCounting
import Erdos1103.BrunEstimates
import Erdos1103.HalfSets
import Erdos1103.BonferroniZero
import Erdos1103.APVariance
import Erdos1103.EpochPool

namespace Erdos1103

/-- Target set size at the end of epoch m: floor(L_m^2 * log L_m / 10^10). -/
noncomputable def epochK (L0 : ℝ) (m : ℕ) : ℕ :=
  Nat.floor ((epochL L0 m) ^ 2 * Real.log (epochL L0 m) / (10 ^ 10 : ℝ))

/-- Band 4 primes (z3(m), sqrt(2 * X_m)] handled by trivial divisibility tail. -/
noncomputable def bandB4 (L0 : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.Ioc (epochZ3 L0 m) (Nat.sqrt (2 * epochX L0 m))).filter Nat.Prime

/--
Epoch invariant maintained throughout epoch m under an eternal configuration ω:
squarefree sums, mod-4 congruence, upper bound X_m, cardinality <= k_m, and shell history.
-/
def EpochInv (L0 : ℝ) (ω : (p : ℕ) → HalfChoice p) (m : ℕ) (A : Finset ℕ) : Prop :=
  HasSquarefreeSums A ∧
  (∀ a ∈ A, a % 4 = 1) ∧
  (∀ a ∈ A, a ≤ epochX L0 m) ∧
  A.card ≤ epochK L0 m ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ epochY1 L0 0 → ∀ a ∈ A, inHalfSet p (ω p) a = true) ∧
  (∀ ℓ < m, ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ epochY1 L0 (ℓ + 1) →
    (A.filter (fun a => inHalfSet p (ω p) a = false)).card ≤ epochK L0 ℓ)

lemma epochL_ge {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) (m : ℕ) :
    (10 ^ 12 : ℝ) ≤ epochL L0 m := by
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  unfold epochL; nlinarith

lemma epochL_mono {L0 : ℝ} (hL0 : 0 ≤ L0) {m n : ℕ} (hmn : m ≤ n) :
    epochL L0 m ≤ epochL L0 n := by
  unfold epochL
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) hL0

lemma epochX_mono {L0 : ℝ} (hL0 : 0 ≤ L0) {m n : ℕ} (hmn : m ≤ n) :
    epochX L0 m ≤ epochX L0 n :=
  Nat.floor_mono (Real.exp_le_exp.mpr (epochL_mono hL0 hmn))

lemma epochY1_mono {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) {m n : ℕ} (hmn : m ≤ n) :
    epochY1 L0 m ≤ epochY1 L0 n := by
  apply Nat.floor_mono
  have hLm := epochL_ge hL0 m
  have hle := epochL_mono (by linarith) hmn
  have hlog_le : Real.log (epochL L0 m) ≤ Real.log (epochL L0 n) :=
    Real.log_le_log (by linarith) hle
  have hlog_nn : 0 ≤ Real.log (epochL L0 m) := Real.log_nonneg (by linarith)
  exact div_le_div_of_nonneg_right (mul_le_mul hle hlog_le hlog_nn (by linarith)) (by norm_num)

lemma epochK_mono {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) {m n : ℕ} (hmn : m ≤ n) :
    epochK L0 m ≤ epochK L0 n := by
  apply Nat.floor_mono
  have hLm := epochL_ge hL0 m
  have hle := epochL_mono (by linarith) hmn
  have hsq : (epochL L0 m) ^ 2 ≤ (epochL L0 n) ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
  have hlog_le : Real.log (epochL L0 m) ≤ Real.log (epochL L0 n) :=
    Real.log_le_log (by linarith) hle
  have hlog_nn : 0 ≤ Real.log (epochL L0 m) := Real.log_nonneg (by linarith)
  exact div_le_div_of_nonneg_right (mul_le_mul hsq hlog_le hlog_nn (sq_nonneg _)) (by norm_num)

lemma epochInv_empty {L0 : ℝ} {ω : (p : ℕ) → HalfChoice p} :
    EpochInv L0 ω 0 ∅ := by
  refine ⟨hasSquarefreeSums_empty, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

lemma epochInv_advance {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) {ω : (p : ℕ) → HalfChoice p}
    {m : ℕ} {A : Finset ℕ} (hA : EpochInv L0 ω m A) :
    EpochInv L0 ω (m + 1) A := by
  rcases hA with ⟨hsq, h4, hX, hK, hy0, hshell⟩
  refine ⟨hsq, h4, fun a ha => le_trans (hX a ha) (epochX_mono (by linarith) (Nat.le_succ m)),
    le_trans hK (epochK_mono hL0 (Nat.le_succ m)), hy0, ?_⟩
  intro ℓ hℓ p hp hne2 hpy
  by_cases hlt : ℓ < m
  · exact hshell ℓ hlt p hp hne2 hpy
  · have heq : ℓ = m := by omega
    subst heq
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hK

private lemma exists_shell_of_gt {f : ℕ → ℕ} {m p : ℕ} (hf : ∀ i, f i ≤ f (i + 1))
    (hgt : f 0 < p) (hle : p ≤ f m) :
    ∃ ℓ < m, f ℓ < p ∧ p ≤ f (ℓ + 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hle_k : p ≤ f k
    · rcases ih hle_k with ⟨ℓ, hℓ, h1, h2⟩
      exact ⟨ℓ, Nat.lt_succ_of_lt hℓ, h1, h2⟩
    · exact ⟨k, Nat.lt_succ_self k, by omega, hle⟩

private lemma sum_Ioc_dyadic_eq_step (f : ℕ → ℝ) (z K : ℕ) :
    (∑ p ∈ (Finset.Ioc z (2 ^ K * z)).filter Nat.Prime, f p) =
      ∑ k ∈ Finset.range K,
        ∑ p ∈ (Finset.Ioc (2 ^ k * z) (2 ^ (k + 1) * z)).filter Nat.Prime, f p := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hpow1 : z ≤ 2 ^ K * z := Nat.le_mul_of_pos_left z Nat.one_le_two_pow
    have hpow2 : 2 ^ K * z ≤ 2 ^ (K + 1) * z :=
      Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hunion : (Finset.Ioc z (2 ^ (K + 1) * z)).filter Nat.Prime =
        (Finset.Ioc z (2 ^ K * z)).filter Nat.Prime ∪
          (Finset.Ioc (2 ^ K * z) (2 ^ (K + 1) * z)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ 2 ^ K * z
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc z (2 ^ K * z)).filter Nat.Prime)
        ((Finset.Ioc (2 ^ K * z) (2 ^ (K + 1) * z)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]

/-- Explicit C1 = 32 dyadic prime-square tail bound for all z >= 2. -/
lemma tail_inv_p2_32 {z W : ℕ} (hz : 2 ≤ z) :
    (∑ p ∈ (Finset.Ioc z W).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      32 / ((z : ℝ) * Real.log (z : ℝ)) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hW_le : W ≤ 2 ^ W * z := by
    have h1 : W < 2 ^ W := Nat.lt_two_pow_self
    have h2 : 1 ≤ z := by omega
    nlinarith
  have hsub : (Finset.Ioc z W).filter Nat.Prime ⊆ (Finset.Ioc z (2 ^ W * z)).filter Nat.Prime := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp; have hb := Finset.mem_Ioc.mp hp1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hb.1, le_trans hb.2 hW_le⟩, hp1.2⟩
  have hblk : ∀ k : ℕ,
      (∑ p ∈ (Finset.Ioc (2 ^ k * z) (2 ^ (k + 1) * z)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      (16 / ((z : ℝ) * Real.log (z : ℝ))) * (1 / 2 : ℝ) ^ k := by
    intro k
    set B := (Finset.Ioc (2 ^ k * z) (2 ^ (k + 1) * z)).filter Nat.Prime
    have hterm : ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (B.card : ℝ) * (1 / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2) := by
      calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ _p ∈ B, (1 : ℝ) / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum; intro p hp
            have hgt : 2 ^ k * z < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have hle : (2 : ℝ) ^ k * (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt.le
            exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
        _ = (B.card : ℝ) * (1 / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2) := by simp
    have hB_card : (B.card : ℝ) ≤ (primeCount (2 ^ (k + 1) * z) : ℝ) := by
      have hs : B ⊆ primesUpTo (2 ^ (k + 1) * z) := by
        intro p hp; have hp1 := Finset.mem_filter.mp hp; have hle := (Finset.mem_Ioc.mp hp1.1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp1.2⟩
      exact_mod_cast Finset.card_le_card hs
    have hN2 : 2 ≤ 2 ^ (k + 1) * z := by have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; nlinarith
    have hpc := primeCount_le_eight_div_log hN2
    have hlog_ge : Real.log (z : ℝ) ≤ Real.log ((2 ^ (k + 1) * z : ℕ) : ℝ) :=
      Real.log_le_log hz_pos (by exact_mod_cast Nat.le_mul_of_pos_left z Nat.one_le_two_pow)
    have hB_bd : (B.card : ℝ) ≤ 8 * ((2 : ℝ) ^ (k + 1) * (z : ℝ)) / Real.log (z : ℝ) := by
      calc (B.card : ℝ)
          ≤ 8 * ((2 ^ (k + 1) * z : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) * z : ℕ) : ℝ) := le_trans hB_card hpc
        _ ≤ 8 * ((2 ^ (k + 1) * z : ℕ) : ℝ) / Real.log (z : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlogz_pos hlog_ge
        _ = 8 * ((2 : ℝ) ^ (k + 1) * (z : ℝ)) / Real.log (z : ℝ) := by push_cast; rfl
    calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ (B.card : ℝ) * (1 / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2) := hterm
      _ ≤ (8 * ((2 : ℝ) ^ (k + 1) * (z : ℝ)) / Real.log (z : ℝ)) * (1 / ((2 : ℝ) ^ k * (z : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hB_bd (by positivity)
      _ = (16 / ((z : ℝ) * Real.log (z : ℝ))) * (1 / 2 : ℝ) ^ k := by
          have h1 : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, one_div]
          rw [h1, pow_succ]; field_simp; ring
  have hgeo : (∑ k ∈ Finset.range W, (1 / 2 : ℝ) ^ k) ≤ 2 := by
    have h1 : (∑ k ∈ Finset.range W, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ W := by
      induction W with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [h1]; have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity; linarith
  calc (∑ p ∈ (Finset.Ioc z W).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2)
      ≤ ∑ p ∈ (Finset.Ioc z (2 ^ W * z)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range W, ∑ p ∈ (Finset.Ioc (2 ^ k * z) (2 ^ (k + 1) * z)).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) ^ 2 := sum_Ioc_dyadic_eq_step (fun p => (1 : ℝ) / (p : ℝ) ^ 2) z W
    _ ≤ ∑ k ∈ Finset.range W, (16 / ((z : ℝ) * Real.log (z : ℝ))) * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ => hblk k
    _ = (16 / ((z : ℝ) * Real.log (z : ℝ))) * ∑ k ∈ Finset.range W, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (16 / ((z : ℝ) * Real.log (z : ℝ))) * 2 := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 32 / ((z : ℝ) * Real.log (z : ℝ)) := by ring

/-- Geometric shell sum: sum_{ℓ < m} (L_ℓ / log L_ℓ) <= 2 * (L_m / log L_m). -/
lemma sum_epochL_div_log_le {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) (m : ℕ) :
    (∑ ℓ ∈ Finset.range m, epochL L0 ℓ / Real.log (epochL L0 ℓ)) ≤
      2 * (epochL L0 m / Real.log (epochL L0 m)) := by
  induction m with
  | zero =>
    simp
    have h0 := epochL_ge hL0 0
    have hlog := log_ge_twenty h0
    positivity
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hLk := epochL_ge hL0 k
    have hlogk := log_ge_twenty hLk
    have hstep : 3 * (epochL L0 k / Real.log (epochL L0 k)) ≤
        2 * (epochL L0 (k + 1) / Real.log (epochL L0 (k + 1))) := by
      have hL1 : epochL L0 (k + 1) = 2 * epochL L0 k := by unfold epochL; rw [pow_succ]; ring
      have hlog1 : Real.log (epochL L0 (k + 1)) = Real.log 2 + Real.log (epochL L0 k) := by
        rw [hL1, Real.log_mul (by norm_num) (by linarith)]
      have hlog1_pos : 0 < Real.log (epochL L0 (k + 1)) := by
        rw [hlog1]; have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
      rw [hL1, mul_div_assoc, mul_div_assoc, div_le_div_iff₀ (by linarith) hlog1_pos, hlog1]
      have hlog2 := log_two_le_one
      nlinarith
    linarith

/-- Floor density lower bound: floorDensity L0 m ω A >= exp(-L_m / 80). -/
lemma floorDensity_ge {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) {ω : (p : ℕ) → HalfChoice p}
    {m : ℕ} {A : Finset ℕ} (hA : EpochInv L0 ω m A) :
    Real.exp (-epochL L0 m / 80) ≤ floorDensity L0 m ω A := by
  set L := epochL L0 m
  set z1 := epochZ1 L0 m
  have hLm := epochL_ge hL0 m
  have hlog20 := log_ge_twenty hLm
  have hz1_le : (z1 : ℝ) ≤ L / 64 := Nat.floor_le (by linarith)
  have hz1_ge : L / 128 ≤ (z1 : ℝ) := by have := le_of_lt (Nat.sub_one_lt_floor (L / 64)); linarith
  have hz1_2 : 2 ≤ z1 := by have : (2 : ℝ) ≤ (z1 : ℝ) := by linarith; exact_mod_cast this
  have hfactor : ∀ p ∈ primesUpTo z1, (1 / 4 : ℝ) ≤ ((floorRes ω A p).card : ℝ) / (p : ℝ) ^ 2 := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hple : p ≤ z1 := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    by_cases h2 : p = 2
    · subst h2; simp [floorRes]; norm_num
    · have hbad_le : 4 * (badInHalf p (ω p) A).card ≤ halfCount p := by
        by_cases hpy0 : p ≤ epochY1 L0 0
        · have hemp : A.filter (fun a => inHalfSet p (ω p) a = false) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro a ha; have h1 := hA.2.2.2.2.1 p hpr h2 hpy0 a ha; simp [h1]
          have h0 : (badInHalf p (ω p) A).card ≤ 0 := by
            have h1 := card_badInHalf_le hpr h2 (ω p) A; rw [hemp, Finset.card_empty] at h1; exact h1
          omega
        · have hz1_y1 : z1 ≤ epochY1 L0 m := Nat.floor_mono (by nlinarith)
          rcases exists_shell_of_gt (fun i => epochY1_mono hL0 (Nat.le_succ i)) (by omega) (le_trans hple hz1_y1)
            with ⟨ℓ, hℓm, hpgt, hple1⟩
          have hbad_k : (badInHalf p (ω p) A).card ≤ epochK L0 ℓ :=
            le_trans (card_badInHalf_le hpr h2 (ω p) A) (hA.2.2.2.2.2 ℓ hℓm p hpr h2 hple1)
          have hLell := epochL_ge hL0 ℓ
          have hlog_ell := log_ge_twenty hLell
          have hy1_ge : epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096 ≤ (epochY1 L0 ℓ : ℝ) := by
            have h1 := le_of_lt (Nat.sub_one_lt_floor (epochL L0 ℓ * Real.log (epochL L0 ℓ) / 2048))
            nlinarith
          have hp_ge : epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096 ≤ (p : ℝ) := by
            have : (epochY1 L0 ℓ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpgt.le
            linarith
          have hp2_ge : (epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096) ^ 2 ≤ (p : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hp_ge 2
          have h2m := two_mul_halfCount_add_one hpr h2
          have hhc_ge : (p : ℝ) ^ 2 / 3 ≤ (halfCount p : ℝ) := by
            have h3 : 3 ≤ p := by have := hpr.two_le; omega
            have h3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
            have h2mr : 2 * (halfCount p : ℝ) + 1 = (p : ℝ) ^ 2 := by exact_mod_cast h2m
            nlinarith
          have hk_le : (epochK L0 ℓ : ℝ) ≤ (epochL L0 ℓ) ^ 2 * Real.log (epochL L0 ℓ) / (10 ^ 10 : ℝ) :=
            Nat.floor_le (by positivity)
          have h4k : 4 * (badInHalf p (ω p) A).card ≤ halfCount p := by
            have hbr : ((badInHalf p (ω p) A).card : ℝ) ≤ (epochK L0 ℓ : ℝ) := by exact_mod_cast hbad_k
            have h1 : 4 * ((badInHalf p (ω p) A).card : ℝ) ≤ (halfCount p : ℝ) := by
              have hsq : (epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096) ^ 2 =
                  (epochL L0 ℓ) ^ 2 * (Real.log (epochL L0 ℓ)) ^ 2 / 16777216 := by ring
              have hL2 : 0 ≤ (epochL L0 ℓ) ^ 2 * Real.log (epochL L0 ℓ) := by positivity
              nlinarith
            exact_mod_cast h1
          exact h4k
      have hsum := card_floorRes_add_badInHalf hpr h2 ω A
      have h2m := two_mul_halfCount_add_one hpr h2
      have h3 : 3 ≤ p := by have := hpr.two_le; omega
      have h4fl : p ^ 2 ≤ 4 * (floorRes ω A p).card := by nlinarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h4flr : (p : ℝ) ^ 2 ≤ 4 * ((floorRes ω A p).card : ℝ) := by exact_mod_cast h4fl
      linarith
  have hfd_ge : (1 / 4 : ℝ) ^ (primeCount z1) ≤ floorDensity L0 m ω A := by
    unfold floorDensity primorialSq primeCount
    push_cast
    rw [← Finset.prod_div_distrib, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by norm_num) hfactor
  have hexp_m2 : Real.exp (-2) ≤ (1 / 4 : ℝ) := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he2
  have hlogz1 : (20 : ℝ) ≤ Real.log (z1 : ℝ) := by
    have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have he20 : Real.exp 20 ≤ (3 : ℝ) ^ 20 := by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 20
    have h320 : (3 : ℝ) ^ 20 ≤ (z1 : ℝ) := by norm_num at *; linarith
    calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
      _ ≤ Real.log (z1 : ℝ) := Real.log_le_log (Real.exp_pos 20) (le_trans he20 h320)
  have hpc_le : (primeCount z1 : ℝ) ≤ L / 160 := by
    have h1 := primeCount_le_eight_div_log hz1_2
    have h2 : 8 * (z1 : ℝ) / Real.log (z1 : ℝ) ≤ 8 * (L / 64) / 20 := by
      apply div_le_div₀ (by positivity) (by linarith) (by norm_num) hlogz1
    linarith
  calc Real.exp (-L / 80)
      ≤ Real.exp (-2 * (primeCount z1 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-2)) ^ (primeCount z1) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 / 4 : ℝ) ^ (primeCount z1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_m2 _
    _ ≤ floorDensity L0 m ω A := hfd_ge

/-- Combined Band 1 + Band 2 Brun sieve hazard bounds: g(p) <= 1/2 and 6 * sum g + 2 <= 2r. -/
lemma epochSieveG_bounds {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) {ω : (p : ℕ) → HalfChoice p}
    {m : ℕ} {A : Finset ℕ} (hA : EpochInv L0 ω m A) :
    (∀ p ∈ bandM1 L0 m, 0 ≤ epochSieveG L0 m ω A p) ∧
    (∀ p ∈ bandM1 L0 m, epochSieveG L0 m ω A p ≤ 1 / 2) ∧
    6 * (∑ p ∈ bandM1 L0 m, epochSieveG L0 m ω A p) + 2 ≤ ((2 * epochR L0 m : ℕ) : ℝ) := by
  set L := epochL L0 m
  have hLm := epochL_ge hL0 m
  have hlog20 := log_ge_twenty hLm
  have hlog_sm := log_le_div_10000 hLm
  have hz1_ge : L / 128 ≤ (epochZ1 L0 m : ℝ) := by have := le_of_lt (Nat.sub_one_lt_floor (L / 64)); linarith
  have hz1_2 : 2 ≤ epochZ1 L0 m := by have : (2 : ℝ) ≤ (epochZ1 L0 m : ℝ) := by linarith; exact_mod_cast this
  have hy1_ge : L * Real.log L / 4096 ≤ (epochY1 L0 m : ℝ) := by
    have := le_of_lt (Nat.sub_one_lt_floor (L * Real.log L / 2048)); nlinarith
  have hy1_2 : 2 ≤ epochY1 L0 m := by have : (2 : ℝ) ≤ (epochY1 L0 m : ℝ) := by nlinarith; exact_mod_cast this
  have hnn : ∀ p ∈ bandM1 L0 m, 0 ≤ epochSieveG L0 m ω A p := by
    intro p _; unfold epochSieveG; split_ifs <;> positivity
  have hsum_B1 : (∑ p ∈ bandB1 L0 m, epochSieveG L0 m ω A p) ≤
      (2 * 3 * 32 * 8192 / (10 ^ 10 : ℝ)) * (L / Real.log L) := by
    have hsub : bandB1 L0 m ⊆ (primesUpTo (epochY1 L0 0)) ∪
        (Finset.range m).biUnion (fun ℓ => (Finset.Ioc (epochY1 L0 ℓ) (epochY1 L0 (ℓ + 1))).filter Nat.Prime) := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp; have hpr := hp1.2; have hple := (Finset.mem_Ioc.mp hp1.1).2
      by_cases h0 : p ≤ epochY1 L0 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
      · rcases exists_shell_of_gt (fun i => epochY1_mono hL0 (Nat.le_succ i)) (by omega) hple
          with ⟨ℓ, hℓm, h1, h2⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_range.mpr hℓm,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hpr⟩⟩)
    have hzero_p0 : ∑ p ∈ (bandB1 L0 m).filter (fun p => p ≤ epochY1 L0 0), epochSieveG L0 m ω A p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hpB := (Finset.mem_filter.mp hp).1; have hpy0 := (Finset.mem_filter.mp hp).2
      have hpr := (Finset.mem_filter.mp hpB).2
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpB).1).1
      have hne2 : p ≠ 2 := by omega
      have hemp : A.filter (fun a => inHalfSet p (ω p) a = false) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro a ha; simp [hA.2.2.2.2.1 p hpr hne2 hpy0 a ha]
      have h0 : (badInHalf p (ω p) A).card = 0 := by
        have h1 := card_badInHalf_le hpr hne2 (ω p) A; rw [hemp, Finset.card_empty] at h1; omega
      simp [epochSieveG, hpB, h0]
    have hshell_le : ∀ ℓ ∈ Finset.range m,
        (∑ p ∈ (Finset.Ioc (epochY1 L0 ℓ) (epochY1 L0 (ℓ + 1))).filter Nat.Prime,
          if p ∈ bandB1 L0 m then epochSieveG L0 m ω A p else 0) ≤
        (3 * 32 * 8192 / (10 ^ 10 : ℝ)) * (epochL L0 ℓ / Real.log (epochL L0 ℓ)) := by
      intro ℓ hℓ
      have hℓm : ℓ < m := Finset.mem_range.mp hℓ
      have hLell := epochL_ge hL0 ℓ
      have hlog_ell := log_ge_twenty hLell
      have hy_ge : epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096 ≤ (epochY1 L0 ℓ : ℝ) := by
        have := le_of_lt (Nat.sub_one_lt_floor (epochL L0 ℓ * Real.log (epochL L0 ℓ) / 2048)); nlinarith
      have hy_2 : 2 ≤ epochY1 L0 ℓ := by have : (2 : ℝ) ≤ (epochY1 L0 ℓ : ℝ) := by nlinarith; exact_mod_cast this
      have hlog_y : (1 / 2 : ℝ) * Real.log (epochL L0 ℓ) ≤ Real.log (epochY1 L0 ℓ : ℝ) := by
        have hsq : epochL L0 ℓ ≤ (epochY1 L0 ℓ : ℝ) ^ 2 := by nlinarith
        have h1 := Real.log_le_log (by linarith) hsq
        rw [Real.log_pow] at h1; push_cast at h1; linarith
      have hterm : ∀ p ∈ (Finset.Ioc (epochY1 L0 ℓ) (epochY1 L0 (ℓ + 1))).filter Nat.Prime,
          (if p ∈ bandB1 L0 m then epochSieveG L0 m ω A p else 0) ≤
          (3 * (epochK L0 ℓ : ℝ)) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        intro p hp
        split_ifs with hpB
        · have hp1 := Finset.mem_filter.mp hp; have hpr := hp1.2; have hioc := Finset.mem_Ioc.mp hp1.1
          have hne2 : p ≠ 2 := by omega
          have hbad_k : ((badInHalf p (ω p) A).card : ℝ) ≤ (epochK L0 ℓ : ℝ) := by
            exact_mod_cast le_trans (card_badInHalf_le hpr hne2 (ω p) A) (hA.2.2.2.2.2 ℓ hℓm p hpr hne2 hioc.2)
          have h2m := two_mul_halfCount_add_one hpr hne2
          have h3 : 3 ≤ p := by have := hpr.two_le; omega
          have hhc_ge : (p : ℝ) ^ 2 / 3 ≤ (halfCount p : ℝ) := by
            have h3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
            have h2mr : 2 * (halfCount p : ℝ) + 1 = (p : ℝ) ^ 2 := by exact_mod_cast h2m
            nlinarith
          unfold epochSieveG; rw [if_pos hpB]
          calc ((badInHalf p (ω p) A).card : ℝ) / (halfCount p : ℝ)
              ≤ (epochK L0 ℓ : ℝ) / ((p : ℝ) ^ 2 / 3) :=
                div_le_div₀ (Nat.cast_nonneg _) hbad_k (by positivity) hhc_ge
            _ = (3 * (epochK L0 ℓ : ℝ)) * ((1 : ℝ) / (p : ℝ) ^ 2) := by ring
        · positivity
      have htail := tail_inv_p2_32 (W := epochY1 L0 (ℓ + 1)) hy_2
      have hk_le : (epochK L0 ℓ : ℝ) ≤ (epochL L0 ℓ) ^ 2 * Real.log (epochL L0 ℓ) / (10 ^ 10 : ℝ) :=
        Nat.floor_le (by positivity)
      have hdenom : (epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096) * ((1 / 2 : ℝ) * Real.log (epochL L0 ℓ)) ≤
          (epochY1 L0 ℓ : ℝ) * Real.log (epochY1 L0 ℓ : ℝ) :=
        mul_le_mul hy_ge hlog_y (by positivity) (by positivity)
      have hdiv : 32 / ((epochY1 L0 ℓ : ℝ) * Real.log (epochY1 L0 ℓ : ℝ)) ≤
          32 * 8192 / (epochL L0 ℓ * (Real.log (epochL L0 ℓ)) ^ 2) := by
        calc 32 / ((epochY1 L0 ℓ : ℝ) * Real.log (epochY1 L0 ℓ : ℝ))
            ≤ 32 / ((epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096) * ((1 / 2 : ℝ) * Real.log (epochL L0 ℓ))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom
          _ = 32 * 8192 / (epochL L0 ℓ * (Real.log (epochL L0 ℓ)) ^ 2) := by ring
      calc ∑ p ∈ (Finset.Ioc (epochY1 L0 ℓ) (epochY1 L0 (ℓ + 1))).filter Nat.Prime,
              (if p ∈ bandB1 L0 m then epochSieveG L0 m ω A p else 0)
          ≤ ∑ p ∈ (Finset.Ioc (epochY1 L0 ℓ) (epochY1 L0 (ℓ + 1))).filter Nat.Prime,
              (3 * (epochK L0 ℓ : ℝ)) * ((1 : ℝ) / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = (3 * (epochK L0 ℓ : ℝ)) * ∑ p ∈ (Finset.Ioc (epochY1 L0 ℓ) (epochY1 L0 (ℓ + 1))).filter Nat.Prime,
              (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (3 * ((epochL L0 ℓ) ^ 2 * Real.log (epochL L0 ℓ) / (10 ^ 10 : ℝ))) *
              (32 * 8192 / (epochL L0 ℓ * (Real.log (epochL L0 ℓ)) ^ 2)) :=
            mul_le_mul (by linarith) (le_trans htail hdiv) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (3 * 32 * 8192 / (10 ^ 10 : ℝ)) * (epochL L0 ℓ / Real.log (epochL L0 ℓ)) := by
            field_simp [show epochL L0 ℓ ≠ 0 by linarith, show Real.log (epochL L0 ℓ) ≠ 0 by linarith]; ring
    have hsplit : (∑ p ∈ bandB1 L0 m, epochSieveG L0 m ω A p) =
        (∑ p ∈ (bandB1 L0 m).filter (fun p => p ≤ epochY1 L0 0), epochSieveG L0 m ω A p) +
        (∑ p ∈ (bandB1 L0 m).filter (fun p => ¬ p ≤ epochY1 L0 0), epochSieveG L0 m ω A p) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsub_gt : (bandB1 L0 m).filter (fun p => ¬ p ≤ epochY1 L0 0) ⊆
        (Finset.range m).biUnion (fun ℓ => (Finset.Ioc (epochY1 L0 ℓ) (epochY1 L0 (ℓ + 1))).filter Nat.Prime) := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      rcases Finset.mem_union.mp (hsub hp1.1) with h0 | hu
      · have := Finset.mem_range.mp (Finset.mem_filter.mp h0).1; exact absurd (by omega) hp1.2
      · exact hu
    have hsum_gt : (∑ p ∈ (bandB1 L0 m).filter (fun p => ¬ p ≤ epochY1 L0 0), epochSieveG L0 m ω A p) ≤
        ∑ ℓ ∈ Finset.range m, ∑ p ∈ (Finset.Ioc (epochY1 L0 ℓ) (epochY1 L0 (ℓ + 1))).filter Nat.Prime,
          (if p ∈ bandB1 L0 m then epochSieveG L0 m ω A p else 0) := by
      calc _ = ∑ p ∈ (bandB1 L0 m).filter (fun p => ¬ p ≤ epochY1 L0 0),
              (if p ∈ bandB1 L0 m then epochSieveG L0 m ω A p else 0) := by
            apply Finset.sum_congr rfl; intro p hp; rw [if_pos (Finset.mem_filter.mp hp).1]
        _ ≤ ∑ p ∈ (Finset.range m).biUnion (fun ℓ => (Finset.Ioc (epochY1 L0 ℓ) (epochY1 L0 (ℓ + 1))).filter Nat.Prime),
              (if p ∈ bandB1 L0 m then epochSieveG L0 m ω A p else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_gt (fun p _ _ => by split_ifs with h <;> [exact hnn p (Finset.mem_union_left _ h); exact le_rfl])
        _ ≤ _ := Finset.sum_biUnion_le (f := fun p => if p ∈ bandB1 L0 m then epochSieveG L0 m ω A p else 0)
            (fun p _ => by split_ifs with h <;> [exact hnn p (Finset.mem_union_left _ h); exact le_rfl])
    rw [hsplit, hzero_p0, zero_add]
    calc _ ≤ ∑ ℓ ∈ Finset.range m, (3 * 32 * 8192 / (10 ^ 10 : ℝ)) * (epochL L0 ℓ / Real.log (epochL L0 ℓ)) :=
          le_trans hsum_gt (Finset.sum_le_sum hshell_le)
      _ = (3 * 32 * 8192 / (10 ^ 10 : ℝ)) * ∑ ℓ ∈ Finset.range m, epochL L0 ℓ / Real.log (epochL L0 ℓ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * 32 * 8192 / (10 ^ 10 : ℝ)) * (2 * (L / Real.log L)) :=
          mul_le_mul_of_nonneg_left (sum_epochL_div_log_le hL0 m) (by positivity)
      _ = (2 * 3 * 32 * 8192 / (10 ^ 10 : ℝ)) * (L / Real.log L) := by ring
  have hsum_B2 : (∑ p ∈ bandB2 L0 m, epochSieveG L0 m ω A p) ≤
      (2 * 32 * 8192 / (10 ^ 10 : ℝ)) * (L / Real.log L) := by
    have hA0_le : ((insert 0 A).card : ℝ) ≤ 2 * L ^ 2 * Real.log L / (10 ^ 10 : ℝ) := by
      have h1 : (insert 0 A).card ≤ epochK L0 m + 1 := le_trans (Finset.card_insert_le _ _) (by have := hA.2.2.2.1; omega)
      have h2 : ((insert 0 A).card : ℝ) ≤ (epochK L0 m : ℝ) + 1 := by exact_mod_cast h1
      have h3 : (epochK L0 m : ℝ) ≤ L ^ 2 * Real.log L / (10 ^ 10 : ℝ) := Nat.floor_le (by positivity)
      have h4 : (1 : ℝ) ≤ L ^ 2 * Real.log L / (10 ^ 10 : ℝ) := by nlinarith
      linarith
    have hlog_y1 : (1 / 2 : ℝ) * Real.log L ≤ Real.log (epochY1 L0 m : ℝ) := by
      have hsq : L ≤ (epochY1 L0 m : ℝ) ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by linarith) hsq; rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hdenom : (L * Real.log L / 4096) * ((1 / 2 : ℝ) * Real.log L) ≤
        (epochY1 L0 m : ℝ) * Real.log (epochY1 L0 m : ℝ) :=
      mul_le_mul hy1_ge hlog_y1 (by positivity) (by positivity)
    have hdiv : 32 / ((epochY1 L0 m : ℝ) * Real.log (epochY1 L0 m : ℝ)) ≤
        32 * 8192 / (L * (Real.log L) ^ 2) := by
      calc 32 / ((epochY1 L0 m : ℝ) * Real.log (epochY1 L0 m : ℝ))
          ≤ 32 / ((L * Real.log L / 4096) * ((1 / 2 : ℝ) * Real.log L)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom
        _ = 32 * 8192 / (L * (Real.log L) ^ 2) := by ring
    have hterm : ∀ p ∈ bandB2 L0 m, epochSieveG L0 m ω A p ≤ ((insert 0 A).card : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp; have hpr := hp1.2; have hgt := (Finset.mem_Ioc.mp hp1.1).1
      have hnb1 : p ∉ bandB1 L0 m := by intro h; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2; omega
      unfold epochSieveG; rw [if_neg hnb1, mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_badResModSq_le p (insert 0 A) hpr.pos) (by positivity)
    have htail := tail_inv_p2_32 (W := epochZ2 L0 m) hy1_2
    calc ∑ p ∈ bandB2 L0 m, epochSieveG L0 m ω A p
        ≤ ∑ p ∈ bandB2 L0 m, ((insert 0 A).card : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = ((insert 0 A).card : ℝ) * ∑ p ∈ bandB2 L0 m, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * L ^ 2 * Real.log L / (10 ^ 10 : ℝ)) * (32 * 8192 / (L * (Real.log L) ^ 2)) :=
          mul_le_mul hA0_le (le_trans htail hdiv) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (2 * 32 * 8192 / (10 ^ 10 : ℝ)) * (L / Real.log L) := by
          field_simp [show L ≠ 0 by linarith, show Real.log L ≠ 0 by linarith]; ring
  have hdisj : Disjoint (bandB1 L0 m) (bandB2 L0 m) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hsum_M1 : (∑ p ∈ bandM1 L0 m, epochSieveG L0 m ω A p) ≤
      (8 * 32 * 8192 / (10 ^ 10 : ℝ)) * (L / Real.log L) := by
    unfold bandM1; rw [Finset.sum_union hdisj]; linarith
  have hhalf : ∀ p ∈ bandM1 L0 m, epochSieveG L0 m ω A p ≤ 1 / 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · have hpr := (Finset.mem_filter.mp hp1).2
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).1
      have hne2 : p ≠ 2 := by omega
      unfold epochSieveG; rw [if_pos hp1]
      by_cases hpy0 : p ≤ epochY1 L0 0
      · have hemp : A.filter (fun a => inHalfSet p (ω p) a = false) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro a ha; simp [hA.2.2.2.2.1 p hpr hne2 hpy0 a ha]
        have h0 : (badInHalf p (ω p) A).card = 0 := by
          have h1 := card_badInHalf_le hpr hne2 (ω p) A; rw [hemp, Finset.card_empty] at h1; omega
        simp [h0]
      · have hple := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
        rcases exists_shell_of_gt (fun i => epochY1_mono hL0 (Nat.le_succ i)) (by omega) hple
          with ⟨ℓ, hℓm, hpgt, hple1⟩
        have hbad_k : ((badInHalf p (ω p) A).card : ℝ) ≤ (epochK L0 ℓ : ℝ) := by
          exact_mod_cast le_trans (card_badInHalf_le hpr hne2 (ω p) A) (hA.2.2.2.2.2 ℓ hℓm p hpr hne2 hple1)
        have hLell := epochL_ge hL0 ℓ
        have hlog_ell := log_ge_twenty hLell
        have hy_ge : epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096 ≤ (p : ℝ) := by
          have h1 := le_of_lt (Nat.sub_one_lt_floor (epochL L0 ℓ * Real.log (epochL L0 ℓ) / 2048))
          have h2 : (epochY1 L0 ℓ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpgt.le
          nlinarith
        have hp2_ge : (epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096) ^ 2 ≤ (p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hy_ge 2
        have h2m := two_mul_halfCount_add_one hpr hne2
        have h3 : 3 ≤ p := by have := hpr.two_le; omega
        have hhc_ge : (p : ℝ) ^ 2 / 3 ≤ (halfCount p : ℝ) := by
          have h3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
          have h2mr : 2 * (halfCount p : ℝ) + 1 = (p : ℝ) ^ 2 := by exact_mod_cast h2m
          nlinarith
        have hk_le : (epochK L0 ℓ : ℝ) ≤ (epochL L0 ℓ) ^ 2 * Real.log (epochL L0 ℓ) / (10 ^ 10 : ℝ) :=
          Nat.floor_le (by positivity)
        rw [div_le_iff₀ (Nat.cast_pos.mpr (halfCount_pos hpr hne2))]
        have hsq : (epochL L0 ℓ * Real.log (epochL L0 ℓ) / 4096) ^ 2 =
            (epochL L0 ℓ) ^ 2 * (Real.log (epochL L0 ℓ)) ^ 2 / 16777216 := by ring
        have hL2 : 0 ≤ (epochL L0 ℓ) ^ 2 * Real.log (epochL L0 ℓ) := by positivity
        nlinarith
    · have hpr := (Finset.mem_filter.mp hp2).2
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      have hnb1 : p ∉ bandB1 L0 m := by intro h; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2; omega
      unfold epochSieveG; rw [if_neg hnb1, div_le_iff₀ (by positivity)]
      have hbad : ((badResModSq p (insert 0 A)).card : ℝ) ≤ 2 * L ^ 2 * Real.log L / (10 ^ 10 : ℝ) := by
        have h1 : (badResModSq p (insert 0 A)).card ≤ epochK L0 m + 1 :=
          le_trans (card_badResModSq_le p _ hpr.pos) (le_trans (Finset.card_insert_le _ _) (by have := hA.2.2.2.1; omega))
        have h2 : ((badResModSq p (insert 0 A)).card : ℝ) ≤ (epochK L0 m : ℝ) + 1 := by exact_mod_cast h1
        have h3 : (epochK L0 m : ℝ) ≤ L ^ 2 * Real.log L / (10 ^ 10 : ℝ) := Nat.floor_le (by positivity)
        nlinarith
      have hp_ge : L * Real.log L / 4096 ≤ (p : ℝ) := by
        have : (epochY1 L0 m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt.le; linarith
      have hp2_ge : (L * Real.log L / 4096) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hp_ge 2
      have hsq : (L * Real.log L / 4096) ^ 2 = L ^ 2 * (Real.log L) ^ 2 / 16777216 := by ring
      have hL2 : 0 ≤ L ^ 2 * Real.log L := by positivity
      nlinarith
  refine ⟨hnn, hhalf, ?_⟩
  have hr_lo : L / (128 * Real.log L) - 1 ≤ (epochR L0 m : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
  have h2r_lo : L / (64 * Real.log L) - 2 ≤ ((2 * epochR L0 m : ℕ) : ℝ) := by push_cast; linarith
  have hLdiv : (10000 : ℝ) ≤ L / Real.log L := by rw [le_div_iff₀ (by linarith)]; linarith
  have hdiv_eq : L / (64 * Real.log L) = (1 / 64 : ℝ) * (L / Real.log L) := by ring
  linarith

private lemma card_epochPool_band1_le_good_add_bad
    {L0 : ℝ} {m : ℕ} {ω : (p : ℕ) → HalfChoice p} {A : Finset ℕ} :
    ((epochPool L0 m ω A).filter (fun x => ∀ p ∈ bandM1 L0 m, ¬ BadPrime p (insert 0 A) x)).card ≤
      ((epochPool L0 m ω A).filter
        (fun x => (∀ p ∈ bandM1 L0 m ∪ bandB3 L0 m ∪ bandB4 L0 m, ¬ BadPrime p (insert 0 A) x) ∧ x ∉ A)).card +
      (∑ q ∈ bandB3 L0 m, (((epochPool L0 m ω A).filter (fun x => BadPrime q (insert 0 A) x)).filter
        (fun x => ∀ p ∈ bandM1 L0 m, ¬ BadPrime p (insert 0 A) x)).card) +
      (∑ q ∈ bandB4 L0 m, ∑ a ∈ insert 0 A, ((Finset.Icc 1 (epochX L0 m)).filter (fun x => q ^ 2 ∣ a + x)).card) +
      A.card := by
  set P := epochPool L0 m ω A
  set M1 := bandM1 L0 m
  set M3 := bandB3 L0 m
  set M4 := bandB4 L0 m
  set A0 := insert 0 A
  set S1 := P.filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)
  set Sgood := P.filter (fun x => (∀ p ∈ M1 ∪ M3 ∪ M4, ¬ BadPrime p A0 x) ∧ x ∉ A)
  set U3 := M3.biUnion (fun q => (P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x))
  set U4 := M4.biUnion (fun q => A0.biUnion (fun a => (Finset.Icc 1 (epochX L0 m)).filter (fun x => q ^ 2 ∣ a + x)))
  have hsub : S1 ⊆ Sgood ∪ U3 ∪ U4 ∪ A := by
    intro x hx
    have hx1 := Finset.mem_filter.mp hx
    have hxP : x ∈ P := hx1.1
    have hxM1 : ∀ p ∈ M1, ¬ BadPrime p A0 x := hx1.2
    have hxIcc : x ∈ Finset.Icc 1 (epochX L0 m) := (Finset.mem_filter.mp hxP).1
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_right _ hxA
    · by_cases hM3 : ∃ q ∈ M3, BadPrime q A0 x
      · rcases hM3 with ⟨q, hqM3, hbq⟩
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨q, hqM3, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxP, hbq⟩, hxM1⟩⟩
      · by_cases hM4 : ∃ q ∈ M4, BadPrime q A0 x
        · rcases hM4 with ⟨q, hqM4, a, haA0, hdvd⟩
          apply Finset.mem_union_left; apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨q, hqM4, Finset.mem_biUnion.mpr ⟨a, haA0, Finset.mem_filter.mpr ⟨hxIcc, hdvd⟩⟩⟩
        · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hxP, ?_, hxA⟩
          intro p hp; simp only [Finset.mem_union] at hp
          rcases hp with (hp1 | hp3) | hp4
          · exact hxM1 p hp1
          · exact fun h => hM3 ⟨p, hp3, h⟩
          · exact fun h => hM4 ⟨p, hp4, h⟩
  have hU3 : U3.card ≤ ∑ q ∈ M3, ((P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card :=
    Finset.card_biUnion_le
  have hU4 : U4.card ≤ ∑ q ∈ M4, ∑ a ∈ A0, ((Finset.Icc 1 (epochX L0 m)).filter (fun x => q ^ 2 ∣ a + x)).card :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  have hc := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (Sgood ∪ U3 ∪ U4) A
  have hu2 := Finset.card_union_le (Sgood ∪ U3) U4
  have hu3 := Finset.card_union_le Sgood U3
  omega

private lemma cube_mul_49152_le_exp_div_128 {L : ℝ} (hL : (10 ^ 12 : ℝ) ≤ L) :
    49152 * L ^ 3 ≤ Real.exp (L / 128) := by
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ L / 128 by linarith) 6
  have hsingle : (L / 128) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (L / 128) :=
    le_trans (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))) hsum
  have hfact : (Nat.factorial 5 : ℝ) = 120 := by norm_num
  rw [hfact] at hsingle
  have h2 : 49152 * L ^ 3 ≤ (L / 128) ^ 5 / 120 := by
    have hrew : (L / 128) ^ 5 / 120 = (L ^ 2 / 4123168604160 : ℝ) * L ^ 3 := by ring
    rw [hrew]
    have hge : (49152 : ℝ) ≤ L ^ 2 / 4123168604160 := by nlinarith
    exact mul_le_mul_of_nonneg_right hge (by positivity)
  exact le_trans h2 hsingle

/-- Single greedy step inside epoch m under EpochGood L0 m ω. -/
theorem epoch_add_one {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) {ω : (p : ℕ) → HalfChoice p}
    {m : ℕ} (hgood : EpochGood L0 m ω) {A : Finset ℕ}
    (hA : EpochInv L0 ω m A) (hcard : A.card < epochK L0 m) :
    ∃ x : ℕ, x ∉ A ∧ EpochInv L0 ω m (insert x A) := by
  classical
  set L := epochL L0 m
  set X := epochX L0 m
  set z1 := epochZ1 L0 m
  set y1 := epochY1 L0 m
  set z2 := epochZ2 L0 m
  set z3 := epochZ3 L0 m
  set r := epochR L0 m
  set B1 := bandB1 L0 m
  set M1 := bandM1 L0 m
  set B3 := bandB3 L0 m
  set B4 := bandB4 L0 m
  set P := epochPool L0 m ω A
  set A0 := insert 0 A
  set g := epochSieveG L0 m ω A
  set Mbase := epochMainBase L0 m ω A
  set W : ℝ := ∏ p ∈ M1, (1 - g p)
  have hLm := epochL_ge hL0 m
  have hlog20 := log_ge_twenty hLm
  have hlog_sm := log_le_div_10000 hLm
  have hX_le : (X : ℝ) ≤ Real.exp L := Nat.floor_le (Real.exp_pos L).le
  have hX_ge : (1 / 2 : ℝ) * Real.exp L ≤ (X : ℝ) := by
    have := le_of_lt (Nat.sub_one_lt_floor (Real.exp L))
    have : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    linarith
  have hz1_ge : L / 128 ≤ (z1 : ℝ) := by have := le_of_lt (Nat.sub_one_lt_floor (L / 64)); linarith
  have hz1_2 : 2 ≤ z1 := by have : (2 : ℝ) ≤ (z1 : ℝ) := by linarith; exact_mod_cast this
  have hz1_y1 : z1 ≤ y1 := Nat.floor_mono (by nlinarith)
  have hy1_z2 : y1 ≤ z2 := Nat.floor_mono (by nlinarith)
  have hz2_le : (z2 : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have hz2_ge : (1 / 2 : ℝ) * L ^ 2 ≤ (z2 : ℝ) := by have := le_of_lt (Nat.sub_one_lt_floor (L ^ 2)); nlinarith
  have hz2_2 : 2 ≤ z2 := by have : (2 : ℝ) ≤ (z2 : ℝ) := by nlinarith; exact_mod_cast this
  have hz3_le : (z3 : ℝ) ≤ Real.exp (L / 32) := Nat.floor_le (Real.exp_pos _).le
  have hz3_ge : (1 / 2 : ℝ) * Real.exp (L / 32) ≤ (z3 : ℝ) := by
    have := le_of_lt (Nat.sub_one_lt_floor (Real.exp (L / 32)))
    have : (2 : ℝ) ≤ Real.exp (L / 32) := by linarith [Real.add_one_le_exp (L / 32)]
    linarith
  have hz2_z3 : z2 ≤ z3 := by
    have h1 : L ^ 2 + 1 ≤ Real.exp (L / 32) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ L / 32 by linarith) 4
      have h3 : (L / 32) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (L / 32) :=
        le_trans (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))) hsum
      have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hf] at h3
      have hrew : (L / 32) ^ 3 / 6 = (L / 196608) * L ^ 2 := by ring
      nlinarith
    exact Nat.floor_mono (by linarith)
  have hz3_2 : 2 ≤ z3 := le_trans hz2_2 hz2_z3
  have hz3_sqrt : z3 ≤ Nat.sqrt (2 * X) := by
    rw [Nat.le_sqrt]
    have h1 : (z3 : ℝ) * (z3 : ℝ) ≤ Real.exp (L / 16) := by
      have h2 : Real.exp (L / 32) * Real.exp (L / 32) = Real.exp (L / 16) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (L / 32)]
    have h2 : Real.exp (L / 16) ≤ 2 * (X : ℝ) := by
      have : Real.exp (L / 16) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h3 : ((z3 * z3 : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  rcases epochSieveG_bounds hL0 hA with ⟨hg0, hg1, hK⟩
  have hK1 : 6 * (∑ p ∈ M1, g p) + 2 ≤ ((2 * r + 1 : ℕ) : ℝ) := by push_cast at hK ⊢; linarith
  have hW_ge : Real.exp (-L / 1000) ≤ W := by
    have h1 := prod_one_sub_ge_exp_neg_two_sum M1 g hg0 hg1
    have h2r_le : ((2 * r : ℕ) : ℝ) ≤ L / (64 * Real.log L) := by
      have hr_le : (r : ℝ) ≤ L / (128 * Real.log L) := Nat.floor_le (by positivity)
      push_cast; linarith
    have hdiv : L / (64 * Real.log L) ≤ L / 1280 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    refine le_trans (Real.exp_le_exp.mpr ?_) h1
    linarith
  have hW_pos : 0 < W := lt_of_lt_of_le (Real.exp_pos _) hW_ge
  have hprodB1_ge : (1 / 2 : ℝ) ≤ ∏ p ∈ B1, (1 - (1 : ℝ) / (p : ℝ) ^ 2) := by
    have h1 : ∀ p ∈ B1, (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) ^ 2 := fun _ _ => by positivity
    have h2 : ∀ p ∈ B1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 2 := by
      intro p hp; have hpr := (Finset.mem_filter.mp hp).2
      have hp2 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by have : 2 ≤ p := hpr.two_le; have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this; nlinarith
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 := prod_one_sub_ge_exp_neg_two_sum B1 (fun p => (1 : ℝ) / (p : ℝ) ^ 2) h1 h2
    have hsum : (∑ p ∈ B1, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 128 / L := by
      calc ∑ p ∈ B1, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ _p ∈ B1, (1 / (L / 128) ^ 2) := by
            apply Finset.sum_le_sum; intro p hp
            have hgt : z1 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have hp_ge : L / 128 ≤ (p : ℝ) := by have : (z1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt.le; linarith
            exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hp_ge 2)
        _ = (B1.card : ℝ) * (1 / (L / 128) ^ 2) := by simp
        _ ≤ (L / 128) * (1 / (L / 128) ^ 2) := mul_le_mul_of_nonneg_right (card_bandB1_le hLm) (by positivity)
        _ = 128 / L := by field_simp [show L ≠ 0 by linarith]; ring
    have h4 : (1 / 2 : ℝ) ≤ Real.exp (-2 * ∑ p ∈ B1, (1 : ℝ) / (p : ℝ) ^ 2) := by
      have hlin := Real.add_one_le_exp (-2 * ∑ p ∈ B1, (1 : ℝ) / (p : ℝ) ^ 2)
      linarith
    exact le_trans h4 h3
  have hMW_ge_ref : (1 / 2 : ℝ) * Real.exp (-L / 64) * ((1 / 2 : ℝ) ^ B1.card * (X : ℝ)) ≤ Mbase * W := by
    have hfd := floorDensity_ge hL0 hA
    have hcoef : (1 / 2 : ℝ) * Real.exp (-L / 64) ≤ floorDensity L0 m ω A * (∏ p ∈ B1, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) * W := by
      have hprod : Real.exp (-L / 80) * (1 / 2 : ℝ) * Real.exp (-L / 1000) ≤
          floorDensity L0 m ω A * (∏ p ∈ B1, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) * W :=
        mul_le_mul (mul_le_mul hfd hprodB1_ge (by norm_num) (by linarith [Real.exp_pos (-L / 80)]))
          hW_ge (Real.exp_pos _).le (by linarith [Real.exp_pos (-L / 80)])
      have hexp : Real.exp (-L / 64) ≤ Real.exp (-L / 80) * Real.exp (-L / 1000) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (1 / 2 : ℝ) ^ B1.card * (X : ℝ) by positivity)
    unfold Mbase epochMainBase; linarith
  have hMbase_pos : 0 < Mbase := by
    have hpos : 0 < (1 / 2 : ℝ) * Real.exp (-L / 64) * ((1 / 2 : ℝ) ^ B1.card * (X : ℝ)) := by
      have : (0 : ℝ) < (X : ℝ) := by linarith [Real.exp_pos L]
      positivity
    have : 0 < Mbase * W := lt_of_lt_of_le hpos hMW_ge_ref
    exact pos_of_mul_pos_left this hW_pos.le
  have hMW_ge_exp : (1 / 4 : ℝ) * Real.exp (125 * L / 128) ≤ Mbase * W := by
    have h2B1 : Real.exp (-L / 128) ≤ (1 / 2 : ℝ) ^ B1.card := by
      have h1 : (1 / 2 : ℝ) ^ B1.card = Real.exp (-(B1.card : ℝ) * Real.log 2) := by
        rw [show -(B1.card : ℝ) * Real.log 2 = -((B1.card : ℝ) * Real.log 2) by ring,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), inv_pow, one_div]
      rw [h1]; apply Real.exp_le_exp.mpr
      have hc := card_bandB1_le hLm; have hl2 := log_two_le_one; nlinarith
    have hprod : Real.exp (-L / 128) * ((1 / 2 : ℝ) * Real.exp L) ≤ (1 / 2 : ℝ) ^ B1.card * (X : ℝ) :=
      mul_le_mul h2B1 hX_ge (by positivity) (by positivity)
    have heq : (1 / 2 : ℝ) * Real.exp (-L / 64) * (Real.exp (-L / 128) * ((1 / 2 : ℝ) * Real.exp L)) =
        (1 / 4 : ℝ) * Real.exp (125 * L / 128) := by
      have h1 : Real.exp (-L / 64) * Real.exp (-L / 128) * Real.exp L = Real.exp (125 * L / 128) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (1 / 2 : ℝ) * Real.exp (-L / 64) by positivity)
    linarith
  -- Per-pair Tstar error sum over all (S, q) in brunSubsets x band3Choices
  set Dslice : Finset ℕ → ℕ → ℝ := fun S q =>
    ∑ r0 ∈ Finset.range (epochQtot L0 m S q),
      |poolCount (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % epochQtot L0 m S q = r0)) (fun p => ω p.1) -
        (1 / 2 : ℝ) ^ (B1 \ S).card * ((Tstar (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % epochQtot L0 m S q = r0))).card : ℝ)|
  set Bter : ℝ := (2 : ℝ) ^ (2 * r) * (1 / 2 : ℝ) ^ B1.card * (X : ℝ) *
    (2 * Real.exp (-3 * L / 14) + 2 * Real.exp (-49 * L / 80))
  have hTstar_tot : ((brunSubsets L0 m).card : ℝ) * ((band3Choices L0 m).card : ℝ) * Bter ≤
      (1 / 16 : ℝ) * (Mbase * W) := by
    have hcard_brun : ((brunSubsets L0 m).card : ℝ) ≤ Real.exp (L / 30) := by
      have hM1_le : (M1.card : ℝ) ≤ L ^ 2 := by
        have hsub : M1 ⊆ Finset.Icc 1 z2 := by
          intro p hp; rcases Finset.mem_union.mp hp with h1 | h2
          · have hm := Finset.mem_filter.mp h1; exact Finset.mem_Icc.mpr ⟨hm.2.pos, le_trans (Finset.mem_Ioc.mp hm.1).2 hy1_z2⟩
          · have hm := Finset.mem_filter.mp h2; exact Finset.mem_Icc.mpr ⟨hm.2.pos, (Finset.mem_Ioc.mp hm.1).2⟩
        have hc : M1.card ≤ z2 := le_trans (Finset.card_le_card hsub) (by simp)
        exact le_trans (by exact_mod_cast hc) hz2_le
      have h1 := brun_error_sum_le M1 (fun _ => (1 : ℝ)) (2 * r + 1) (B := L ^ 2)
        (fun _ _ => zero_le_one) (by nlinarith) (by simpa using hM1_le)
      have h2 : ((brunSubsets L0 m).card : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) * (L ^ 2) ^ (2 * r + 1) := by
        simpa [brunSubsets] using h1
      have hr_le : (r : ℝ) ≤ L / (128 * Real.log L) := Nat.floor_le (by positivity)
      have h2r1_le : ((2 * r + 1 : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
      have h3 : ((2 * r + 1 : ℕ) : ℝ) * (L ^ 2) ^ (2 * r + 1) ≤ Real.exp (((4 * r + 3 : ℕ) : ℝ) * Real.log L) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
        calc _ ≤ L * (L ^ 2) ^ (2 * r + 1) := mul_le_mul_of_nonneg_right h2r1_le (by positivity)
          _ = L ^ (4 * r + 3) := by rw [← pow_mul, mul_comm L, ← pow_succ]; congr 1; omega
      refine le_trans (le_trans h2 h3) (Real.exp_le_exp.mpr ?_)
      have ha : ((4 * r + 3 : ℕ) : ℝ) * Real.log L ≤ (4 * (L / (128 * Real.log L)) + 3) * Real.log L := by
        apply mul_le_mul_of_nonneg_right _ (by linarith); push_cast; linarith
      have hb : (4 * (L / (128 * Real.log L)) + 3) * Real.log L = L / 32 + 3 * Real.log L := by
        field_simp [show Real.log L ≠ 0 by linarith]; ring
      linarith
    have hcard_b3 : ((band3Choices L0 m).card : ℝ) ≤ 2 * Real.exp (L / 32) := by
      have h1 : (band3Choices L0 m).card ≤ B3.card + 1 := Finset.card_insert_le _ _
      have h2 : B3.card ≤ z3 := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
      have h3 : ((band3Choices L0 m).card : ℝ) ≤ (z3 : ℝ) + 1 := by exact_mod_cast le_trans h1 (by omega)
      have h4 : (1 : ℝ) ≤ Real.exp (L / 32) := by linarith [Real.add_one_le_exp (L / 32)]
      linarith
    have h2pow2r : (2 : ℝ) ^ (2 * r) ≤ Real.exp (L / 1000) := by
      have h1 : (2 : ℝ) ^ (2 * r) = Real.exp (((2 * r : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h1]; apply Real.exp_le_exp.mpr
      have hr_le : (r : ℝ) ≤ L / (128 * Real.log L) := Nat.floor_le (by positivity)
      have h2 : ((2 * r : ℕ) : ℝ) ≤ L / (64 * Real.log L) := by push_cast; linarith
      have h3 : L / (64 * Real.log L) ≤ L / 1280 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      have h4 := log_two_le_one; nlinarith
    have hsum_exp : 2 * Real.exp (-3 * L / 14) + 2 * Real.exp (-49 * L / 80) ≤ 4 * Real.exp (-3 * L / 14) := by
      have : Real.exp (-49 * L / 80) ≤ Real.exp (-3 * L / 14) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hprod_le : ((brunSubsets L0 m).card : ℝ) * ((band3Choices L0 m).card : ℝ) * (2 : ℝ) ^ (2 * r) *
        (2 * Real.exp (-3 * L / 14) + 2 * Real.exp (-49 * L / 80)) ≤ 8 * Real.exp (-L / 8) := by
      have ha : ((brunSubsets L0 m).card : ℝ) * ((band3Choices L0 m).card : ℝ) * (2 : ℝ) ^ (2 * r) ≤
          Real.exp (L / 30) * (2 * Real.exp (L / 32)) * Real.exp (L / 1000) :=
        mul_le_mul (mul_le_mul hcard_brun hcard_b3 (Nat.cast_nonneg _) (Real.exp_pos _).le) h2pow2r (by positivity) (by positivity)
      have hb := mul_le_mul ha hsum_exp (by positivity) (by positivity)
      have hc : Real.exp (L / 30) * Real.exp (L / 32) * Real.exp (L / 1000) * Real.exp (-3 * L / 14) ≤ Real.exp (-L / 8) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hgap : 8 * Real.exp (-L / 8) ≤ (1 / 32 : ℝ) * Real.exp (-L / 64) := by
      have hg : (256 : ℝ) ≤ Real.exp (7 * L / 64) := by linarith [Real.add_one_le_exp (7 * L / 64)]
      have heq : Real.exp (7 * L / 64) * Real.exp (-L / 8) = Real.exp (-L / 64) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (-L / 8)]
    have hmul := mul_le_mul_of_nonneg_right (le_trans hprod_le hgap) (show 0 ≤ (1 / 2 : ℝ) ^ B1.card * (X : ℝ) by positivity)
    dsimp only [Bter]; linarith
  have hDiscrep_le : epochDiscrep L0 m ω ≤ (1 / 16 : ℝ) * (Mbase * W) := by
    have hgap : Real.exp (-L / 24) ≤ (1 / 32 : ℝ) * Real.exp (-L / 64) := by
      have hg : (32 : ℝ) ≤ Real.exp (5 * L / 192) := by linarith [Real.add_one_le_exp (5 * L / 192)]
      have heq : Real.exp (5 * L / 192) * Real.exp (-L / 24) = Real.exp (-L / 64) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (-L / 24)]
    unfold EpochGood at hgood
    have hmul := mul_le_mul_of_nonneg_right hgap (show 0 ≤ (1 / 2 : ℝ) ^ B1.card * (X : ℝ) by positivity)
    linarith
  -- Band 1 Brun lower bound
  have hBand1_low : (3 / 4 : ℝ) * (Mbase * W) -
      (∑ S ∈ brunSubsets L0 m, Dslice S 1) - ((brunSubsets L0 m).card : ℝ) * Bter ≤
      ((P.filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℝ) := by
    have hbrun_int := brun_avg_lower P M1 A0 r
    have hbrun : (∑ S ∈ M1.powerset.filter (fun S => S.card < 2 * r),
        (-1 : ℝ) ^ S.card * ((P.filter (fun x => ∀ p ∈ S, BadPrime p A0 x)).card : ℝ)) ≤
        ((P.filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℝ) := by
      have hc : ((∑ S ∈ M1.powerset.filter (fun S => S.card < 2 * r),
          (-1 : ℤ) ^ S.card * ((P.filter (fun x => ∀ p ∈ S, BadPrime p A0 x)).card : ℤ) : ℤ) : ℝ) ≤
          (((P.filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℤ) : ℝ) := by exact_mod_cast hbrun_int
      push_cast at hc; exact hc
    have hsub_s : M1.powerset.filter (fun S => S.card < 2 * r) ⊆ brunSubsets L0 m := by
      intro S hS; have h1 := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨h1.1, by omega⟩
    have hsplit : (∑ S ∈ M1.powerset.filter (fun S => S.card < 2 * r), (-1 : ℝ) ^ S.card * (Mbase * ∏ p ∈ S, g p)) -
        (∑ S ∈ M1.powerset.filter (fun S => S.card < 2 * r), (Dslice S 1 + Bter)) ≤
        ∑ S ∈ M1.powerset.filter (fun S => S.card < 2 * r),
          (-1 : ℝ) ^ S.card * ((P.filter (fun x => ∀ p ∈ S, BadPrime p A0 x)).card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro S hS
      have happrox := card_epochPool_filter_approx (L0 := L0) (m := m) (q := 1) (ω := ω) (A := A) (S := S)
        hLm (hsub_s hS) (Finset.mem_insert_self 1 _)
      have hfeq : P.filter (fun x => (∀ p ∈ S, BadPrime p A0 x) ∧ ((1 : ℕ) ≠ 1 → BadPrime 1 A0 x)) =
          P.filter (fun x => ∀ p ∈ S, BadPrime p A0 x) := by ext x; simp
      rw [hfeq, if_pos rfl, mul_one] at happrox
      have habs := abs_le.mp happrox
      rcases Nat.even_or_odd S.card with he | ho <;> [rw [he.neg_one_pow]; rw [ho.neg_one_pow]] <;> linarith
    have hmain_ge : (3 / 4 : ℝ) * (Mbase * W) ≤
        ∑ S ∈ M1.powerset.filter (fun S => S.card < 2 * r), (-1 : ℝ) ^ S.card * (Mbase * ∏ p ∈ S, g p) := by
      have hfac : (∑ S ∈ M1.powerset.filter (fun S => S.card < 2 * r), (-1 : ℝ) ^ S.card * (Mbase * ∏ p ∈ S, g p)) =
          Mbase * ∑ S ∈ M1.powerset.filter (fun S => S.card < 2 * r), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
      rw [hfac]
      have hma := (abs_le.mp (brun_main_term_approx M1 g (2 * r) hg0 hg1 hK)).1
      have := mul_le_mul_of_nonneg_left hma hMbase_pos.le
      linarith
    have herr_sub : (∑ S ∈ M1.powerset.filter (fun S => S.card < 2 * r), (Dslice S 1 + Bter)) ≤
        (∑ S ∈ brunSubsets L0 m, Dslice S 1) + ((brunSubsets L0 m).card : ℝ) * Bter := by
      calc _ ≤ ∑ S ∈ brunSubsets L0 m, (Dslice S 1 + Bter) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_s (fun S _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by dsimp only [Bter]; positivity))
        _ = (∑ S ∈ brunSubsets L0 m, Dslice S 1) + ((brunSubsets L0 m).card : ℝ) * Bter := by
            rw [Finset.sum_add_distrib]; simp
    linarith
  -- Band 3 Brun upper bound
  have hBand3_up : (∑ q ∈ B3, (((P.filter (fun x => BadPrime q A0 x)).filter
      (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℝ)) ≤
      (1 / 4 : ℝ) * (Mbase * W) +
      (∑ q ∈ B3, ∑ S ∈ brunSubsets L0 m, Dslice S q) +
      (B3.card : ℝ) * ((brunSubsets L0 m).card : ℝ) * Bter := by
    have hsingle : ∀ q ∈ B3,
        (((P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℝ) ≤
        (5 / 4 : ℝ) * (Mbase * W) * (((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2) +
        (∑ S ∈ brunSubsets L0 m, Dslice S q) + ((brunSubsets L0 m).card : ℝ) * Bter := by
      intro q hq
      have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
      have hq_ne1 : q ≠ 1 := hq_pr.ne_one
      have hbrun_int := brun_avg_upper (P.filter (fun x => BadPrime q A0 x)) M1 A0 r
      have hbrun : (((P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℝ) ≤
          ∑ S ∈ brunSubsets L0 m,
            (-1 : ℝ) ^ S.card * (((P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ S, BadPrime p A0 x)).card : ℝ) := by
        have hc : ((((P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℤ) : ℝ) ≤
            ((∑ S ∈ brunSubsets L0 m,
            (-1 : ℤ) ^ S.card * (((P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ S, BadPrime p A0 x)).card : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hbrun_int
        push_cast at hc; exact hc
      have hsplit : (∑ S ∈ brunSubsets L0 m,
            (-1 : ℝ) ^ S.card * (((P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ S, BadPrime p A0 x)).card : ℝ)) ≤
          (∑ S ∈ brunSubsets L0 m, (-1 : ℝ) ^ S.card * (Mbase * (∏ p ∈ S, g p) * (((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2))) +
          (∑ S ∈ brunSubsets L0 m, (Dslice S q + Bter)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro S hS
        have happrox := card_epochPool_filter_approx (L0 := L0) (m := m) (q := q) (ω := ω) (A := A) (S := S)
          hLm hS (Finset.mem_insert_of_mem hq)
        have hfeq : P.filter (fun x => (∀ p ∈ S, BadPrime p A0 x) ∧ (q ≠ 1 → BadPrime q A0 x)) =
            (P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ S, BadPrime p A0 x) := by
          ext x; simp only [Finset.mem_filter]; tauto
        rw [hfeq, if_neg hq_ne1] at happrox
        have habs := abs_le.mp happrox
        rcases Nat.even_or_odd S.card with he | ho <;> [rw [he.neg_one_pow]; rw [ho.neg_one_pow]] <;> linarith
      have hmain_le : (∑ S ∈ brunSubsets L0 m,
            (-1 : ℝ) ^ S.card * (Mbase * (∏ p ∈ S, g p) * (((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2))) ≤
          (5 / 4 : ℝ) * (Mbase * W) * (((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2) := by
        have hfac : (∑ S ∈ brunSubsets L0 m,
              (-1 : ℝ) ^ S.card * (Mbase * (∏ p ∈ S, g p) * (((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2))) =
            (Mbase * (((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2)) *
            (∑ S ∈ brunSubsets L0 m, (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
        rw [hfac]
        have hma := (abs_le.mp (brun_main_term_approx M1 g (2 * r + 1) hg0 hg1 hK1)).2
        have := mul_le_mul_of_nonneg_left hma (show 0 ≤ Mbase * (((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2) by positivity)
        linarith
      have herr_eq : (∑ S ∈ brunSubsets L0 m, (Dslice S q + Bter)) =
          (∑ S ∈ brunSubsets L0 m, Dslice S q) + ((brunSubsets L0 m).card : ℝ) * Bter := by
        rw [Finset.sum_add_distrib]; simp
      linarith
    have hsum_gq : (∑ q ∈ B3, ((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2) ≤ 1 / 5 := by
      have hA0_le : (A0.card : ℝ) ≤ 2 * L ^ 2 * Real.log L / (10 ^ 10 : ℝ) := by
        have h1 : A0.card ≤ epochK L0 m + 1 := le_trans (Finset.card_insert_le _ _) (by have := hA.2.2.2.1; omega)
        have h2 : (A0.card : ℝ) ≤ (epochK L0 m : ℝ) + 1 := by exact_mod_cast h1
        have h3 : (epochK L0 m : ℝ) ≤ L ^ 2 * Real.log L / (10 ^ 10 : ℝ) := Nat.floor_le (by positivity)
        nlinarith
      have hlogz2 : Real.log L ≤ Real.log (z2 : ℝ) := Real.log_le_log (by linarith) (by nlinarith)
      have htail3 := tail_inv_p2_32 (W := z3) hz2_2
      have hdiv3 : 32 / ((z2 : ℝ) * Real.log (z2 : ℝ)) ≤ 64 / (L ^ 2 * Real.log L) := by
        have hden : ((1 / 2 : ℝ) * L ^ 2) * Real.log L ≤ (z2 : ℝ) * Real.log (z2 : ℝ) :=
          mul_le_mul hz2_ge hlogz2 (by linarith) (by positivity)
        calc 32 / ((z2 : ℝ) * Real.log (z2 : ℝ))
            ≤ 32 / (((1 / 2 : ℝ) * L ^ 2) * Real.log L) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          _ = 64 / (L ^ 2 * Real.log L) := by ring
      calc ∑ q ∈ B3, ((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2
          ≤ ∑ q ∈ B3, (A0.card : ℝ) * ((1 : ℝ) / (q : ℝ) ^ 2) := by
            apply Finset.sum_le_sum; intro q hq; rw [mul_one_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast card_badResModSq_le q A0 (Finset.mem_filter.mp hq).2.pos) (by positivity)
        _ = (A0.card : ℝ) * ∑ q ∈ B3, (1 : ℝ) / (q : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * L ^ 2 * Real.log L / (10 ^ 10 : ℝ)) * (64 / (L ^ 2 * Real.log L)) :=
            mul_le_mul hA0_le (le_trans htail3 hdiv3) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 128 / (10 ^ 10 : ℝ) := by field_simp [show L ≠ 0 by linarith, show Real.log L ≠ 0 by linarith]; ring
        _ ≤ 1 / 5 := by norm_num
    calc ∑ q ∈ B3, (((P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℝ)
        ≤ ∑ q ∈ B3, ((5 / 4 : ℝ) * (Mbase * W) * (((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2) +
            (∑ S ∈ brunSubsets L0 m, Dslice S q) + ((brunSubsets L0 m).card : ℝ) * Bter) :=
          Finset.sum_le_sum hsingle
      _ = (5 / 4 : ℝ) * (Mbase * W) * (∑ q ∈ B3, ((badResModSq q A0).card : ℝ) / (q : ℝ) ^ 2) +
            (∑ q ∈ B3, ∑ S ∈ brunSubsets L0 m, Dslice S q) +
            (B3.card : ℝ) * ((brunSubsets L0 m).card : ℝ) * Bter := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
      _ ≤ (1 / 4 : ℝ) * (Mbase * W) +
            (∑ q ∈ B3, ∑ S ∈ brunSubsets L0 m, Dslice S q) +
            (B3.card : ℝ) * ((brunSubsets L0 m).card : ℝ) * Bter := by
          have := mul_le_mul_of_nonneg_left hsum_gq (show 0 ≤ (5 / 4 : ℝ) * (Mbase * W) by positivity)
          linarith
  -- Combine Band 1 + Band 3 discrepancy and Tstar errors
  have h1_not_B3 : (1 : ℕ) ∉ B3 := by intro h; exact (Finset.mem_filter.mp h).2.ne_one rfl
  have hD_comb : (∑ S ∈ brunSubsets L0 m, Dslice S 1) + (∑ q ∈ B3, ∑ S ∈ brunSubsets L0 m, Dslice S q) =
      epochDiscrep L0 m ω := by
    rw [Finset.sum_comm (s := B3), ← Finset.sum_add_distrib]
    unfold epochDiscrep band3Choices
    apply Finset.sum_congr rfl; intro S _
    rw [Finset.sum_insert h1_not_B3]
  have hBter_comb : ((brunSubsets L0 m).card : ℝ) * Bter + (B3.card : ℝ) * ((brunSubsets L0 m).card : ℝ) * Bter =
      ((brunSubsets L0 m).card : ℝ) * ((band3Choices L0 m).card : ℝ) * Bter := by
    have hc : (band3Choices L0 m).card = B3.card + 1 := Finset.card_insert_of_not_mem h1_not_B3
    have hcr : ((band3Choices L0 m).card : ℝ) = (B3.card : ℝ) + 1 := by exact_mod_cast hc
    rw [hcr]; ring
  -- Band 4 tail
  have hBand4_le : (∑ q ∈ B4, ∑ a ∈ A0, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)) ≤
      (1 / 16 : ℝ) * (Mbase * W) := by
    have hA0_L3 : (A0.card : ℝ) ≤ L ^ 3 := by
      have h1 : A0.card ≤ epochK L0 m + 1 := le_trans (Finset.card_insert_le _ _) (by have := hA.2.2.2.1; omega)
      have h2 : (A0.card : ℝ) ≤ (epochK L0 m : ℝ) + 1 := by exact_mod_cast h1
      have h3 : (epochK L0 m : ℝ) ≤ L ^ 2 * Real.log L / (10 ^ 10 : ℝ) := Nat.floor_le (by positivity)
      nlinarith
    have hinner : ∀ q ∈ B4, (∑ a ∈ A0, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)) ≤
        (A0.card : ℝ) * (3 * (X : ℝ) / (q : ℝ) ^ 2) := by
      intro q hq
      have hq_pr := (Finset.mem_filter.mp hq).2
      have hq_le4 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hq2_le : q ^ 2 ≤ 2 * X := by
        have h1 := Nat.mul_le_mul hq_le4 hq_le4; have h2 := Nat.sqrt_le (2 * X); simpa [sq] using le_trans h1 h2
      have hq2r : (q : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by exact_mod_cast hq2_le
      calc ∑ a ∈ A0, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)
          ≤ ∑ _a ∈ A0, (3 * (X : ℝ) / (q : ℝ) ^ 2) := by
            apply Finset.sum_le_sum; intro a _
            have h1 := card_filter_dvd_add_le a X (q ^ 2) (pow_pos hq_pr.pos 2)
            have h2 : (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ) ≤ ((X / q ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
            have hdiv : ((X / q ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (q : ℝ) ^ 2 := by
              rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (q ^ 2)
            have hone : (1 : ℝ) ≤ 2 * (X : ℝ) / (q : ℝ) ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
            have hadd : (X : ℝ) / (q : ℝ) ^ 2 + 2 * (X : ℝ) / (q : ℝ) ^ 2 = 3 * (X : ℝ) / (q : ℝ) ^ 2 := by ring
            linarith
        _ = (A0.card : ℝ) * (3 * (X : ℝ) / (q : ℝ) ^ 2) := by simp
    have hlogz3 : (1 : ℝ) ≤ Real.log (z3 : ℝ) := by
      have h1 : Real.exp 1 ≤ (z3 : ℝ) := by linarith [Real.exp_one_lt_d9, Real.add_one_le_exp (L / 32)]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (z3 : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
    have htail4 := tail_inv_p2_32 (W := Nat.sqrt (2 * X)) hz3_2
    have hdiv4 : 32 / ((z3 : ℝ) * Real.log (z3 : ℝ)) ≤ 64 / Real.exp (L / 32) := by
      have hden : (1 / 2 : ℝ) * Real.exp (L / 32) ≤ (z3 : ℝ) * Real.log (z3 : ℝ) := by nlinarith
      calc 32 / ((z3 : ℝ) * Real.log (z3 : ℝ)) ≤ 32 / ((1 / 2 : ℝ) * Real.exp (L / 32)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        _ = 64 / Real.exp (L / 32) := by ring
    have h4_bd : (∑ q ∈ B4, ∑ a ∈ A0, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)) ≤
        192 * L ^ 3 * Real.exp (31 * L / 32) := by
      calc _ ≤ ∑ q ∈ B4, (A0.card : ℝ) * (3 * (X : ℝ) / (q : ℝ) ^ 2) := Finset.sum_le_sum hinner
        _ = (A0.card : ℝ) * (3 * (X : ℝ)) * ∑ q ∈ B4, (1 : ℝ) / (q : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
        _ ≤ (L ^ 3 * (3 * Real.exp L)) * (64 / Real.exp (L / 32)) :=
            mul_le_mul (mul_le_mul hA0_L3 (by linarith) (by positivity) (by positivity))
              (le_trans htail4 hdiv4) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 192 * L ^ 3 * Real.exp (31 * L / 32) := by
            have hde : Real.exp L / Real.exp (L / 32) = Real.exp (31 * L / 32) := by rw [← Real.exp_sub]; congr 1; ring
            rw [← hde]; ring
    have hgap4 : 64 * (192 * L ^ 3) ≤ Real.exp (L / 128) := by
      have := cube_mul_49152_le_exp_div_128 hLm; nlinarith
    have heq4 : Real.exp (L / 128) * Real.exp (31 * L / 32) = Real.exp (125 * L / 128) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (31 * L / 32)]
  have hA_le : (A.card : ℝ) ≤ (1 / 16 : ℝ) * (Mbase * W) := by
    have h1 : (A.card : ℝ) ≤ L ^ 3 := by
      have h2 : (A.card : ℝ) ≤ (epochK L0 m : ℝ) := by exact_mod_cast hA.2.2.2.1
      have h3 : (epochK L0 m : ℝ) ≤ L ^ 2 * Real.log L / (10 ^ 10 : ℝ) := Nat.floor_le (by positivity)
      nlinarith
    have h2 := cube_mul_49152_le_exp_div_128 hLm
    have h3 : Real.exp (L / 128) ≤ Real.exp (125 * L / 128) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hunion : ((P.filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℝ) ≤
      ((P.filter (fun x => (∀ p ∈ M1 ∪ B3 ∪ B4, ¬ BadPrime p A0 x) ∧ x ∉ A)).card : ℝ) +
      (∑ q ∈ B3, (((P.filter (fun x => BadPrime q A0 x)).filter (fun x => ∀ p ∈ M1, ¬ BadPrime p A0 x)).card : ℝ)) +
      (∑ q ∈ B4, ∑ a ∈ A0, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)) +
      (A.card : ℝ) := by exact_mod_cast card_epochPool_band1_le_good_add_bad (L0 := L0) (m := m) (ω := ω) (A := A)
  have hgood_pos : (0 : ℝ) < ((P.filter (fun x => (∀ p ∈ M1 ∪ B3 ∪ B4, ¬ BadPrime p A0 x) ∧ x ∉ A)).card : ℝ) := by
    have hpos_mw : 0 < Mbase * W := mul_pos hMbase_pos hW_pos
    linarith
  have hgood_card : 0 < (P.filter (fun x => (∀ p ∈ M1 ∪ B3 ∪ B4, ¬ BadPrime p A0 x) ∧ x ∉ A)).card := by
    exact_mod_cast hgood_pos
  rcases Finset.card_pos.mp hgood_card with ⟨x, hx⟩
  have hx1 := Finset.mem_filter.mp hx
  have hxP : x ∈ P := hx1.1
  have hxBands := hx1.2.1
  have hxNotA : x ∉ A := hx1.2.2
  have hxP_spec := (Finset.mem_filter.mp hxP).2
  have hxIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hxP).1
  have hx4 : x % 4 = 1 := hxP_spec.1
  have hx_in_y1 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ y1 → inHalfSet p (ω p) x = true := by
    intro p hp hne2 hple
    by_cases hle1 : p ≤ z1
    · exact (hxP_spec.2.1 p (Finset.mem_erase.mpr ⟨hne2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩⟩)).1
    · exact hxP_spec.2.2 p (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hple⟩, hp⟩)
  have hmem_bands : ∀ p : ℕ, p.Prime → z1 < p → p ≤ Nat.sqrt (2 * X) → p ∈ M1 ∪ B3 ∪ B4 := by
    intro p hp hgt hle
    by_cases h1 : p ≤ y1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, h1⟩, hp⟩)))
    · by_cases h2 : p ≤ z2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2⟩, hp⟩)))
      · by_cases h3 : p ≤ z3
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h3⟩, hp⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hle⟩, hp⟩)
  refine ⟨x, hxNotA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hasSquarefreeSums_insert hA.1
    · rw [squarefree_iff_no_prime_sq_dvd (by omega)]
      intro p hp hp2
      by_cases h2 : p = 2
      · subst h2; intro hdvd
        have h4d : 4 ∣ x + x := by simpa using hdvd
        have := Nat.mod_eq_zero_of_dvd h4d; omega
      · by_cases hle1 : p ≤ z1
        · have hxh := hx_in_y1 p hp h2 (le_trans hle1 hz1_y1)
          exact not_dvd_sq_add_of_inHalfSet hp h2 hxh hxh
        · have hps : p ≤ Nat.sqrt (2 * X) := by rw [Nat.le_sqrt]; rw [sq] at hp2; omega
          have hnb := hxBands p (hmem_bands p hp (by omega) hps)
          intro hdvd
          have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
          have hcop : Nat.Coprime (p ^ 2) 2 := Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr (by omega))
          have hpx : p ^ 2 ∣ x := hcop.dvd_of_dvd_mul_left (by simpa [two_mul] using hdvd)
          exact hnb ⟨0, Finset.mem_insert_self 0 A, by simpa using hpx⟩
    · intro a ha
      rw [squarefree_iff_no_prime_sq_dvd (by omega)]
      intro p hp hp2
      by_cases h2 : p = 2
      · subst h2; exact fun hdvd => not_badPrime_two_of_mod_four hA.2.1 hx4 ⟨a, ha, hdvd⟩
      · by_cases hle1 : p ≤ z1
        · have hnb := (hxP_spec.2.1 p (Finset.mem_erase.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩⟩)).2
          exact fun hdvd => hnb ⟨a, ha, hdvd⟩
        · have haX : a ≤ X := hA.2.2.1 a ha
          have hps : p ≤ Nat.sqrt (2 * X) := by rw [Nat.le_sqrt]; rw [sq] at hp2; omega
          have hnb := hxBands p (hmem_bands p hp (by omega) hps)
          exact fun hdvd => hnb ⟨a, Finset.mem_insert_of_mem ha, hdvd⟩
  · intro a ha; rcases Finset.mem_insert.mp ha with rfl | haA; exact hx4; exact hA.2.1 a haA
  · intro a ha; rcases Finset.mem_insert.mp ha with rfl | haA; exact hxIcc.2; exact hA.2.2.1 a haA
  · rw [Finset.card_insert_of_not_mem hxNotA]; omega
  · intro p hp hne2 hpy0 a ha
    rcases Finset.mem_insert.mp ha with rfl | haA
    · exact hx_in_y1 p hp hne2 (le_trans hpy0 (epochY1_mono hL0 (Nat.zero_le m)))
    · exact hA.2.2.2.2.1 p hp hne2 hpy0 a haA
  · intro ℓ hℓm p hp hne2 hpy1
    have hxh : inHalfSet p (ω p) x = true := hx_in_y1 p hp hne2 (le_trans hpy1 (epochY1_mono hL0 (by omega)))
    have heq : (insert x A).filter (fun a => inHalfSet p (ω p) a = false) =
        A.filter (fun a => inHalfSet p (ω p) a = false) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | haA, hf⟩; simp [hxh] at hf; exact ⟨haA, hf⟩
      · rintro ⟨haA, hf⟩; exact ⟨Or.inr haA, hf⟩
    rw [heq]; exact hA.2.2.2.2.2 ℓ hℓm p hp hne2 hpy1

/-- Fill epoch m from any valid set A up to exact cardinality epochK L0 m. -/
theorem epoch_fill {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) {ω : (p : ℕ) → HalfChoice p}
    {m : ℕ} (hgood : EpochGood L0 m ω) {A : Finset ℕ} (hA : EpochInv L0 ω m A) :
    ∃ B : Finset ℕ, A ⊆ B ∧ B.card = epochK L0 m ∧ EpochInv L0 ω m B := by
  set d : ℕ := epochK L0 m - A.card
  have hd : A.card + d = epochK L0 m := Nat.add_sub_of_le hA.2.2.2.1
  clear_value d
  induction d generalizing A with
  | zero => exact ⟨A, Finset.Subset.refl A, by omega, hA⟩
  | succ k ih =>
    have hlt : A.card < epochK L0 m := by omega
    rcases epoch_add_one hL0 hgood hA hlt with ⟨x, hxNotA, hA1⟩
    rcases ih hA1 (by rw [Finset.card_insert_of_not_mem hxNotA]; omega) with ⟨B, hsub, hcard, hB⟩
    exact ⟨B, Finset.Subset.trans (Finset.subset_insert x A) hsub, hcard, hB⟩

end Erdos1103
