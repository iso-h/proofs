import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Erdos1103.BonferroniZero

namespace Erdos1103

private def configEquivSplit {A B : Finset ℕ} (hAB : A ⊆ B) :
    Config B ≃ Config A × Config (B \ A) where
  toFun ω := (fun p => ω ⟨p.1, hAB p.2⟩, fun p => ω ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩)
  invFun pair p :=
    if h : p.1 ∈ A then pair.1 ⟨p.1, h⟩
    else pair.2 ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, h⟩⟩
  left_inv ω := by
    funext ⟨p, hp⟩
    dsimp only
    split_ifs <;> rfl
  right_inv pair := by
    rcases pair with ⟨ω1, ω2⟩
    apply Prod.ext
    · funext ⟨p, hp⟩; simp [hp]
    · funext ⟨p, hp⟩
      have hna : p ∉ A := (Finset.mem_sdiff.mp hp).2
      simp [hna]

/-- Marginal expectation of a function depending only on coordinates A ⊆ B. -/
theorem finExp_config_restrict {A B : Finset ℕ} (hAB : A ⊆ B) (f : Config A → ℝ) :
    finExp (fun ω : Config B => f (fun p => ω ⟨p.1, hAB p.2⟩)) = finExp f := by
  set e := configEquivSplit hAB
  have hcard : (Fintype.card (Config B) : ℝ) =
      (Fintype.card (Config A) : ℝ) * (Fintype.card (Config (B \ A)) : ℝ) := by
    have h1 : Fintype.card (Config B) = Fintype.card (Config A × Config (B \ A)) :=
      Fintype.card_congr e
    rw [h1, Fintype.card_prod]; push_cast; rfl
  have hsum : (∑ ω : Config B, f (fun p => ω ⟨p.1, hAB p.2⟩)) =
      (∑ ω1 : Config A, f ω1) * (Fintype.card (Config (B \ A)) : ℝ) := by
    have h1 : (∑ ω : Config B, f (fun p => ω ⟨p.1, hAB p.2⟩)) =
        ∑ pair : Config A × Config (B \ A), f pair.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h1, Fintype.sum_prod_type]
    simp [Finset.sum_mul]
  have hpos : (Fintype.card (Config (B \ A)) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  unfold finExp
  rw [hsum, hcard, mul_div_mul_right _ _ hpos]

/-- Doubling log-scale schedule L_m = 2^m * L0. -/
noncomputable def epochL (L0 : ℝ) (m : ℕ) : ℝ := (2 : ℝ) ^ m * L0
noncomputable def epochX (L0 : ℝ) (m : ℕ) : ℕ := Nat.floor (Real.exp (epochL L0 m))
noncomputable def epochZ1 (L0 : ℝ) (m : ℕ) : ℕ := Nat.floor (epochL L0 m / 64)
noncomputable def epochY1 (L0 : ℝ) (m : ℕ) : ℕ := Nat.floor (epochL L0 m * Real.log (epochL L0 m) / 2048)
noncomputable def epochZ2 (L0 : ℝ) (m : ℕ) : ℕ := Nat.floor ((epochL L0 m) ^ 2)
noncomputable def epochZ3 (L0 : ℝ) (m : ℕ) : ℕ := Nat.floor (Real.exp (epochL L0 m / 32))
noncomputable def epochR (L0 : ℝ) (m : ℕ) : ℕ := Nat.floor (epochL L0 m / (128 * Real.log (epochL L0 m)))

noncomputable def bandB1 (L0 : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.Ioc (epochZ1 L0 m) (epochY1 L0 m)).filter Nat.Prime

noncomputable def bandB2 (L0 : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.Ioc (epochY1 L0 m) (epochZ2 L0 m)).filter Nat.Prime

noncomputable def bandB3 (L0 : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.Ioc (epochZ2 L0 m) (epochZ3 L0 m)).filter Nat.Prime

noncomputable def bandM1 (L0 : ℝ) (m : ℕ) : Finset ℕ :=
  bandB1 L0 m ∪ bandB2 L0 m

noncomputable def brunSubsets (L0 : ℝ) (m : ℕ) : Finset (Finset ℕ) :=
  (bandM1 L0 m).powerset.filter (fun S => S.card < 2 * epochR L0 m + 1)

noncomputable def band3Choices (L0 : ℝ) (m : ℕ) : Finset ℕ :=
  insert 1 (bandB3 L0 m)

noncomputable def epochQtot (L0 : ℝ) (m : ℕ) (S : Finset ℕ) (q : ℕ) : ℕ :=
  primorialSq (epochZ1 L0 m) * (∏ p ∈ S, p ^ 2) * q ^ 2

/-- Total uniform AP discrepancy across all Brun subsets S and Band-3 primes q at epoch m. -/
noncomputable def epochDiscrep (L0 : ℝ) (m : ℕ) (ω : (p : ℕ) → HalfChoice p) : ℝ :=
  ∑ S ∈ brunSubsets L0 m, ∑ q ∈ band3Choices L0 m,
    ∑ r ∈ Finset.range (epochQtot L0 m S q),
      |poolCount (bandB1 L0 m \ S)
          ((Finset.Icc 1 (epochX L0 m)).filter (fun x => x % epochQtot L0 m S q = r))
          (fun p => ω p.1) -
        (1 / 2 : ℝ) ^ (bandB1 L0 m \ S).card *
          ((Tstar (bandB1 L0 m \ S)
            ((Finset.Icc 1 (epochX L0 m)).filter (fun x => x % epochQtot L0 m S q = r))).card : ℝ)|

/-- Epoch-m goodness predicate depending only on primes in bandB1 L0 m. -/
def EpochGood (L0 : ℝ) (m : ℕ) (ω : (p : ℕ) → HalfChoice p) : Prop :=
  epochDiscrep L0 m ω ≤
    Real.exp (-epochL L0 m / 24) * (1 / 2 : ℝ) ^ (bandB1 L0 m).card * (epochX L0 m : ℝ)

lemma log_le_linear_div {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    Real.log L ≤ L / c + Real.log c := by
  have h1 := Real.add_one_le_exp (Real.log (L / c))
  rw [Real.exp_log (div_pos hL hc)] at h1
  rw [Real.log_div (ne_of_gt hL) (ne_of_gt hc)] at h1
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

lemma log_three_le_two : Real.log 3 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

lemma log_le_sqrt_div_3000 {L : ℝ} (hL : (10 ^ 12 : ℝ) ≤ L) :
    (2688 * Real.log L) ^ 2 ≤ L := by
  have hLpos : 0 < L := by linarith
  have hlog2e16 : Real.log (2 ^ 16 : ℝ) ≤ 16 := by
    rw [Real.log_pow]; push_cast; linarith [log_two_le_one]
  have hlog_sq : Real.log (Real.sqrt L) ≤ Real.sqrt L / (2 ^ 16 : ℝ) + 16 := by
    have hspos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
    have h1 := log_le_linear_div hspos (show (0 : ℝ) < (2 ^ 16 : ℝ) by norm_num)
    linarith
  have hlogL : Real.log L = 2 * Real.log (Real.sqrt L) := by
    have h1 : Real.log (Real.sqrt L ^ 2) = 2 * Real.log (Real.sqrt L) := by
      rw [Real.log_pow]; norm_num
    rw [Real.sq_sqrt hLpos.le] at h1
    exact h1
  have hsqrt_ge : (10 ^ 6 : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hLpos.le]; norm_num; linarith
  have hbound : 2688 * Real.log L ≤ Real.sqrt L := by
    rw [hlogL]; linarith
  have hnn : 0 ≤ 2688 * Real.log L := by
    have : (1 : ℝ) ≤ L := by linarith
    have := Real.log_nonneg this
    positivity
  have hsq : (2688 * Real.log L) ^ 2 ≤ (Real.sqrt L) ^ 2 := pow_le_pow_left₀ hnn hbound 2
  rwa [Real.sq_sqrt hLpos.le] at hsq

lemma log_le_div_10000 {L : ℝ} (hL : (10 ^ 12 : ℝ) ≤ L) :
    Real.log L ≤ L / 10000 := by
  have h1 := log_le_sqrt_div_3000 hL
  have hLpos : 0 < L := by linarith
  have hnn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  nlinarith

lemma log_ge_twenty {L : ℝ} (hL : (10 ^ 12 : ℝ) ≤ L) :
    (20 : ℝ) ≤ Real.log L := by
  have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have he20 : Real.exp 20 ≤ (3 : ℝ) ^ 20 := by
    have h1 : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 20
  have h320 : (3 : ℝ) ^ 20 ≤ L := by norm_num at *; linarith
  calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
    _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 20) (le_trans he20 h320)

lemma card_bandB1_le {L0 : ℝ} {m : ℕ} (hL : (10 ^ 12 : ℝ) ≤ epochL L0 m) :
    ((bandB1 L0 m).card : ℝ) ≤ epochL L0 m / 128 := by
  set L := epochL L0 m
  have hlog20 := log_ge_twenty hL
  have hy1_le : (epochY1 L0 m : ℝ) ≤ L * Real.log L / 2048 := Nat.floor_le (by positivity)
  have hy1_lo : L * Real.log L / 2048 - 1 ≤ (epochY1 L0 m : ℝ) :=
    le_of_lt (Nat.sub_one_lt_floor _)
  have hy1_ge : L / 4096 ≤ (epochY1 L0 m : ℝ) := by nlinarith
  have hy1_2 : 2 ≤ epochY1 L0 m := by
    have : (2 : ℝ) ≤ (epochY1 L0 m : ℝ) := by linarith
    exact_mod_cast this
  have hsub : bandB1 L0 m ⊆ primesUpTo (epochY1 L0 m) := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hp1.1).2; omega), hp1.2⟩
  have hcard_le : ((bandB1 L0 m).card : ℝ) ≤ (primeCount (epochY1 L0 m) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hpc := primeCount_le_eight_div_log hy1_2
  have hlog_y1 : (1 / 2 : ℝ) * Real.log L ≤ Real.log (epochY1 L0 m : ℝ) := by
    have hsq : L ≤ (epochY1 L0 m : ℝ) ^ 2 := by nlinarith
    have h1 : Real.log L ≤ Real.log ((epochY1 L0 m : ℝ) ^ 2) := Real.log_le_log (by linarith) hsq
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hdiv : 8 * (epochY1 L0 m : ℝ) / Real.log (epochY1 L0 m : ℝ) ≤
      8 * (L * Real.log L / 2048) / ((1 / 2 : ℝ) * Real.log L) := by
    apply div_le_div₀ (by positivity) (by linarith) (by positivity) hlog_y1
  have hsimp : 8 * (L * Real.log L / 2048) / ((1 / 2 : ℝ) * Real.log L) = L / 128 := by
    have hne : Real.log L ≠ 0 := by linarith
    field_simp [hne]; ring
  linarith

/-- Large-I (and diagonal) upper bound on Sigma_I via CRT over 2^|I| sign choices. -/
theorem sigma_I_crude_le {X Q r : ℕ} {B I : Finset ℕ}
    (hQ : 0 < Q) (hr : r < Q) (hQX : Q ≤ X)
    (hB_odd : ∀ p ∈ B, p.Prime ∧ p ≠ 2)
    (hB_cop : ∀ p ∈ B, Nat.Coprime Q (p ^ 2))
    (hI_sub : I ⊆ B) :
    (∑ x ∈ Tstar B ((Finset.Icc 1 X).filter (fun x => x % Q = r)),
      ∑ y ∈ Tstar B ((Finset.Icc 1 X).filter (fun x => x % Q = r)),
        ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                  (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) ≤
      2 * ((X : ℝ) / (Q : ℝ)) ^ 2 * ((2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) +
      2 * ((X : ℝ) / (Q : ℝ)) * (2 : ℝ) ^ I.card := by
  classical
  set T := (Finset.Icc 1 X).filter (fun x => x % Q = r)
  set QI := ∏ p ∈ I, p ^ 2
  have hI_odd : ∀ p ∈ I, p.Prime ∧ p ≠ 2 := fun p hp => hB_odd p (hI_sub hp)
  have hI_pr : ∀ p ∈ I, p.Prime := fun p hp => (hI_odd p hp).1
  have hI_cop : ∀ p ∈ I, Nat.Coprime Q (p ^ 2) := fun p hp => hB_cop p (hI_sub hp)
  have hQI_pos : 0 < QI := Finset.prod_pos fun p hp => pow_pos (hI_pr p hp).pos 2
  have hinner : ∀ x ∈ Tstar B T,
      (∑ y ∈ Tstar B T, ∏ p ∈ I,
        ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
         (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) ≤
      (2 : ℝ) ^ I.card * ((X : ℝ) / ((Q * QI : ℕ) : ℝ) + 1) := by
    intro x hx
    have hx_nz : ∀ p ∈ B, x % p ^ 2 ≠ 0 := (Finset.mem_filter.mp hx).2
    have hstep1 : ∀ y ∈ Tstar B T,
        (∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                   (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) ≤
        ∑ σ : (p : I) → Bool,
          ∏ p : I, (if y % p.1 ^ 2 = (if σ p then x % p.1 ^ 2 else p.1 ^ 2 - x % p.1 ^ 2) then (1 : ℝ) else 0) := by
      intro y hy
      have hy_nz : ∀ p ∈ B, y % p ^ 2 ≠ 0 := (Finset.mem_filter.mp hy).2
      have habs : (∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                             (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) ≤
          ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) +
                    (if p ^ 2 ∣ x + y then (1 : ℝ) else 0)) := by
        calc _ ≤ |∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                            (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))| := le_abs_self _
          _ = ∏ p ∈ I, |(if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                        (if p ^ 2 ∣ x + y then (1 : ℝ) else 0)| := Finset.abs_prod _ _
          _ ≤ ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) +
                        (if p ^ 2 ∣ x + y then (1 : ℝ) else 0)) := by
              apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
              intro p _
              split_ifs <;> norm_num
      refine le_trans habs ?_
      rw [← Finset.prod_coe_sort I, ← Fintype.prod_sum]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro p _
      have hpr := (hI_odd p.1 p.2).1
      have hne2 := (hI_odd p.1 p.2).2
      have h2m := two_mul_halfCount_add_one hpr hne2
      have hp2 : 0 < p.1 ^ 2 := pow_pos hpr.pos 2
      have hxlt : x % p.1 ^ 2 < p.1 ^ 2 := Nat.mod_lt x hp2
      have hylt : y % p.1 ^ 2 < p.1 ^ 2 := Nat.mod_lt y hp2
      have hx0 : x % p.1 ^ 2 ≠ 0 := hx_nz p.1 (hI_sub p.2)
      have hy0 : y % p.1 ^ 2 ≠ 0 := hy_nz p.1 (hI_sub p.2)
      have hiff1 : x % p.1 ^ 2 = y % p.1 ^ 2 ↔ y % p.1 ^ 2 = x % p.1 ^ 2 := eq_comm
      have hiff2 : p.1 ^ 2 ∣ x + y ↔ y % p.1 ^ 2 = p.1 ^ 2 - x % p.1 ^ 2 := by
        constructor
        · intro hdvd
          have hmod : (x % p.1 ^ 2 + y % p.1 ^ 2) % p.1 ^ 2 = 0 := by
            rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdvd
          rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
          have hk1 : k = 1 := by nlinarith
          omega
        · intro heq
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq]
          have hsum : x % p.1 ^ 2 + (p.1 ^ 2 - x % p.1 ^ 2) = p.1 ^ 2 := by omega
          rw [hsum, Nat.mod_self]
      simp only [Fintype.sum_bool, ite_true, ite_false, hiff1, hiff2]
    calc ∑ y ∈ Tstar B T, ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                                     (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))
        ≤ ∑ y ∈ Tstar B T, ∑ σ : (p : I) → Bool,
            ∏ p : I, (if y % p.1 ^ 2 = (if σ p then x % p.1 ^ 2 else p.1 ^ 2 - x % p.1 ^ 2) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hstep1
      _ = ∑ σ : (p : I) → Bool, ∑ y ∈ Tstar B T,
            ∏ p : I, (if y % p.1 ^ 2 = (if σ p then x % p.1 ^ 2 else p.1 ^ 2 - x % p.1 ^ 2) then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ _σ : (p : I) → Bool, ((X : ℝ) / ((Q * QI : ℕ) : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro σ _
          let res : ℕ → ℕ := fun p => if h : p ∈ I then (if σ ⟨p, h⟩ then x % p ^ 2 else p ^ 2 - x % p ^ 2) else 0
          have hres_lt : ∀ p ∈ I, res p < p ^ 2 := by
            intro p hp
            dsimp only [res]; rw [dif_pos hp]
            have hp2 : 0 < p ^ 2 := pow_pos (hI_pr p hp).pos 2
            have hxlt : x % p ^ 2 < p ^ 2 := Nat.mod_lt x hp2
            have hx0 : x % p ^ 2 ≠ 0 := hx_nz p (hI_sub hp)
            split_ifs <;> omega
          rcases crt_single_prime_sq_system hQ hr I res hI_pr hI_cop hres_lt with ⟨r1, hr1_lt, hr1_iff⟩
          have hind_le : (∑ y ∈ Tstar B T,
              ∏ p : I, (if y % p.1 ^ 2 = (if σ p then x % p.1 ^ 2 else p.1 ^ 2 - x % p.1 ^ 2) then (1 : ℝ) else 0)) ≤
              (((Finset.Icc 1 X).filter (fun y => y % (Q * QI) = r1)).card : ℝ) := by
            have hcard_eq : (∑ y ∈ Tstar B T,
                ∏ p : I, (if y % p.1 ^ 2 = (if σ p then x % p.1 ^ 2 else p.1 ^ 2 - x % p.1 ^ 2) then (1 : ℝ) else 0)) =
                (((Tstar B T).filter (fun y => ∀ p ∈ I, y % p ^ 2 = res p)).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              apply Finset.sum_congr rfl
              intro y _
              by_cases hall : ∀ p ∈ I, y % p ^ 2 = res p
              · rw [if_pos hall]
                apply Finset.prod_eq_one
                intro p _
                have h1 := hall p.1 p.2
                dsimp only [res] at h1; rw [dif_pos p.2] at h1
                rw [if_pos h1]
              · rw [if_neg hall]
                push_neg at hall
                rcases hall with ⟨q, hq, hneq⟩
                dsimp only [res] at hneq; rw [dif_pos hq] at hneq
                apply Finset.prod_eq_zero (Finset.mem_univ (⟨q, hq⟩ : I))
                rw [if_neg hneq]
            rw [hcard_eq]
            have hsub_y : (Tstar B T).filter (fun y => ∀ p ∈ I, y % p ^ 2 = res p) ⊆
                (Finset.Icc 1 X).filter (fun y => y % (Q * QI) = r1) := by
              intro y hy
              have hy1 := Finset.mem_filter.mp hy
              have hyT := (Finset.mem_filter.mp hy1.1).1
              have hyIcc := (Finset.mem_filter.mp hyT).1
              have hyQ := (Finset.mem_filter.mp hyT).2
              exact Finset.mem_filter.mpr ⟨hyIcc, (hr1_iff y).mp ⟨hyQ, hy1.2⟩⟩
            exact_mod_cast Finset.card_le_card hsub_y
          have happrox := (abs_le.mp (card_Icc_filter_mod_eq_approx (X := X) (Nat.mul_pos hQ hQI_pos) hr1_lt)).2
          linarith
      _ = (2 : ℝ) ^ I.card * ((X : ℝ) / ((Q * QI : ℕ) : ℝ) + 1) := by simp [Fintype.card_fun]
  have hTstar_le : ((Tstar B T).card : ℝ) ≤ 2 * ((X : ℝ) / (Q : ℝ)) := by
    have h1 : (Tstar B T).card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (T.card : ℝ) ≤ (X : ℝ) / (Q : ℝ) + 1 :=
      by linarith [(abs_le.mp (card_Icc_filter_mod_eq_approx (X := X) hQ hr)).2]
    have h3 : (1 : ℝ) ≤ (X : ℝ) / (Q : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hQ)]; exact_mod_cast hQX
    have h1r : ((Tstar B T).card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h1
    linarith
  calc ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
        ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                  (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))
      ≤ ∑ _x ∈ Tstar B T, ((2 : ℝ) ^ I.card * ((X : ℝ) / ((Q * QI : ℕ) : ℝ) + 1)) :=
        Finset.sum_le_sum hinner
    _ = ((Tstar B T).card : ℝ) * ((2 : ℝ) ^ I.card * ((X : ℝ) / ((Q * QI : ℕ) : ℝ) + 1)) := by simp
    _ ≤ (2 * ((X : ℝ) / (Q : ℝ))) * ((2 : ℝ) ^ I.card * ((X : ℝ) / ((Q * QI : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hTstar_le (by positivity)
    _ = 2 * ((X : ℝ) / (Q : ℝ)) ^ 2 * ((2 : ℝ) ^ I.card / (QI : ℝ)) +
        2 * ((X : ℝ) / (Q : ℝ)) * (2 : ℝ) ^ I.card := by
        push_cast
        have hQne : (Q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hQ)
        have hQIne : (QI : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hQI_pos)
        field_simp [hQne, hQIne]
        ring

/--
Master relative variance bound for any AP T = {x in [1, X] : x % Q = r} and B ⊆ bandB1 L0 m:
Var(poolCount B T) <= exp(-L / 3) * 4^(-|B|) * (X / Q)^2.
-/
theorem finVar_poolCount_ap_le {L0 : ℝ} {m Q r : ℕ} {B : Finset ℕ}
    (hL : (10 ^ 12 : ℝ) ≤ epochL L0 m)
    (hQ_pos : 0 < Q) (hQ_le : (Q : ℝ) ≤ Real.exp (3 * epochL L0 m / 16)) (hr : r < Q)
    (hB_sub : B ⊆ bandB1 L0 m)
    (hB_cop : ∀ p ∈ B, Nat.Coprime Q (p ^ 2)) :
    finExp (fun ω : Config B =>
      (poolCount B ((Finset.Icc 1 (epochX L0 m)).filter (fun x => x % Q = r)) ω -
        finExp (poolCount B ((Finset.Icc 1 (epochX L0 m)).filter (fun x => x % Q = r)))) ^ 2) ≤
      Real.exp (-epochL L0 m / 3) * (1 / 4 : ℝ) ^ B.card *
        ((epochX L0 m : ℝ) / (Q : ℝ)) ^ 2 := by
  classical
  set L := epochL L0 m
  set X := epochX L0 m
  set T := (Finset.Icc 1 X).filter (fun x => x % Q = r)
  have hlog20 := log_ge_twenty hL
  have hlog_small := log_le_div_10000 hL
  have hX_le : (X : ℝ) ≤ Real.exp L := Nat.floor_le (Real.exp_pos L).le
  have hX_ge : (1 / 2 : ℝ) * Real.exp L ≤ (X : ℝ) := by
    have h1 := le_of_lt (Nat.sub_one_lt_floor (Real.exp L))
    have h2 : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    linarith
  have hQX : Q ≤ X := by
    have h1 : Real.exp (3 * L / 16) ≤ (1 / 2 : ℝ) * Real.exp L := by
      have h2 : (2 : ℝ) ≤ Real.exp (13 * L / 16) := by linarith [Real.add_one_le_exp (13 * L / 16)]
      have h3 : Real.exp (3 * L / 16) * Real.exp (13 * L / 16) = Real.exp L := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (3 * L / 16)]
    have h2 : (Q : ℝ) ≤ (X : ℝ) := le_trans hQ_le (le_trans h1 hX_ge)
    exact_mod_cast h2
  have hz1_ge : L / 128 ≤ (epochZ1 L0 m : ℝ) := by
    have h1 := le_of_lt (Nat.sub_one_lt_floor (L / 64))
    linarith
  have hz1_2 : 2 ≤ epochZ1 L0 m := by
    have : (2 : ℝ) ≤ (epochZ1 L0 m : ℝ) := by linarith
    exact_mod_cast this
  have hB_odd : ∀ p ∈ B, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have hp1 := Finset.mem_filter.mp (hB_sub hp)
    have hgt := (Finset.mem_Ioc.mp hp1.1).1
    exact ⟨hp1.2, by omega⟩
  have hB_card : (B.card : ℝ) ≤ L / 128 := by
    have h1 : (B.card : ℝ) ≤ ((bandB1 L0 m).card : ℝ) := by exact_mod_cast Finset.card_le_card hB_sub
    exact le_trans h1 (card_bandB1_le hL)
  have h3B_le : (3 : ℝ) ^ B.card ≤ Real.exp (L / 64) := by
    have h1 : (3 : ℝ) ^ B.card = Real.exp ((B.card : ℝ) * Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have h2 := log_three_le_two
    nlinarith
  have hQX_ratio : (Q : ℝ) / (X : ℝ) ≤ 2 * Real.exp (-13 * L / 16) := by
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith [Real.exp_pos L]
    rw [div_le_iff₀ hXpos]
    have h1 : Real.exp (-13 * L / 16) * Real.exp L = Real.exp (3 * L / 16) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-13 * L / 16)]
  rw [finVar_poolCount hB_odd]
  have hXQ_pos : (0 : ℝ) < (X : ℝ) / (Q : ℝ) := div_pos (by linarith [Real.exp_pos L]) (Nat.cast_pos.mpr hQ_pos)
  have hgoal_eq : Real.exp (-L / 3) * (1 / 4 : ℝ) ^ B.card * ((X : ℝ) / (Q : ℝ)) ^ 2 =
      (1 / 4 : ℝ) ^ B.card * (Real.exp (-L / 3) * ((X : ℝ) / (Q : ℝ)) ^ 2) := by ring
  rw [hgoal_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set Pne := B.powerset.filter Finset.Nonempty
  set Y : ℝ := Real.exp (3 * L / 4)
  set Plarge := Pne.filter (fun I => Y < ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ))
  set Psmall := Pne.filter (fun I => ¬ Y < ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ))
  have hsplit_sum : (∑ I ∈ Pne, ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
        ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                  (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) =
      (∑ I ∈ Plarge, ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
        ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                  (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) +
      (∑ I ∈ Psmall, ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
        ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                  (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) :=
    (Finset.sum_filter_add_sum_filter_not Pne (fun I => Y < ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) _).symm
  rw [hsplit_sum]
  -- 1. Large-I bound
  have hLarge : (∑ I ∈ Plarge, ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
        ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                  (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) ≤
      (1 / 2 : ℝ) * Real.exp (-L / 3) * ((X : ℝ) / (Q : ℝ)) ^ 2 := by
    have hcrude : (∑ I ∈ Plarge, ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
          ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                    (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) ≤
        (2 * ((X : ℝ) / (Q : ℝ)) ^ 2) * (∑ I ∈ Plarge, (2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) +
        (2 * ((X : ℝ) / (Q : ℝ))) * (∑ I ∈ Plarge, (2 : ℝ) ^ I.card) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro I hI
      have hIsub : I ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
      exact sigma_I_crude_le hQ_pos hr hQX hB_odd hB_cop hIsub
    have hsum2I : (∑ I ∈ Plarge, (2 : ℝ) ^ I.card) ≤ (3 : ℝ) ^ B.card := by
      calc ∑ I ∈ Plarge, (2 : ℝ) ^ I.card
          ≤ ∑ I ∈ B.powerset, (2 : ℝ) ^ I.card := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro I hI; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
            · intro _ _ _; positivity
        _ = ∑ I ∈ B.powerset, ∏ _p ∈ I, (2 : ℝ) := by
            apply Finset.sum_congr rfl; intro I _; simp
        _ = ∏ _p ∈ B, (1 + (2 : ℝ)) := (Finset.prod_one_add _).symm
        _ = (3 : ℝ) ^ B.card := by norm_num
    have hL1 : 2 * ((X : ℝ) / (Q : ℝ)) * (3 : ℝ) ^ B.card ≤
        (1 / 4 : ℝ) * Real.exp (-L / 3) * ((X : ℝ) / (Q : ℝ)) ^ 2 := by
      have h1 : 2 * (3 : ℝ) ^ B.card * ((Q : ℝ) / (X : ℝ)) ≤ 4 * Real.exp (-51 * L / 64) := by
        have ha : (3 : ℝ) ^ B.card * ((Q : ℝ) / (X : ℝ)) ≤ Real.exp (L / 64) * (2 * Real.exp (-13 * L / 16)) :=
          mul_le_mul h3B_le hQX_ratio (by positivity) (Real.exp_pos _).le
        have hb : Real.exp (L / 64) * Real.exp (-13 * L / 16) = Real.exp (-51 * L / 64) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have h2 : 4 * Real.exp (-51 * L / 64) ≤ (1 / 4 : ℝ) * Real.exp (-L / 3) := by
        have hg : (16 : ℝ) ≤ Real.exp (89 * L / 192) := by linarith [Real.add_one_le_exp (89 * L / 192)]
        have heq : Real.exp (89 * L / 192) * Real.exp (-51 * L / 64) = Real.exp (-L / 3) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (-51 * L / 64)]
      have h3 : 2 * (3 : ℝ) ^ B.card * ((Q : ℝ) / (X : ℝ)) ≤ (1 / 4 : ℝ) * Real.exp (-L / 3) := le_trans h1 h2
      have hmul := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((X : ℝ) / (Q : ℝ)))
      have hsimp : 2 * (3 : ℝ) ^ B.card * ((Q : ℝ) / (X : ℝ)) * ((X : ℝ) / (Q : ℝ)) ^ 2 =
          2 * ((X : ℝ) / (Q : ℝ)) * (3 : ℝ) ^ B.card := by
        have hXne : (X : ℝ) ≠ 0 := by linarith [Real.exp_pos L]
        have hQne : (Q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hQ_pos)
        field_simp [hXne, hQne]
      linarith
    have hL2_sum : (∑ I ∈ Plarge, (2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) ≤
        9 * Real.exp (-3 * L / 8) := by
      have hterm : ∀ I ∈ Plarge, (2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) ≤
          Real.exp (-3 * L / 8) * ∏ p ∈ I, ((2 : ℝ) / (p : ℝ)) := by
        intro I hI
        have hgt : Y < ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) := (Finset.mem_filter.mp hI).2
        have hIsub : I ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
        set P := (∏ p ∈ I, (p : ℝ))
        have hP_pos : 0 < P := Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hB_odd p (hIsub hp)).1.pos
        have hQ_eq : ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) = P * P := by
          dsimp only [P]; push_cast; rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro p _; ring
        have hY_eq : Y = Real.exp (3 * L / 8) * Real.exp (3 * L / 8) := by
          dsimp only [Y]; rw [← Real.exp_add]; congr 1; ring
        have hP_ge : Real.exp (3 * L / 8) ≤ P := by
          by_contra hlt
          push_neg at hlt
          have hsq : P * P < Real.exp (3 * L / 8) * Real.exp (3 * L / 8) :=
            mul_lt_mul hlt hlt hP_pos.le hP_pos.le
          linarith
        have hprod2 : ∏ p ∈ I, ((2 : ℝ) / (p : ℝ)) = (2 : ℝ) ^ I.card / P := by
          rw [Finset.prod_div_distrib, Finset.prod_const]
        rw [hQ_eq, hprod2]
        have hinv : 1 / P ≤ Real.exp (-3 * L / 8) := by
          rw [show -3 * L / 8 = -(3 * L / 8) by ring, Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _) hP_ge
        have hrewrite : (2 : ℝ) ^ I.card / (P * P) = (1 / P) * ((2 : ℝ) ^ I.card / P) := by ring
        rw [hrewrite]
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
      have hprod_bound : (∑ I ∈ B.powerset, ∏ p ∈ I, ((2 : ℝ) / (p : ℝ))) ≤ 9 := by
        rw [← Finset.prod_one_add]
        have h1 : (∏ p ∈ B, (1 + (2 : ℝ) / (p : ℝ))) ≤ ∏ p ∈ B, Real.exp ((2 : ℝ) / (p : ℝ)) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro p _; linarith [Real.add_one_le_exp ((2 : ℝ) / (p : ℝ))]
        rw [← Real.exp_sum] at h1
        have hsum_le : (∑ p ∈ B, (2 : ℝ) / (p : ℝ)) ≤ 2 := by
          calc ∑ p ∈ B, (2 : ℝ) / (p : ℝ)
              ≤ ∑ _p ∈ B, (256 / L) := by
                apply Finset.sum_le_sum
                intro p hp
                have hgt : epochZ1 L0 m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hB_sub hp)).1).1
                have hp_ge : L / 128 ≤ (p : ℝ) := by
                  have : (epochZ1 L0 m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt.le
                  linarith
                calc (2 : ℝ) / (p : ℝ) ≤ 2 / (L / 128) :=
                      div_le_div_of_nonneg_left (by norm_num) (by linarith) hp_ge
                  _ = 256 / L := by ring
            _ = (B.card : ℝ) * (256 / L) := by simp
            _ ≤ (L / 128) * (256 / L) := mul_le_mul_of_nonneg_right hB_card (by positivity)
            _ = 2 := by field_simp [show L ≠ 0 by linarith]; ring
        have he2 : Real.exp 2 ≤ 9 := by
          have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos (1 : ℝ)]
        exact le_trans h1 (le_trans (Real.exp_le_exp.mpr hsum_le) he2)
      calc ∑ I ∈ Plarge, (2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)
          ≤ ∑ I ∈ Plarge, Real.exp (-3 * L / 8) * ∏ p ∈ I, ((2 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = Real.exp (-3 * L / 8) * ∑ I ∈ Plarge, ∏ p ∈ I, ((2 : ℝ) / (p : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (-3 * L / 8) * ∑ I ∈ B.powerset, ∏ p ∈ I, ((2 : ℝ) / (p : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro I hI; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
            · intro _ _ _; exact Finset.prod_nonneg fun _ _ => by positivity
        _ ≤ Real.exp (-3 * L / 8) * 9 := mul_le_mul_of_nonneg_left hprod_bound (Real.exp_pos _).le
        _ = 9 * Real.exp (-3 * L / 8) := by ring
    have hL2 : 2 * ((X : ℝ) / (Q : ℝ)) ^ 2 * (9 * Real.exp (-3 * L / 8)) ≤
        (1 / 4 : ℝ) * Real.exp (-L / 3) * ((X : ℝ) / (Q : ℝ)) ^ 2 := by
      have h1 : 18 * Real.exp (-3 * L / 8) ≤ (1 / 4 : ℝ) * Real.exp (-L / 3) := by
        have hg : (72 : ℝ) ≤ Real.exp (L / 24) := by linarith [Real.add_one_le_exp (L / 24)]
        have heq : Real.exp (L / 24) * Real.exp (-3 * L / 8) = Real.exp (-L / 3) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (-3 * L / 8)]
      nlinarith [sq_nonneg ((X : ℝ) / (Q : ℝ))]
    have hL1_step : 2 * ((X : ℝ) / (Q : ℝ)) * (∑ I ∈ Plarge, (2 : ℝ) ^ I.card) ≤
        2 * ((X : ℝ) / (Q : ℝ)) * (3 : ℝ) ^ B.card :=
      mul_le_mul_of_nonneg_left hsum2I (by positivity)
    have hL2_step : 2 * ((X : ℝ) / (Q : ℝ)) ^ 2 * (∑ I ∈ Plarge, (2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) ≤
        2 * ((X : ℝ) / (Q : ℝ)) ^ 2 * (9 * Real.exp (-3 * L / 8)) :=
      mul_le_mul_of_nonneg_left hL2_sum (by positivity)
    linarith
  -- 2. Small-I bound
  have hSmall : (∑ I ∈ Psmall, ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
        ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                  (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) ≤
      (1 / 2 : ℝ) * Real.exp (-L / 3) * ((X : ℝ) / (Q : ℝ)) ^ 2 := by
    set t : ℕ := Nat.floor (L / (12 * Real.log L))
    have ht_lo : L / (14 * Real.log L) ≤ (t : ℝ) := by
      have h1 := le_of_lt (Nat.sub_one_lt_floor (L / (12 * Real.log L)))
      have h2 : (84 : ℝ) * Real.log L ≤ L := by linarith
      have h3 : (1 : ℝ) ≤ L / (84 * Real.log L) := by rw [one_le_div (by positivity)]; exact h2
      have h4 : L / (12 * Real.log L) - L / (84 * Real.log L) = L / (14 * Real.log L) := by
        have hne : Real.log L ≠ 0 := by linarith
        field_simp [hne]; ring
      linarith
    have ht_hi : (t : ℝ) ≤ L / (12 * Real.log L) := Nat.floor_le (by positivity)
    have ht_pos : 1 ≤ t := by
      have h1 : (1 : ℝ) ≤ L / (14 * Real.log L) := by rw [one_le_div (by positivity)]; linarith
      exact_mod_cast le_trans h1 ht_lo
    have hmu0_le : (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 128 / L := by
      calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ _p ∈ B, (1 / (L / 128) ^ 2) := by
            apply Finset.sum_le_sum
            intro p hp
            have hgt : epochZ1 L0 m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hB_sub hp)).1).1
            have hp_ge : L / 128 ≤ (p : ℝ) := by
              have : (epochZ1 L0 m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt.le
              linarith
            exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hp_ge 2)
        _ = (B.card : ℝ) * (1 / (L / 128) ^ 2) := by simp
        _ ≤ (L / 128) * (1 / (L / 128) ^ 2) := mul_le_mul_of_nonneg_right hB_card (by positivity)
        _ = 128 / L := by field_simp [show L ≠ 0 by linarith]; ring
    have hTail_unif : ∀ I ⊆ B,
        (∑ j ∈ Finset.Ico (2 * t) ((B \ I).card + 1),
          (∑ p ∈ B \ I, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)) ≤
        2 * Real.exp (-3 * L / 14) := by
      intro I _
      set μ := ∑ p ∈ B \ I, (1 : ℝ) / (p : ℝ) ^ 2
      have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun _ _ => by positivity
      have hμ_le : μ ≤ 128 / L := le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)) hmu0_le
      have hμ_half : μ ≤ 1 / 2 := by linarith
      have hst := sum_pow_div_fact_Ico_small hμ_nn hμ_half (N := (B \ I).card) (show 1 ≤ 2 * t by omega)
      refine le_trans hst ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hbase_le : 3 * μ / ((2 * t : ℕ) : ℝ) ≤ 2688 * Real.log L / L ^ 2 := by
        have h2t_ge : L / (7 * Real.log L) ≤ ((2 * t : ℕ) : ℝ) := by push_cast; linarith
        calc 3 * μ / ((2 * t : ℕ) : ℝ)
            ≤ 3 * (128 / L) / (L / (7 * Real.log L)) := by
              apply div_le_div₀ (by positivity) (by linarith) (by positivity) h2t_ge
          _ = 2688 * Real.log L / L ^ 2 := by
              field_simp [show L ≠ 0 by linarith, show Real.log L ≠ 0 by linarith]; ring
      have hsq_le : (3 * μ / ((2 * t : ℕ) : ℝ)) ^ 2 ≤ 1 / L ^ 3 := by
        have h1 : (3 * μ / ((2 * t : ℕ) : ℝ)) ^ 2 ≤ (2688 * Real.log L / L ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hbase_le 2
        have h2 : (2688 * Real.log L / L ^ 2) ^ 2 ≤ 1 / L ^ 3 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 := log_le_sqrt_div_3000 hL
          nlinarith [sq_nonneg L]
        exact le_trans h1 h2
      have hpow_le : (3 * μ / ((2 * t : ℕ) : ℝ)) ^ (2 * t) ≤ (1 / L ^ 3) ^ t := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hsq_le t
      have hexp_eq : (1 / L ^ 3) ^ t = Real.exp (-3 * (t : ℝ) * Real.log L) := by
        have h1 : 1 / L ^ 3 = Real.exp (-3 * Real.log L) := by
          rw [show -3 * Real.log L = -(3 * Real.log L) by ring, Real.exp_neg, inv_eq_one_div]
          congr 1
          rw [show (3 : ℝ) * Real.log L = ((3 : ℕ) : ℝ) * Real.log L by norm_num,
              Real.exp_nat_mul, Real.exp_log (by linarith)]
        rw [h1, ← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp_eq] at hpow_le
      refine le_trans hpow_le (Real.exp_le_exp.mpr ?_)
      have hmul : 3 * (L / (14 * Real.log L)) * Real.log L ≤ 3 * (t : ℝ) * Real.log L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_lo (by norm_num)) (by linarith)
      have hsimp : 3 * (L / (14 * Real.log L)) * Real.log L = 3 * L / 14 := by
        field_simp [show Real.log L ≠ 0 by linarith]; ring
      linarith
    have hErr_unif : ∀ I ⊆ B,
        (((2 * t + 1 : ℕ) : ℝ) * (max 1 ((B \ I).card : ℝ)) ^ (2 * t + 1)) ^ 2 ≤
        Real.exp (2 * L / 5) := by
      intro I _
      have hmax_le : max 1 ((B \ I).card : ℝ) ≤ L := by
        apply max_le (by linarith)
        have h1 : ((B \ I).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        linarith
      have h2t1_le : ((2 * t + 1 : ℕ) : ℝ) ≤ L := by
        push_cast
        have h1 : L / (12 * Real.log L) ≤ L / 240 := by
          apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        linarith
      have hbase : ((2 * t + 1 : ℕ) : ℝ) * (max 1 ((B \ I).card : ℝ)) ^ (2 * t + 1) ≤ L ^ (2 * t + 2) := by
        have h1 : (max 1 ((B \ I).card : ℝ)) ^ (2 * t + 1) ≤ L ^ (2 * t + 1) :=
          pow_le_pow_left₀ (by positivity) hmax_le _
        calc _ ≤ L * L ^ (2 * t + 1) := mul_le_mul h2t1_le h1 (by positivity) (by linarith)
          _ = L ^ (2 * t + 2) := by rw [pow_succ]; ring
      have hsq : (((2 * t + 1 : ℕ) : ℝ) * (max 1 ((B \ I).card : ℝ)) ^ (2 * t + 1)) ^ 2 ≤ L ^ (4 * t + 4) := by
        calc _ ≤ (L ^ (2 * t + 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
          _ = L ^ (4 * t + 4) := by rw [← pow_mul]; congr 1; omega
      have hexp_eq : L ^ (4 * t + 4) = Real.exp (((4 * t + 4 : ℕ) : ℝ) * Real.log L) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [hexp_eq] at hsq
      refine le_trans hsq (Real.exp_le_exp.mpr ?_)
      have h1 : ((4 * t + 4 : ℕ) : ℝ) * Real.log L ≤ (4 * (L / (12 * Real.log L)) + 4) * Real.log L := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        push_cast; linarith
      have h2 : (4 * (L / (12 * Real.log L)) + 4) * Real.log L = L / 3 + 4 * Real.log L := by
        field_simp [show Real.log L ≠ 0 by linarith]; ring
      linarith
    have hterm_small : ∀ I ∈ Psmall,
        (∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
          ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                    (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) ≤
        2 * ((2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) * ((X : ℝ) / (Q : ℝ)) ^ 2 *
          (2 * Real.exp (-3 * L / 14)) ^ 2 +
        2 * (2 : ℝ) ^ I.card * Y * Real.exp (2 * L / 5) := by
      intro I hI
      have hI1 := Finset.mem_filter.mp hI
      have hI2 := Finset.mem_filter.mp hI1.1
      have hIsub : I ⊆ B := Finset.mem_powerset.mp hI2.1
      have hIne : I.Nonempty := hI2.2
      have hQI_le : ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) ≤ Y := le_of_not_gt hI1.2
      have hTnz : ∀ x ∈ Tstar B T, ∀ p ∈ I, x % p ^ 2 ≠ 0 := fun x hx p hp => (Finset.mem_filter.mp hx).2 p (hIsub hp)
      rw [sum_pair_prod_eq_sum_delta_sq I (Tstar B T) (fun p hp => hB_odd p (hIsub hp)) hTnz]
      have hbd := sum_delta_sq_ap_le (X := X) (Q := Q) (r := r) (t := t) hQ_pos hr hB_odd hB_cop hIsub hIne
      have hT_sq : (∑ j ∈ Finset.Ico (2 * t) ((B \ I).card + 1),
            (∑ p ∈ B \ I, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)) ^ 2 ≤
          (2 * Real.exp (-3 * L / 14)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (hTail_unif I hIsub) 2
      have hE_sq := hErr_unif I hIsub
      have hpart1 : 2 * ((2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) * ((X : ℝ) / (Q : ℝ)) ^ 2 *
          (∑ j ∈ Finset.Ico (2 * t) ((B \ I).card + 1),
            (∑ p ∈ B \ I, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)) ^ 2 ≤
          2 * ((2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) * ((X : ℝ) / (Q : ℝ)) ^ 2 *
          (2 * Real.exp (-3 * L / 14)) ^ 2 :=
        mul_le_mul_of_nonneg_left hT_sq (by positivity)
      have hpart2 : 2 * (2 : ℝ) ^ I.card * ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) *
          (((2 * t + 1 : ℕ) : ℝ) * (max 1 ((B \ I).card : ℝ)) ^ (2 * t + 1)) ^ 2 ≤
          2 * (2 : ℝ) ^ I.card * Y * Real.exp (2 * L / 5) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQI_le (by positivity)) hE_sq (sq_nonneg _) (by positivity)
      linarith
    have hsum_small : (∑ I ∈ Psmall, ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
          ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                    (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) ≤
        2 * ((X : ℝ) / (Q : ℝ)) ^ 2 * (2 * Real.exp (-3 * L / 14)) ^ 2 *
          (∑ I ∈ Psmall, (2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) +
        2 * Y * Real.exp (2 * L / 5) * (∑ I ∈ Psmall, (2 : ℝ) ^ I.card) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro I hI
      have h := hterm_small I hI
      linarith
    have hprod_p2 : (∑ I ∈ Psmall, (2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) ≤ 3 := by
      calc ∑ I ∈ Psmall, (2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)
          ≤ ∑ I ∈ B.powerset, ∏ p ∈ I, ((2 : ℝ) / (p : ℝ) ^ 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro I hI; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
            · intro I _ _; exact Finset.prod_nonneg fun _ _ => by positivity
            -- wait, match term equality below
          _ = ∏ p ∈ B, (1 + (2 : ℝ) / (p : ℝ) ^ 2) := (Finset.prod_one_add _).symm
          _ ≤ ∏ p ∈ B, Real.exp ((2 : ℝ) / (p : ℝ) ^ 2) :=
              Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp ((2 : ℝ) / (p : ℝ) ^ 2)])
          _ = Real.exp (∑ p ∈ B, (2 : ℝ) / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp 1 := by
              apply Real.exp_le_exp.mpr
              have h1 : (∑ p ∈ B, (2 : ℝ) / (p : ℝ) ^ 2) = 2 * ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2 := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
              linarith
          _ ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hsum2S : (∑ I ∈ Psmall, (2 : ℝ) ^ I.card) ≤ (3 : ℝ) ^ B.card := by
      calc ∑ I ∈ Psmall, (2 : ℝ) ^ I.card
          ≤ ∑ I ∈ B.powerset, ∏ _p ∈ I, (2 : ℝ) := by
            have h1 : (∑ I ∈ Psmall, (2 : ℝ) ^ I.card) = ∑ I ∈ Psmall, ∏ _p ∈ I, (2 : ℝ) := by
              apply Finset.sum_congr rfl; intro I _; simp
            rw [h1]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro I hI; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
            · intro _ _ _; positivity
        _ = (3 : ℝ) ^ B.card := by rw [← Finset.prod_one_add]; norm_num
    have hS1 : 2 * ((X : ℝ) / (Q : ℝ)) ^ 2 * (2 * Real.exp (-3 * L / 14)) ^ 2 * 3 ≤
        (1 / 4 : ℝ) * Real.exp (-L / 3) * ((X : ℝ) / (Q : ℝ)) ^ 2 := by
      have hsq : (2 * Real.exp (-3 * L / 14)) ^ 2 = 4 * Real.exp (-3 * L / 7) := by
        rw [mul_pow, sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]
      have h1 : 24 * Real.exp (-3 * L / 7) ≤ (1 / 4 : ℝ) * Real.exp (-L / 3) := by
        have hg : (96 : ℝ) ≤ Real.exp (2 * L / 21) := by linarith [Real.add_one_le_exp (2 * L / 21)]
        have heq : Real.exp (2 * L / 21) * Real.exp (-3 * L / 7) = Real.exp (-L / 3) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (-3 * L / 7)]
      nlinarith [sq_nonneg ((X : ℝ) / (Q : ℝ))]
    have hS2 : 2 * Y * Real.exp (2 * L / 5) * (3 : ℝ) ^ B.card ≤
        (1 / 4 : ℝ) * Real.exp (-L / 3) * ((X : ℝ) / (Q : ℝ)) ^ 2 := by
      have h1 : 2 * Y * Real.exp (2 * L / 5) * (3 : ℝ) ^ B.card ≤ 2 * Real.exp (373 * L / 320) := by
        have ha : Y * Real.exp (2 * L / 5) * (3 : ℝ) ^ B.card ≤
            Real.exp (3 * L / 4) * Real.exp (2 * L / 5) * Real.exp (L / 64) :=
          mul_le_mul_of_nonneg_left h3B_le (by positivity)
        have hb : Real.exp (3 * L / 4) * Real.exp (2 * L / 5) * Real.exp (L / 64) =
            Real.exp (373 * L / 320) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linarith
      have h2 : (1 / 4 : ℝ) * Real.exp (13 * L / 8) ≤ ((X : ℝ) / (Q : ℝ)) ^ 2 := by
        have hx_lo : (1 / 2 : ℝ) * Real.exp (13 * L / 16) ≤ (X : ℝ) / (Q : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hQ_pos)]
          have hmul : (1 / 2 : ℝ) * Real.exp (13 * L / 16) * (Q : ℝ) ≤
              (1 / 2 : ℝ) * Real.exp (13 * L / 16) * Real.exp (3 * L / 16) :=
            mul_le_mul_of_nonneg_left hQ_le (by positivity)
          have heq : Real.exp (13 * L / 16) * Real.exp (3 * L / 16) = Real.exp L := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
        have hsq := pow_le_pow_left₀ (by positivity) hx_lo 2
        have heq : ((1 / 2 : ℝ) * Real.exp (13 * L / 16)) ^ 2 = (1 / 4 : ℝ) * Real.exp (13 * L / 8) := by
          rw [mul_pow, sq, ← Real.exp_add]; norm_num; congr 1; ring
        linarith
      have h3 : 2 * Real.exp (373 * L / 320) ≤ (1 / 16 : ℝ) * Real.exp (31 * L / 24) := by
        have hg : (32 : ℝ) ≤ Real.exp (121 * L / 960) := by linarith [Real.add_one_le_exp (121 * L / 960)]
        have heq : Real.exp (121 * L / 960) * Real.exp (373 * L / 320) = Real.exp (31 * L / 24) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (373 * L / 320)]
      have h4 : (1 / 4 : ℝ) * Real.exp (-L / 3) * ((1 / 4 : ℝ) * Real.exp (13 * L / 8)) =
          (1 / 16 : ℝ) * Real.exp (31 * L / 24) := by
        have heq : Real.exp (-L / 3) * Real.exp (13 * L / 8) = Real.exp (31 * L / 24) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 / 4 : ℝ) * Real.exp (-L / 3) by positivity)
      linarith
    have hS1_step : 2 * ((X : ℝ) / (Q : ℝ)) ^ 2 * (2 * Real.exp (-3 * L / 14)) ^ 2 *
        (∑ I ∈ Psmall, (2 : ℝ) ^ I.card / ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ)) ≤
        2 * ((X : ℝ) / (Q : ℝ)) ^ 2 * (2 * Real.exp (-3 * L / 14)) ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left hprod_p2 (by positivity)
    have hS2_step : 2 * Y * Real.exp (2 * L / 5) * (∑ I ∈ Psmall, (2 : ℝ) ^ I.card) ≤
        2 * Y * Real.exp (2 * L / 5) * (3 : ℝ) ^ B.card :=
      mul_le_mul_of_nonneg_left hsum2S (by positivity)
    linarith
  linarith

/-- Expected uniform discrepancy at epoch m is at most exp(-L / 12) * 2^(-|B1|) * X. -/
theorem finExp_epochDiscrep_le {L0 : ℝ} {m : ℕ} (hL : (10 ^ 12 : ℝ) ≤ epochL L0 m) :
    finExp (fun ω : Config (bandB1 L0 m) =>
      epochDiscrep L0 m (fun p => if h : p ∈ bandB1 L0 m then ω ⟨p, h⟩ else fun _ => false)) ≤
      Real.exp (-epochL L0 m / 12) * (1 / 2 : ℝ) ^ (bandB1 L0 m).card * (epochX L0 m : ℝ) := by
  classical
  set L := epochL L0 m
  set X := epochX L0 m
  set B1 := bandB1 L0 m
  have hlog20 := log_ge_twenty hL
  have hlog_small := log_le_div_10000 hL
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have h1 := le_of_lt (Nat.sub_one_lt_floor (Real.exp L))
    have h2 : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    linarith
  have hR_le : (epochR L0 m : ℝ) ≤ L / (128 * Real.log L) := Nat.floor_le (by positivity)
  have hz1_le : (epochZ1 L0 m : ℝ) ≤ L / 64 := Nat.floor_le (by positivity)
  have hz1_ge : L / 128 ≤ (epochZ1 L0 m : ℝ) := by
    have := le_of_lt (Nat.sub_one_lt_floor (L / 64)); linarith
  have hz2_le : (epochZ2 L0 m : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have hz3_le : (epochZ3 L0 m : ℝ) ≤ Real.exp (L / 32) := Nat.floor_le (Real.exp_pos _).le
  have hy1_le_z2 : epochY1 L0 m ≤ epochZ2 L0 m := by
    have h1 : L * Real.log L / 2048 ≤ L ^ 2 := by nlinarith
    exact Nat.floor_mono h1
  have hQ_bound : ∀ S ∈ brunSubsets L0 m, ∀ q ∈ band3Choices L0 m,
      0 < epochQtot L0 m S q ∧ (epochQtot L0 m S q : ℝ) ≤ Real.exp (3 * L / 16) ∧
      (∀ p ∈ B1 \ S, Nat.Coprime (epochQtot L0 m S q) (p ^ 2)) := by
    intro S hS q hq
    have hS1 := Finset.mem_filter.mp hS
    have hSsub : S ⊆ bandM1 L0 m := Finset.mem_powerset.mp hS1.1
    have hScard : S.card ≤ 2 * epochR L0 m := by omega
    have hS_pr : ∀ p ∈ S, p.Prime ∧ epochZ1 L0 m < p ∧ p ≤ epochZ2 L0 m := by
      intro p hp
      rcases Finset.mem_union.mp (hSsub hp) with h1 | h2
      · have hm := Finset.mem_filter.mp h1; have hi := Finset.mem_Ioc.mp hm.1
        exact ⟨hm.2, hi.1, le_trans hi.2 hy1_le_z2⟩
      · have hm := Finset.mem_filter.mp h2; have hi := Finset.mem_Ioc.mp hm.1
        have hz1_y1 : epochZ1 L0 m ≤ epochY1 L0 m := by
          apply Nat.floor_mono; nlinarith
        exact ⟨hm.2, lt_of_le_of_lt hz1_y1 hi.1, hi.2⟩
    have hq_pos : 0 < q := by
      rcases Finset.mem_insert.mp hq with rfl | hq3
      · norm_num
      · exact (Finset.mem_filter.mp hq3).2.pos
    have hq_le : (q : ℝ) ≤ Real.exp (L / 32) := by
      rcases Finset.mem_insert.mp hq with rfl | hq3
      · push_cast; linarith [Real.add_one_le_exp (L / 32)]
      · have hle : q ≤ epochZ3 L0 m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq3).1).2
        exact le_trans (by exact_mod_cast hle) hz3_le
    refine ⟨?_, ?_, ?_⟩
    · unfold epochQtot
      apply Nat.mul_pos (Nat.mul_pos (primorialSq_pos _) (Finset.prod_pos fun p hp => pow_pos (hS_pr p hp).1.pos 2))
        (pow_pos hq_pos 2)
    · unfold epochQtot
      push_cast
      have hQz1 : (primorialSq (epochZ1 L0 m) : ℝ) ≤ Real.exp (L / 16) := by
        refine le_trans (primorialSq_le_exp primeBounds_proved _) (Real.exp_le_exp.mpr ?_)
        linarith
      have hQS : (∏ p ∈ S, (p : ℝ) ^ 2) ≤ Real.exp (L / 16) := by
        have h1 : (∏ p ∈ S, (p : ℝ) ^ 2) ≤ ∏ _p ∈ S, (L ^ 4) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro p hp
          have hp_le : (p : ℝ) ≤ L ^ 2 := le_trans (by exact_mod_cast (hS_pr p hp).2.2) hz2_le
          calc (p : ℝ) ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 2
            _ = L ^ 4 := by ring
        have h2 : (∏ _p ∈ S, (L ^ 4)) = L ^ (4 * S.card) := by
          rw [Finset.prod_const, ← pow_mul]
        rw [h2] at h1
        have h3 : L ^ (4 * S.card) = Real.exp (((4 * S.card : ℕ) : ℝ) * Real.log L) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
        rw [h3] at h1
        refine le_trans h1 (Real.exp_le_exp.mpr ?_)
        have h4 : ((4 * S.card : ℕ) : ℝ) ≤ L / (16 * Real.log L) := by
          have : (S.card : ℝ) ≤ 2 * (epochR L0 m : ℝ) := by exact_mod_cast hScard
          push_cast; linarith
        have h5 : (L / (16 * Real.log L)) * Real.log L = L / 16 := by
          field_simp [show Real.log L ≠ 0 by linarith]
        nlinarith
      have hq2 : (q : ℝ) ^ 2 ≤ Real.exp (L / 16) := by
        have h1 : (q : ℝ) ^ 2 ≤ (Real.exp (L / 32)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le 2
        have h2 : (Real.exp (L / 32)) ^ 2 = Real.exp (L / 16) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        linarith
      have hprod_le : (primorialSq (epochZ1 L0 m) : ℝ) * (∏ p ∈ S, (p : ℝ) ^ 2) * (q : ℝ) ^ 2 ≤
          Real.exp (L / 16) * Real.exp (L / 16) * Real.exp (L / 16) :=
        mul_le_mul (mul_le_mul hQz1 hQS (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le)
          hq2 (sq_nonneg _) (by positivity)
      have hexp3 : Real.exp (L / 16) * Real.exp (L / 16) * Real.exp (L / 16) = Real.exp (3 * L / 16) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    · intro p hp
      have hpB := (Finset.mem_sdiff.mp hp).1
      have hpS := (Finset.mem_sdiff.mp hp).2
      have hp_pr : p.Prime := (Finset.mem_filter.mp hpB).2
      have hp_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpB).1
      unfold epochQtot primorialSq
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · apply Nat.Coprime.prod_left
          intro r hr
          have hr1 := Finset.mem_filter.mp hr
          have hrlt := Finset.mem_range.mp hr1.1
          have hne : r ≠ p := by omega
          exact ((Nat.coprime_primes hr1.2 hp_pr).mpr hne).pow 2 2
        · apply Nat.Coprime.prod_left
          intro r hr
          have hne : r ≠ p := fun h => hpS (h ▸ hr)
          exact ((Nat.coprime_primes (hS_pr r hr).1 hp_pr).mpr hne).pow 2 2
      · rcases Finset.mem_insert.mp hq with rfl | hq3
        · simp
        · have hq_pr : q.Prime := (Finset.mem_filter.mp hq3).2
          have hq_gt : epochZ2 L0 m < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq3).1).1
          have hne : q ≠ p := by omega
          exact ((Nat.coprime_primes hq_pr hp_pr).mpr hne).pow 2 2
  have hterm_exp : ∀ S ∈ brunSubsets L0 m, ∀ q ∈ band3Choices L0 m,
      finExp (fun ω : Config B1 =>
        ∑ r ∈ Finset.range (epochQtot L0 m S q),
          |poolCount (B1 \ S)
              ((Finset.Icc 1 X).filter (fun x => x % epochQtot L0 m S q = r))
              (fun p => if h : p.1 ∈ B1 then ω ⟨p.1, h⟩ else fun _ => false) -
            (1 / 2 : ℝ) ^ (B1 \ S).card *
              ((Tstar (B1 \ S)
                ((Finset.Icc 1 X).filter (fun x => x % epochQtot L0 m S q = r))).card : ℝ)|) ≤
        Real.exp (-L / 6) * (2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ B1.card * (X : ℝ) := by
    intro S hS q hq
    rcases hQ_bound S hS q hq with ⟨hQpos, hQle, hQcop⟩
    rw [finExp_sum]
    have hr_le : ∀ r ∈ Finset.range (epochQtot L0 m S q),
        finExp (fun ω : Config B1 =>
          |poolCount (B1 \ S)
              ((Finset.Icc 1 X).filter (fun x => x % epochQtot L0 m S q = r))
              (fun p => if h : p.1 ∈ B1 then ω ⟨p.1, h⟩ else fun _ => false) -
            (1 / 2 : ℝ) ^ (B1 \ S).card *
              ((Tstar (B1 \ S)
                ((Finset.Icc 1 X).filter (fun x => x % epochQtot L0 m S q = r))).card : ℝ)|) ≤
        Real.exp (-L / 6) * (1 / 2 : ℝ) ^ (B1 \ S).card * ((X : ℝ) / (epochQtot L0 m S q : ℝ)) := by
      intro r hr
      have hrlt : r < epochQtot L0 m S q := Finset.mem_range.mp hr
      set B := B1 \ S
      set T := (Finset.Icc 1 X).filter (fun x => x % epochQtot L0 m S q = r)
      have hBodd : ∀ p ∈ B, p.Prime ∧ p ≠ 2 := by
        intro p hp
        have hp1 := Finset.mem_filter.mp (Finset.sdiff_subset hp)
        have hgt := (Finset.mem_Ioc.mp hp1.1).1
        have hz2 : 2 ≤ epochZ1 L0 m := by
          have : (2 : ℝ) ≤ (epochZ1 L0 m : ℝ) := by linarith
          exact_mod_cast this
        exact ⟨hp1.2, by omega⟩
      have hrew : (fun ω : Config B1 =>
          |poolCount B T (fun p => if h : p.1 ∈ B1 then ω ⟨p.1, h⟩ else fun _ => false) -
            (1 / 2 : ℝ) ^ B.card * ((Tstar B T).card : ℝ)|) =
          (fun ω : Config B1 =>
            |poolCount B T (fun p => ω ⟨p.1, Finset.sdiff_subset p.2⟩) - finExp (poolCount B T)|) := by
        funext ω
        rw [finExp_poolCount hBodd]
        congr 2
        unfold poolCount
        congr 2
        ext x
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨hx, hall⟩ <;> refine ⟨hx, fun p hp => ?_⟩
        · have h1 := hall p hp; rw [dif_pos hp, dif_pos (Finset.sdiff_subset hp)] at h1; rw [dif_pos hp]; exact h1
        · have h1 := hall p hp; rw [dif_pos hp] at h1; rw [dif_pos hp, dif_pos (Finset.sdiff_subset hp)]; exact h1
      rw [hrew, finExp_config_restrict Finset.sdiff_subset
        (fun ω : Config B => |poolCount B T ω - finExp (poolCount B T)|)]
      refine le_trans (finExp_abs_le_sqrt_sq _) ?_
      have hvar := finVar_poolCount_ap_le (L0 := L0) (m := m) (Q := epochQtot L0 m S q) (r := r) (B := B)
        hL hQpos hQle hrlt Finset.sdiff_subset hQcop
      have hsq_eq : Real.exp (-L / 3) * (1 / 4 : ℝ) ^ B.card * ((X : ℝ) / (epochQtot L0 m S q : ℝ)) ^ 2 =
          (Real.exp (-L / 6) * (1 / 2 : ℝ) ^ B.card * ((X : ℝ) / (epochQtot L0 m S q : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
            show ((1 / 2 : ℝ) ^ B.card) ^ 2 = (1 / 4 : ℝ) ^ B.card by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        congr 2; ring
      rw [hsq_eq] at hvar
      exact le_trans (Real.sqrt_le_sqrt hvar) (le_of_eq (Real.sqrt_sq (by positivity)))
    calc ∑ r ∈ Finset.range (epochQtot L0 m S q), _
        ≤ ∑ _r ∈ Finset.range (epochQtot L0 m S q),
            (Real.exp (-L / 6) * (1 / 2 : ℝ) ^ (B1 \ S).card * ((X : ℝ) / (epochQtot L0 m S q : ℝ))) :=
          Finset.sum_le_sum hr_le
      _ = (epochQtot L0 m S q : ℝ) *
            (Real.exp (-L / 6) * (1 / 2 : ℝ) ^ (B1 \ S).card * ((X : ℝ) / (epochQtot L0 m S q : ℝ))) := by simp
      _ = Real.exp (-L / 6) * (1 / 2 : ℝ) ^ (B1 \ S).card * (X : ℝ) := by
          have hQne : (epochQtot L0 m S q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hQpos)
          field_simp [hQne]
      _ ≤ Real.exp (-L / 6) * ((2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ B1.card) * (X : ℝ) := by
          have hScard : S.card ≤ 2 * epochR L0 m := by
            have := (Finset.mem_filter.mp hS).2; omega
          have hcard_le : B1.card ≤ (B1 \ S).card + 2 * epochR L0 m := by
            have h1 : B1 ⊆ (B1 \ S) ∪ S := fun x hx => by by_cases hxS : x ∈ S <;> simp [hx, hxS]
            have h2 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
            omega
          have hpow : (1 / 2 : ℝ) ^ (B1 \ S).card ≤ (2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ B1.card := by
            have h1 : (1 / 2 : ℝ) ^ ((B1 \ S).card + 2 * epochR L0 m) ≤ (1 / 2 : ℝ) ^ B1.card :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_le
            rw [pow_add] at h1
            have h2 : (2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ (2 * epochR L0 m) = 1 := by
              rw [← mul_pow]; norm_num
            have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ (2 * epochR L0 m) by positivity)
            linarith
          nlinarith [Real.exp_pos (-L / 6)]
      _ = Real.exp (-L / 6) * (2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ B1.card * (X : ℝ) := by ring
  have hcard_brun : ((brunSubsets L0 m).card : ℝ) ≤ Real.exp (L / 30) := by
    have hM1_le : ((bandM1 L0 m).card : ℝ) ≤ L ^ 2 := by
      have hsub : bandM1 L0 m ⊆ Finset.Icc 1 (epochZ2 L0 m) := by
        intro p hp
        rcases Finset.mem_union.mp hp with h1 | h2
        · have hm := Finset.mem_filter.mp h1; have hi := Finset.mem_Ioc.mp hm.1
          exact Finset.mem_Icc.mpr ⟨hm.2.pos, le_trans hi.2 hy1_le_z2⟩
        · have hm := Finset.mem_filter.mp h2; have hi := Finset.mem_Ioc.mp hm.1
          exact Finset.mem_Icc.mpr ⟨hm.2.pos, hi.2⟩
      have hc : (bandM1 L0 m).card ≤ epochZ2 L0 m := by
        calc (bandM1 L0 m).card ≤ (Finset.Icc 1 (epochZ2 L0 m)).card := Finset.card_le_card hsub
          _ = epochZ2 L0 m := by simp
      exact le_trans (by exact_mod_cast hc) hz2_le
    have h1 := brun_error_sum_le (bandM1 L0 m) (fun _ => (1 : ℝ)) (2 * epochR L0 m + 1) (B := L ^ 2)
      (fun _ _ => zero_le_one) (by nlinarith) (by simpa using hM1_le)
    have h2 : ((brunSubsets L0 m).card : ℝ) ≤ ((2 * epochR L0 m + 1 : ℕ) : ℝ) * (L ^ 2) ^ (2 * epochR L0 m + 1) := by
      simpa [brunSubsets] using h1
    have h2r1_le : ((2 * epochR L0 m + 1 : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
    have h3 : ((2 * epochR L0 m + 1 : ℕ) : ℝ) * (L ^ 2) ^ (2 * epochR L0 m + 1) ≤ L ^ (4 * epochR L0 m + 3) := by
      calc _ ≤ L * (L ^ 2) ^ (2 * epochR L0 m + 1) := mul_le_mul_of_nonneg_right h2r1_le (by positivity)
        _ = L ^ (4 * epochR L0 m + 3) := by rw [← pow_mul, mul_comm L, ← pow_succ]; congr 1; omega
    have h4 : L ^ (4 * epochR L0 m + 3) = Real.exp (((4 * epochR L0 m + 3 : ℕ) : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h4] at h3
    refine le_trans (le_trans h2 h3) (Real.exp_le_exp.mpr ?_)
    have ha : ((4 * epochR L0 m + 3 : ℕ) : ℝ) * Real.log L ≤ (4 * (L / (128 * Real.log L)) + 3) * Real.log L := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); push_cast; linarith
    have hb : (4 * (L / (128 * Real.log L)) + 3) * Real.log L = L / 32 + 3 * Real.log L := by
      field_simp [show Real.log L ≠ 0 by linarith]; ring
    linarith
  have hcard_b3 : ((band3Choices L0 m).card : ℝ) ≤ 2 * Real.exp (L / 32) := by
    have h1 : (band3Choices L0 m).card ≤ (bandB3 L0 m).card + 1 := Finset.card_insert_le _ _
    have h2 : (bandB3 L0 m).card ≤ epochZ3 L0 m := by
      calc (bandB3 L0 m).card ≤ (Finset.Ioc (epochZ2 L0 m) (epochZ3 L0 m)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = epochZ3 L0 m - epochZ2 L0 m := Nat.card_Ioc _ _
        _ ≤ epochZ3 L0 m := Nat.sub_le _ _
    have h3 : ((band3Choices L0 m).card : ℝ) ≤ (epochZ3 L0 m : ℝ) + 1 := by exact_mod_cast le_trans h1 (by omega)
    have h4 : (1 : ℝ) ≤ Real.exp (L / 32) := by linarith [Real.add_one_le_exp (L / 32)]
    linarith
  have h2pow2r : (2 : ℝ) ^ (2 * epochR L0 m) ≤ Real.exp (L / 1000) := by
    have h1 : (2 : ℝ) ^ (2 * epochR L0 m) = Real.exp (((2 * epochR L0 m : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have h2 : ((2 * epochR L0 m : ℕ) : ℝ) ≤ L / (64 * Real.log L) := by push_cast; linarith
    have h3 : L / (64 * Real.log L) ≤ L / 1280 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    have h4 := log_two_le_one
    nlinarith
  unfold epochDiscrep
  rw [finExp_sum]
  calc ∑ S ∈ brunSubsets L0 m, finExp (fun ω : Config B1 => ∑ q ∈ band3Choices L0 m, _)
      = ∑ S ∈ brunSubsets L0 m, ∑ q ∈ band3Choices L0 m, finExp (fun ω : Config B1 => _) := by
        apply Finset.sum_congr rfl; intro S _; rw [finExp_sum]
    _ ≤ ∑ _S ∈ brunSubsets L0 m, ∑ _q ∈ band3Choices L0 m,
          (Real.exp (-L / 6) * (2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ B1.card * (X : ℝ)) := by
        apply Finset.sum_le_sum; intro S hS; apply Finset.sum_le_sum; intro q hq
        exact hterm_exp S hS q hq
    _ = ((brunSubsets L0 m).card : ℝ) * ((band3Choices L0 m).card : ℝ) *
          (2 : ℝ) ^ (2 * epochR L0 m) * Real.exp (-L / 6) * (1 / 2 : ℝ) ^ B1.card * (X : ℝ) := by
        simp; ring
    _ ≤ (Real.exp (L / 30) * (2 * Real.exp (L / 32)) * Real.exp (L / 1000) * Real.exp (-L / 6)) *
          ((1 / 2 : ℝ) ^ B1.card * (X : ℝ)) := by
        have hprod : ((brunSubsets L0 m).card : ℝ) * ((band3Choices L0 m).card : ℝ) *
            (2 : ℝ) ^ (2 * epochR L0 m) ≤ Real.exp (L / 30) * (2 * Real.exp (L / 32)) * Real.exp (L / 1000) :=
          mul_le_mul (mul_le_mul hcard_brun hcard_b3 (Nat.cast_nonneg _) (Real.exp_pos _).le)
            h2pow2r (by positivity) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hprod (show 0 ≤ Real.exp (-L / 6) * ((1 / 2 : ℝ) ^ B1.card * (X : ℝ)) by positivity)
        linarith
    _ ≤ Real.exp (-L / 12) * (1 / 2 : ℝ) ^ B1.card * (X : ℝ) := by
        have heq : Real.exp (L / 30) * (2 * Real.exp (L / 32)) * Real.exp (L / 1000) * Real.exp (-L / 6) =
            2 * Real.exp (-1213 * L / 12000) := by
          have h1 : Real.exp (L / 30) * Real.exp (L / 32) * Real.exp (L / 1000) * Real.exp (-L / 6) =
              Real.exp (-1213 * L / 12000) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linarith
        have hgap : 2 * Real.exp (-1213 * L / 12000) ≤ Real.exp (-L / 12) := by
          have hg : (2 : ℝ) ≤ Real.exp (213 * L / 12000) := by linarith [Real.add_one_le_exp (213 * L / 12000)]
          have h1 : Real.exp (213 * L / 12000) * Real.exp (-1213 * L / 12000) = Real.exp (-L / 12) := by
            rw [← Real.exp_add]; congr 1; ring
          nlinarith [Real.exp_pos (-1213 * L / 12000)]
        rw [heq]
        nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ B1.card * (X : ℝ) by positivity]

private lemma epochDiscrep_congr {L0 : ℝ} {m : ℕ} {ω1 ω2 : (p : ℕ) → HalfChoice p}
    (h : ∀ p ∈ bandB1 L0 m, ω1 p = ω2 p) :
    epochDiscrep L0 m ω1 = epochDiscrep L0 m ω2 := by
  unfold epochDiscrep
  apply Finset.sum_congr rfl; intro S _
  apply Finset.sum_congr rfl; intro q _
  apply Finset.sum_congr rfl; intro r _
  congr 2
  unfold poolCount
  congr 2
  ext x
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hx, hall⟩ <;> refine ⟨hx, fun p hp => ?_⟩
  · have h1 := hall p hp; rw [dif_pos hp] at h1 ⊢; rwa [← h p (Finset.sdiff_subset hp)]
  · have h1 := hall p hp; rw [dif_pos hp] at h1 ⊢; rwa [h p (Finset.sdiff_subset hp)]

/--
Unconditional existence of an eternal pre-flipped half-set configuration ω*
satisfying EpochGood L0 m ω* simultaneously for ALL epochs m : ℕ.
-/
theorem exists_eternal_good_config {L0 : ℝ} (hL0 : (10 ^ 12 : ℝ) ≤ L0) :
    ∃ ω : (p : ℕ) → HalfChoice p, ∀ m : ℕ, EpochGood L0 m ω := by
  classical
  let V : (N : ℕ) → ((k : ℕ) → k < N → HalfChoice k) → Prop := fun N f =>
    ∀ m : ℕ, epochY1 L0 m < N →
      EpochGood L0 m (fun p => if h : p < N then f p h else fun _ => false)
  have hL_ge : ∀ m : ℕ, (10 ^ 12 : ℝ) ≤ epochL L0 m := by
    intro m
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    unfold epochL
    nlinarith
  have hmono : ∀ N f, V (N + 1) f → V N (fun k hk => f k (Nat.lt_succ_of_lt hk)) := by
    intro N f hf m hm
    have hm1 : epochY1 L0 m < N + 1 := Nat.lt_succ_of_lt hm
    have hgood := hf m hm1
    unfold EpochGood at hgood ⊢
    have heq : epochDiscrep L0 m (fun p => if h : p < N then f p (Nat.lt_succ_of_lt h) else fun _ => false) =
        epochDiscrep L0 m (fun p => if h : p < N + 1 then f p h else fun _ => false) := by
      apply epochDiscrep_congr
      intro p hp
      have hple : p ≤ epochY1 L0 m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hpN : p < N := lt_of_le_of_lt hple hm
      rw [dif_pos hpN, dif_pos (Nat.lt_succ_of_lt hpN)]
    rwa [heq]
  have hne : ∀ N : ℕ, ∃ f : (k : ℕ) → k < N → HalfChoice k, V N f := by
    intro N
    let active : Finset ℕ := (Finset.range N).filter (fun m => epochY1 L0 m < N)
    let bad (m : ℕ) : Finset (Config (Finset.range N)) :=
      Finset.univ.filter (fun ω : Config (Finset.range N) =>
        ¬ EpochGood L0 m (fun p => if h : p ∈ Finset.range N then ω ⟨p, h⟩ else fun _ => false))
    have hbad_bound : ∀ m ∈ active,
        ((bad m).card : ℝ) / (Fintype.card (Config (Finset.range N)) : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 2) := by
      intro m hm
      have hmN : epochY1 L0 m < N := (Finset.mem_filter.mp hm).2
      have hB1_sub : bandB1 L0 m ⊆ Finset.range N := by
        intro p hp
        have hple : p ≤ epochY1 L0 m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
        exact Finset.mem_range.mpr (lt_of_le_of_lt hple hmN)
      set L := epochL L0 m
      set X := epochX L0 m
      set t : ℝ := Real.exp (-L / 24) * (1 / 2 : ℝ) ^ (bandB1 L0 m).card * (X : ℝ)
      have hXpos : (0 : ℝ) < (X : ℝ) := by
        have h1 := le_of_lt (Nat.sub_one_lt_floor (Real.exp L))
        have h2 : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L, hL_ge m]
        linarith
      have ht_pos : 0 < t := by positivity
      let gN : Config (Finset.range N) → ℝ := fun ω =>
        epochDiscrep L0 m (fun p => if h : p ∈ Finset.range N then ω ⟨p, h⟩ else fun _ => false)
      have hgN_nn : ∀ ω, 0 ≤ gN ω := by
        intro ω; unfold gN epochDiscrep
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hbad_sub : bad m ⊆ Finset.univ.filter (fun ω : Config (Finset.range N) => t ≤ gN ω) := by
        intro ω hω
        have hnot : ¬ EpochGood L0 m (fun p => if h : p ∈ Finset.range N then ω ⟨p, h⟩ else fun _ => false) :=
          (Finset.mem_filter.mp hω).2
        unfold EpochGood at hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge hnot⟩
      have hmarkov := finExp_markov (α := Config (Finset.range N)) hgN_nn ht_pos
      have hcard_le : ((bad m).card : ℝ) / (Fintype.card (Config (Finset.range N)) : ℝ) ≤ finExp gN / t := by
        refine le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hbad_sub) (Nat.cast_nonneg _)) hmarkov
      have hgN_eq : gN = (fun ω : Config (Finset.range N) =>
          epochDiscrep L0 m (fun p => if h : p ∈ bandB1 L0 m then ω ⟨p, hB1_sub h⟩ else fun _ => false)) := by
        funext ω
        apply epochDiscrep_congr
        intro p hp
        rw [dif_pos (hB1_sub hp), dif_pos hp]
      have hexp_le : finExp gN ≤ Real.exp (-L / 12) * (1 / 2 : ℝ) ^ (bandB1 L0 m).card * (X : ℝ) := by
        rw [hgN_eq, finExp_config_restrict hB1_sub
          (fun ω : Config (bandB1 L0 m) => epochDiscrep L0 m (fun p => if h : p ∈ bandB1 L0 m then ω ⟨p, h⟩ else fun _ => false))]
        exact finExp_epochDiscrep_le (hL_ge m)
      have hdiv_le : finExp gN / t ≤ Real.exp (-L / 24) := by
        rw [div_le_iff₀ ht_pos]
        have heq : Real.exp (-L / 24) * t = Real.exp (-L / 12) * (1 / 2 : ℝ) ^ (bandB1 L0 m).card * (X : ℝ) := by
          dsimp only [t]
          have h1 : Real.exp (-L / 24) * Real.exp (-L / 24) = Real.exp (-L / 12) := by
            rw [← Real.exp_add]; congr 1; ring
          nlinarith
        linarith
      have hexp_half : Real.exp (-L / 24) ≤ (1 / 2 : ℝ) ^ (m + 2) := by
        have h2m_ge : ((m + 2 : ℕ) : ℝ) ≤ L / 24 := by
          have h1 : (m + 1 : ℕ) ≤ 2 ^ m := Nat.lt_two_pow_self
          have h1r : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h1
          have h2 : L = (2 : ℝ) ^ m * L0 := rfl
          push_cast at h1r ⊢
          nlinarith
        have h1 : Real.exp (-L / 24) ≤ Real.exp (-((m + 2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-((m + 2 : ℕ) : ℝ)) = (Real.exp (-1)) ^ (m + 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have h3 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        rw [h2] at h1
        exact le_trans h1 (pow_le_pow_left₀ (Real.exp_pos _).le h3 _)
      exact le_trans hcard_le (le_trans hdiv_le hexp_half)
    have hunion_lt : ((active.biUnion bad).card : ℝ) < (Fintype.card (Config (Finset.range N)) : ℝ) := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (Config (Finset.range N)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hdiv_lt : ((active.biUnion bad).card : ℝ) / (Fintype.card (Config (Finset.range N)) : ℝ) < 1 := by
        calc ((active.biUnion bad).card : ℝ) / (Fintype.card (Config (Finset.range N)) : ℝ)
            ≤ (∑ m ∈ active, ((bad m).card : ℝ)) / (Fintype.card (Config (Finset.range N)) : ℝ) := by
              apply div_le_div_of_nonneg_right _ hcard_pos.le
              exact_mod_cast Finset.card_biUnion_le
          _ = ∑ m ∈ active, ((bad m).card : ℝ) / (Fintype.card (Config (Finset.range N)) : ℝ) :=
              Finset.sum_div _ _ _
          _ ≤ ∑ m ∈ active, (1 / 2 : ℝ) ^ (m + 2) := Finset.sum_le_sum hbad_bound
          _ ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = (1 / 4 : ℝ) * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; rw [pow_add]; norm_num; ring
          _ < 1 := by
              have hsum : (∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m) ≤ 2 := by
                have h1 : (∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
                  induction N with
                  | zero => simp
                  | succ k ih => rw [Finset.sum_range_succ, ih]; ring
                rw [h1]; have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity; linarith
              linarith
      rwa [div_lt_one hcard_pos] at hdiv_lt
    have hcard_lt_nat : (active.biUnion bad).card < (Finset.univ : Finset (Config (Finset.range N))).card := by
      have : ((active.biUnion bad).card : ℝ) < ((Finset.univ : Finset (Config (Finset.range N))).card : ℝ) := by
        simpa [Finset.card_univ] using hunion_lt
      exact_mod_cast this
    have hnonempty : (Finset.univ \ active.biUnion bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ ⊆ active.biUnion bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
    rcases hnonempty with ⟨ω, hω⟩
    have hnot_bad : ω ∉ active.biUnion bad := (Finset.mem_sdiff.mp hω).2
    refine ⟨fun k hk => ω ⟨k, Finset.mem_range.mpr hk⟩, fun m hmN => ?_⟩
    have hm_lt_N : m < N := by
      have hm_le_y1 : m ≤ epochY1 L0 m := by
        have h2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
        have hL_m := hL_ge m
        have hlog20 := log_ge_twenty hL_m
        have hy1_lo := le_of_lt (Nat.sub_one_lt_floor (epochL L0 m * Real.log (epochL L0 m) / 2048))
        have hLeq : epochL L0 m = (2 : ℝ) ^ m * L0 := rfl
        have hmr : (m : ℝ) ≤ (epochY1 L0 m : ℝ) := by nlinarith
        exact_mod_cast hmr
      omega
    have hm_act : m ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_N, hmN⟩
    have hnot_m : ω ∉ bad m := fun h => hnot_bad (Finset.mem_biUnion.mpr ⟨m, hm_act, h⟩)
    have hgood : EpochGood L0 m (fun p => if h : p ∈ Finset.range N then ω ⟨p, h⟩ else fun _ => false) := by
      by_contra hng
      exact hnot_m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hng⟩)
    unfold EpochGood at hgood ⊢
    have heq : epochDiscrep L0 m (fun p => if h : p < N then ω ⟨p, Finset.mem_range.mpr h⟩ else fun _ => false) =
        epochDiscrep L0 m (fun p => if h : p ∈ Finset.range N then ω ⟨p, h⟩ else fun _ => false) := by
      apply epochDiscrep_congr
      intro p hp
      have hple : p ≤ epochY1 L0 m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hpN : p < N := lt_of_le_of_lt hple hmN
      rw [dif_pos hpN, dif_pos (Finset.mem_range.mpr hpN)]
    rwa [heq]
  rcases konig_pi V hmono hne with ⟨g, hg⟩
  refine ⟨g, fun m => ?_⟩
  have hgood := hg (epochY1 L0 m + 1) m (Nat.lt_succ_self _)
  unfold EpochGood at hgood ⊢
  have heq : epochDiscrep L0 m g =
      epochDiscrep L0 m (fun p => if h : p < epochY1 L0 m + 1 then g p else fun _ => false) := by
    apply epochDiscrep_congr
    intro p hp
    have hple : p ≤ epochY1 L0 m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    rw [dif_pos (Nat.lt_succ_of_le hple)]
  rwa [heq]

end Erdos1103
