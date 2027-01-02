import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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

namespace Erdos1103

instance instDecidableBadPrime (p : ℕ) (A : Finset ℕ) (x : ℕ) : Decidable (BadPrime p A x) := by
  unfold BadPrime
  infer_instance

lemma badPrime_mod_iff {p x : ℕ} {A : Finset ℕ} :
    BadPrime p A (x % p ^ 2) ↔ BadPrime p A x := by
  unfold BadPrime
  constructor <;> rintro ⟨a, ha, hdvd⟩ <;> refine ⟨a, ha, ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hdvd
  · rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Every complement-free half-set mod p^2 has cardinality exactly halfCount p = (p^2 - 1)/2. -/
theorem card_inHalfSet_eq_halfCount {p : ℕ} (hp : p.Prime) (hne2 : p ≠ 2) (c : HalfChoice p) :
    ((Finset.range (p ^ 2)).filter (fun r => inHalfSet p c r = true)).card = halfCount p := by
  have h2m := two_mul_halfCount_add_one hp hne2
  have hcard_fin : Fintype.card (Fin (halfCount p)) = halfCount p := Fintype.card_fin _
  rw [← hcard_fin, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun i _ => if c i then i.1 + 1 else p ^ 2 - (i.1 + 1))
  · intro i _
    have hilt : i.1 < halfCount p := i.2
    simp only [Finset.mem_filter, Finset.mem_range]
    cases hci : c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold inHalfSet
      have hmod : (p ^ 2 - (i.1 + 1)) % p ^ 2 = p ^ 2 - (i.1 + 1) := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h1 : ¬ (1 ≤ p ^ 2 - (i.1 + 1) ∧ p ^ 2 - (i.1 + 1) ≤ halfCount p) := by omega
      have h2 : halfCount p < p ^ 2 - (i.1 + 1) ∧ p ^ 2 - (i.1 + 1) < p ^ 2 ∧
          p ^ 2 - (p ^ 2 - (i.1 + 1)) ≤ halfCount p := by omega
      rw [dif_neg h1, dif_pos h2]
      have hfin : (⟨p ^ 2 - (p ^ 2 - (i.1 + 1)) - 1, by omega⟩ : Fin (halfCount p)) = i := by
        ext; omega
      rw [hfin, hci]; rfl
    · simp only [↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold inHalfSet
      have hmod : (i.1 + 1) % p ^ 2 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ halfCount p := by omega
      rw [dif_pos h1]
      have hfin : (⟨i.1 + 1 - 1, by omega⟩ : Fin (halfCount p)) = i := by ext; omega
      rw [hfin, hci]
  · intro i _ j _ heq
    have hi : i.1 < halfCount p := i.2
    have hj : j.1 < halfCount p := j.2
    cases hci : c i <;> cases hcj : c j <;> simp [hci, hcj] at heq <;> ext <;> omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨hrlt, hrin⟩
    have hrne : r ≠ 0 := by
      intro h0; subst h0; rw [inHalfSet_zero_eq_false (by simp)] at hrin; simp at hrin
    have hrmod : r % p ^ 2 = r := Nat.mod_eq_of_lt hrlt
    unfold inHalfSet at hrin
    rw [hrmod] at hrin
    by_cases h1 : 1 ≤ r ∧ r ≤ halfCount p
    · rw [dif_pos h1] at hrin
      refine ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [hrin]; omega
    · have h2 : halfCount p < r ∧ r < p ^ 2 ∧ p ^ 2 - r ≤ halfCount p := by omega
      rw [dif_neg h1, dif_pos h2] at hrin
      have hcf : c ⟨p ^ 2 - r - 1, by omega⟩ = false := by
        cases hc : c ⟨p ^ 2 - r - 1, by omega⟩
        · rfl
        · rw [hc] at hrin; simp at hrin
      refine ⟨⟨p ^ 2 - r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [hcf]; omega

/-- Residues in R_p that are bad for A (i.e. p^2 | a + r for some a in A). -/
def badInHalf (p : ℕ) (c : HalfChoice p) (A : Finset ℕ) : Finset ℕ :=
  (Finset.range (p ^ 2)).filter (fun r => inHalfSet p c r = true ∧ BadPrime p A r)

lemma badInHalf_subset (p : ℕ) (c : HalfChoice p) (A : Finset ℕ) :
    badInHalf p c A ⊆ Finset.range (p ^ 2) :=
  Finset.filter_subset _ _

/-- For x with inHalfSet p c x = true, BadPrime p (insert 0 A) x iff x % p^2 in badInHalf p c A. -/
lemma mem_badInHalf_iff {p x : ℕ} {c : HalfChoice p} {A : Finset ℕ} (hp : 0 < p)
    (hx : inHalfSet p c x = true) :
    x % p ^ 2 ∈ badInHalf p c A ↔ BadPrime p (insert 0 A) x := by
  have hp2 : 0 < p ^ 2 := pow_pos hp 2
  have hxnz : x % p ^ 2 ≠ 0 := by
    intro h0; rw [inHalfSet_zero_eq_false h0] at hx; simp at hx
  simp only [badInHalf, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, _, a, ha, hdvd⟩
    refine ⟨a, Finset.mem_insert_of_mem ha, ?_⟩
    exact badPrime_mod_iff.mp ⟨a, ha, hdvd⟩ |>.choose_spec.2 |> fun _ => by
      rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
      rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hdvd
  · rintro ⟨a, ha, hdvd⟩
    refine ⟨Nat.mod_lt x hp2, by rwa [inHalfSet_mod], ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haA
    · rw [zero_add] at hdvd
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hxnz
    · exact badPrime_mod_iff.mpr ⟨a, haA, hdvd⟩

/-- Only elements of A outside R_p can create bad residues inside R_p. -/
theorem card_badInHalf_le {p : ℕ} (hp : p.Prime) (hne2 : p ≠ 2) (c : HalfChoice p) (A : Finset ℕ) :
    (badInHalf p c A).card ≤ (A.filter (fun a => inHalfSet p c a = false)).card := by
  have hsub : badInHalf p c A ⊆ badResModSq p (A.filter (fun a => inHalfSet p c a = false)) := by
    intro r hr
    simp only [badInHalf, Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨hrlt, hrin, a, haA, hdvd⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, a, Finset.mem_filter.mpr ⟨haA, ?_⟩, hdvd⟩
    cases hca : inHalfSet p c a
    · rfl
    · exact absurd hdvd (not_dvd_sq_add_of_inHalfSet hp hne2 hca hrin)
  exact le_trans (Finset.card_le_card hsub) (card_badResModSq_le p _ hp.pos)

/-- Safe CRT-floor residues mod p^2: {1} for p = 2, R_p \ (-A) for odd p. -/
def floorRes (ω : (p : ℕ) → HalfChoice p) (A : Finset ℕ) (p : ℕ) : Finset ℕ :=
  if p = 2 then {1}
  else (Finset.range (p ^ 2)).filter (fun r => inHalfSet p (ω p) r = true ∧ ¬ BadPrime p A r)

lemma floorRes_subset (ω : (p : ℕ) → HalfChoice p) (A : Finset ℕ) (p : ℕ) :
    floorRes ω A p ⊆ Finset.range (p ^ 2) := by
  unfold floorRes
  split_ifs with h2
  · subst h2; intro r hr; simp at hr; subst hr; simp
  · exact Finset.filter_subset _ _

lemma card_floorRes_add_badInHalf {p : ℕ} (hp : p.Prime) (hne2 : p ≠ 2)
    (ω : (p : ℕ) → HalfChoice p) (A : Finset ℕ) :
    (floorRes ω A p).card + (badInHalf p (ω p) A).card = halfCount p := by
  unfold floorRes badInHalf
  rw [if_neg hne2]
  have hdisj : Disjoint
      ((Finset.range (p ^ 2)).filter (fun r => inHalfSet p (ω p) r = true ∧ ¬ BadPrime p A r))
      ((Finset.range (p ^ 2)).filter (fun r => inHalfSet p (ω p) r = true ∧ BadPrime p A r)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hunion :
      ((Finset.range (p ^ 2)).filter (fun r => inHalfSet p (ω p) r = true ∧ ¬ BadPrime p A r)) ∪
      ((Finset.range (p ^ 2)).filter (fun r => inHalfSet p (ω p) r = true ∧ BadPrime p A r)) =
      (Finset.range (p ^ 2)).filter (fun r => inHalfSet p (ω p) r = true) := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_inHalfSet_eq_halfCount hp hne2]

/-- Full epoch-m candidate pool in [1, X_m]: safe on CRT floor p <= z1 and in R_p on B1. -/
noncomputable def epochPool (L0 : ℝ) (m : ℕ) (ω : (p : ℕ) → HalfChoice p) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (epochX L0 m)).filter (fun x =>
    x % 4 = 1 ∧
    (∀ p ∈ (primesUpTo (epochZ1 L0 m)).erase 2, inHalfSet p (ω p) x = true ∧ ¬ BadPrime p A x) ∧
    (∀ p ∈ bandB1 L0 m, inHalfSet p (ω p) x = true))

/-- Local density of the CRT floor p <= z1(m). -/
noncomputable def floorDensity (L0 : ℝ) (m : ℕ) (ω : (p : ℕ) → HalfChoice p) (A : Finset ℕ) : ℝ :=
  (∏ p ∈ primesUpTo (epochZ1 L0 m), ((floorRes ω A p).card : ℝ)) / (primorialSq (epochZ1 L0 m) : ℝ)

/-- Exact multiplicative sieve density g(p) on M1 = B1 ∪ B2. -/
noncomputable def epochSieveG (L0 : ℝ) (m : ℕ) (ω : (p : ℕ) → HalfChoice p) (A : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ bandB1 L0 m then ((badInHalf p (ω p) A).card : ℝ) / (halfCount p : ℝ)
  else ((badResModSq p (insert 0 A)).card : ℝ) / (p : ℝ) ^ 2

/-- Exact base pool main term M_base = delta_floor * 2^(-|B1|) * prod_{B1}(1 - 1/p^2) * X. -/
noncomputable def epochMainBase (L0 : ℝ) (m : ℕ) (ω : (p : ℕ) → HalfChoice p) (A : Finset ℕ) : ℝ :=
  floorDensity L0 m ω A * (1 / 2 : ℝ) ^ (bandB1 L0 m).card *
    (∏ p ∈ bandB1 L0 m, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) * (epochX L0 m : ℝ)

private def crtResSet (L0 : ℝ) (m : ℕ) (ω : (p : ℕ) → HalfChoice p) (A : Finset ℕ)
    (S : Finset ℕ) (q : ℕ) : Finset ℕ :=
  let P0 := primesUpTo (epochZ1 L0 m)
  let Qset : Finset ℕ := if q = 1 then ∅ else {q}
  let ps := P0 ∪ S ∪ Qset
  let R : ℕ → Finset ℕ := fun p =>
    if p ∈ P0 then floorRes ω A p
    else if p ∈ bandB1 L0 m then badInHalf p (ω p) A
    else badResModSq p (insert 0 A)
  crtRes ps R

/-- Exact partition of epochPool filtered by S and q into AP poolCounts over crtResSet. -/
lemma card_epochPool_filter_eq_sum {L0 : ℝ} {m q : ℕ} {ω : (p : ℕ) → HalfChoice p}
    {A S : Finset ℕ} (hL : (10 ^ 12 : ℝ) ≤ epochL L0 m)
    (hS : S ∈ brunSubsets L0 m) (hq : q ∈ band3Choices L0 m) :
    (((epochPool L0 m ω A).filter (fun x =>
        (∀ p ∈ S, BadPrime p (insert 0 A) x) ∧ (q ≠ 1 → BadPrime q (insert 0 A) x))).card : ℝ) =
    ∑ r ∈ crtResSet L0 m ω A S q,
      poolCount (bandB1 L0 m \ S)
        ((Finset.Icc 1 (epochX L0 m)).filter (fun x => x % epochQtot L0 m S q = r))
        (fun p => ω p.1) ∧
    ((crtResSet L0 m ω A S q).card : ℝ) / (epochQtot L0 m S q : ℝ) *
      (1 / 2 : ℝ) ^ (bandB1 L0 m \ S).card *
      (∏ p ∈ bandB1 L0 m \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) * (epochX L0 m : ℝ) =
      epochMainBase L0 m ω A * (∏ p ∈ S, epochSieveG L0 m ω A p) *
        (if q = 1 then 1 else ((badResModSq q (insert 0 A)).card : ℝ) / (q : ℝ) ^ 2) ∧
    crtResSet L0 m ω A S q ⊆ Finset.range (epochQtot L0 m S q) := by
  classical
  set L := epochL L0 m
  set X := epochX L0 m
  set z1 := epochZ1 L0 m
  set y1 := epochY1 L0 m
  set z2 := epochZ2 L0 m
  set B1 := bandB1 L0 m
  set B2 := bandB2 L0 m
  set P0 := primesUpTo z1
  set Qset : Finset ℕ := if q = 1 then ∅ else {q}
  set ps := P0 ∪ S ∪ Qset
  set R : ℕ → Finset ℕ := fun p =>
    if p ∈ P0 then floorRes ω A p
    else if p ∈ B1 then badInHalf p (ω p) A
    else badResModSq p (insert 0 A)
  have hlog20 := log_ge_twenty hL
  have hz1_ge : L / 128 ≤ (z1 : ℝ) := by have := le_of_lt (Nat.sub_one_lt_floor (L / 64)); linarith
  have hz1_2 : 2 ≤ z1 := by have : (2 : ℝ) ≤ (z1 : ℝ) := by linarith; exact_mod_cast this
  have hz1_y1 : z1 ≤ y1 := Nat.floor_mono (by nlinarith)
  have hy1_z2 : y1 ≤ z2 := Nat.floor_mono (by nlinarith)
  have h2P0 : 2 ∈ P0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hSsub : S ⊆ bandM1 L0 m := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hS_info : ∀ p ∈ S, p.Prime ∧ z1 < p ∧ p ≤ z2 := by
    intro p hp
    rcases Finset.mem_union.mp (hSsub hp) with h1 | h2
    · have hm := Finset.mem_filter.mp h1; have hi := Finset.mem_Ioc.mp hm.1
      exact ⟨hm.2, hi.1, le_trans hi.2 hy1_z2⟩
    · have hm := Finset.mem_filter.mp h2; have hi := Finset.mem_Ioc.mp hm.1
      exact ⟨hm.2, lt_of_le_of_lt hz1_y1 hi.1, hi.2⟩
  have hdisj_P0_S : Disjoint P0 S := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
    have h2 := (hS_info p hp2).2.1; omega
  have hdisj_Q : Disjoint (P0 ∪ S) Qset := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    by_cases hq1 : q = 1
    · simp [Qset, hq1] at hp2
    · simp [Qset, hq1] at hp2; subst hp2
      have hq3 : p ∈ bandB3 L0 m := (Finset.mem_insert.mp hq).resolve_left hq1
      have hqgt : z2 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq3).1).1
      rcases Finset.mem_union.mp hp1 with h1 | h2
      · have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1; omega
      · have := (hS_info p h2).2.2; omega
  have hps_prod : (∏ p ∈ ps, p ^ 2) = epochQtot L0 m S q := by
    dsimp only [ps]
    rw [Finset.prod_union hdisj_Q, Finset.prod_union hdisj_P0_S]
    unfold epochQtot primorialSq
    congr 1
    dsimp only [Qset]; split_ifs with hq1 <;> simp [hq1]
  have hps_prime : ∀ p ∈ ps, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_union.mp hp1 with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · exact (hS_info p h2).1
    · by_cases hq1 : q = 1
      · simp [Qset, hq1] at hp2
      · simp [Qset, hq1] at hp2; subst hp2
        exact (Finset.mem_filter.mp ((Finset.mem_insert.mp hq).resolve_left hq1)).2
  have hps_R : ∀ p ∈ ps, R p ⊆ Finset.range (p ^ 2) := by
    intro p _
    dsimp only [R]; split_ifs
    · exact floorRes_subset ω A p
    · exact badInHalf_subset p (ω p) A
    · exact badResModSq_subset p (insert 0 A)
  have hQtot_pos : 0 < epochQtot L0 m S q := by
    rw [← hps_prod]; exact Finset.prod_pos fun p hp => pow_pos (hps_prime p hp).pos 2
  have hsub_range : crtResSet L0 m ω A S q ⊆ Finset.range (epochQtot L0 m S q) := by
    rw [← hps_prod]; exact crtRes_subset ps R
  have hcard_crt : (crtResSet L0 m ω A S q).card =
      (∏ p ∈ P0, (floorRes ω A p).card) *
      (∏ p ∈ S, (if p ∈ B1 then (badInHalf p (ω p) A).card else (badResModSq p (insert 0 A)).card)) *
      (if q = 1 then 1 else (badResModSq q (insert 0 A)).card) := by
    dsimp only [crtResSet]
    rw [crtRes_card ps R hps_prime hps_R, Finset.prod_union hdisj_Q, Finset.prod_union hdisj_P0_S]
    congr 1
    · congr 1
      · apply Finset.prod_congr rfl; intro p hp; simp [R, hp]
      · apply Finset.prod_congr rfl; intro p hp
        have hnp0 : p ∉ P0 := Finset.disjoint_right.mp hdisj_P0_S hp
        simp [R, hnp0]
    · dsimp only [Qset]; split_ifs with hq1
      · simp
      · rw [Finset.prod_singleton]
        have hq3 : q ∈ bandB3 L0 m := (Finset.mem_insert.mp hq).resolve_left hq1
        have hqgt : z2 < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq3).1).1
        have hqnp0 : q ∉ P0 := by intro h; have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
        have hqnb1 : q ∉ B1 := by intro h; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2; omega
        simp [R, hqnp0, hqnb1]
  refine ⟨?_, ?_, hsub_range⟩
  · set LHS := (epochPool L0 m ω A).filter (fun x =>
      (∀ p ∈ S, BadPrime p (insert 0 A) x) ∧ (q ≠ 1 → BadPrime q (insert 0 A) x))
    have hbi : LHS = (crtResSet L0 m ω A S q).biUnion (fun r =>
        ((Finset.Icc 1 X).filter (fun x => x % epochQtot L0 m S q = r)).filter
          (fun x => ∀ p ∈ B1 \ S, if h : p ∈ B1 \ S then inHalfSet p (ω p) x = true else True)) := by
      ext x
      simp only [LHS, epochPool, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hxIcc, hx4, hxP0, hxB1⟩, hxS, hxq⟩
        refine ⟨x % epochQtot L0 m S q, ?_, ⟨hxIcc, rfl⟩, fun p hp => by rw [dif_pos hp]; exact hxB1 p (Finset.sdiff_subset hp)⟩
        dsimp only [crtResSet, crtRes]
        rw [hps_prod, Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt x hQtot_pos), fun p hp => ?_⟩
        have hdvd : p ^ 2 ∣ epochQtot L0 m S q := by rw [← hps_prod]; exact Finset.dvd_prod_of_mem (fun u => u ^ 2) hp
        rw [Nat.mod_mod_of_dvd x hdvd]
        dsimp only [R]
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · rcases Finset.mem_union.mp hp1 with hp0 | hpS
          · rw [if_pos hp0]
            unfold floorRes
            by_cases h2 : p = 2
            · subst h2; simp [hx4]
            · rw [if_neg h2, Finset.mem_filter, Finset.mem_range]
              have hp_er : p ∈ P0.erase 2 := Finset.mem_erase.mpr ⟨h2, hp0⟩
              exact ⟨Nat.mod_lt x (pow_pos (hps_prime p hp).pos 2), by rw [inHalfSet_mod]; exact (hxP0 p hp_er).1,
                fun h => (hxP0 p hp_er).2 (badPrime_mod_iff.mp h)⟩
          · have hnp0 : p ∉ P0 := Finset.disjoint_right.mp hdisj_P0_S hpS
            rw [if_neg hnp0]
            by_cases hpB1 : p ∈ B1
            · rw [if_pos hpB1]
              exact (mem_badInHalf_iff (hS_info p hpS).1.pos (hxB1 p hpB1)).mpr (hxS p hpS)
            · rw [if_neg hpB1]
              exact (mem_badResModSq_iff (hS_info p hpS).1.pos).mpr (hxS p hpS)
        · by_cases hq1 : q = 1
          · simp [Qset, hq1] at hp2
          · simp [Qset, hq1] at hp2; subst hp2
            have hq3 : p ∈ bandB3 L0 m := (Finset.mem_insert.mp hq).resolve_left hq1
            have hqgt : z2 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq3).1).1
            have hnp0 : p ∉ P0 := by intro h; have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
            have hnb1 : p ∉ B1 := by intro h; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2; omega
            rw [if_neg hnp0, if_neg hnb1]
            exact (mem_badResModSq_iff (Finset.mem_filter.mp hq3).2.pos).mpr (hxq hq1)
      · rintro ⟨r, hr, ⟨hxIcc, hxr⟩, hxB1S⟩
        dsimp only [crtResSet, crtRes] at hr
        rw [hps_prod, Finset.mem_filter] at hr
        have hall : ∀ p ∈ ps, x % p ^ 2 ∈ R p := by
          intro p hp
          have hdvd : p ^ 2 ∣ epochQtot L0 m S q := by rw [← hps_prod]; exact Finset.dvd_prod_of_mem (fun u => u ^ 2) hp
          have h1 := hr.2 p hp
          rwa [← hxr, Nat.mod_mod_of_dvd x hdvd] at h1
        have hx4 : x % 4 = 1 := by
          have h2 := hall 2 (Finset.mem_union_left _ (Finset.mem_union_left _ h2P0))
          dsimp only [R] at h2; rw [if_pos h2P0] at h2; simpa [floorRes] using h2
        have hxP0 : ∀ p ∈ P0.erase 2, inHalfSet p (ω p) x = true ∧ ¬ BadPrime p A x := by
          intro p hp
          have hne2 := (Finset.mem_erase.mp hp).1
          have hp0 := (Finset.mem_erase.mp hp).2
          have h1 := hall p (Finset.mem_union_left _ (Finset.mem_union_left _ hp0))
          dsimp only [R] at h1; rw [if_pos hp0] at h1; unfold floorRes at h1; rw [if_neg hne2] at h1
          have h2 := (Finset.mem_filter.mp h1).2
          exact ⟨by rwa [inHalfSet_mod] at h2.1, fun hb => h2.2 (badPrime_mod_iff.mpr hb)⟩
        have hxB1 : ∀ p ∈ B1, inHalfSet p (ω p) x = true := by
          intro p hpB1
          by_cases hpS : p ∈ S
          · have h1 := hall p (Finset.mem_union_left _ (Finset.mem_union_right _ hpS))
            have hnp0 : p ∉ P0 := Finset.disjoint_right.mp hdisj_P0_S hpS
            dsimp only [R] at h1; rw [if_neg hnp0, if_pos hpB1] at h1
            have h2 := (Finset.mem_filter.mp h1).2.1
            rwa [inHalfSet_mod] at h2
          · have h1 := hxB1S p (Finset.mem_sdiff.mpr ⟨hpB1, hpS⟩)
            rwa [dif_pos (Finset.mem_sdiff.mpr ⟨hpB1, hpS⟩)] at h1
        have hxS : ∀ p ∈ S, BadPrime p (insert 0 A) x := by
          intro p hpS
          have h1 := hall p (Finset.mem_union_left _ (Finset.mem_union_right _ hpS))
          have hnp0 : p ∉ P0 := Finset.disjoint_right.mp hdisj_P0_S hpS
          dsimp only [R] at h1; rw [if_neg hnp0] at h1
          by_cases hpB1 : p ∈ B1
          · rw [if_pos hpB1] at h1
            exact (mem_badInHalf_iff (hS_info p hpS).1.pos (hxB1 p hpB1)).mp h1
          · rw [if_neg hpB1] at h1
            exact (mem_badResModSq_iff (hS_info p hpS).1.pos).mp h1
        have hxq : q ≠ 1 → BadPrime q (insert 0 A) x := by
          intro hq1
          have hqQ : q ∈ Qset := by simp [Qset, hq1]
          have h1 := hall q (Finset.mem_union_right _ hqQ)
          have hq3 : q ∈ bandB3 L0 m := (Finset.mem_insert.mp hq).resolve_left hq1
          have hqgt : z2 < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq3).1).1
          have hnp0 : q ∉ P0 := by intro h; have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
          have hnb1 : q ∉ B1 := by intro h; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2; omega
          dsimp only [R] at h1; rw [if_neg hnp0, if_neg hnb1] at h1
          exact (mem_badResModSq_iff (Finset.mem_filter.mp hq3).2.pos).mp h1
        exact ⟨⟨hxIcc, hx4, hxP0, hxB1⟩, hxS, hxq⟩
    have hdisj_r : (crtResSet L0 m ω A S q : Set ℕ).PairwiseDisjoint (fun r =>
        ((Finset.Icc 1 X).filter (fun x => x % epochQtot L0 m S q = r)).filter
          (fun x => ∀ p ∈ B1 \ S, if h : p ∈ B1 \ S then inHalfSet p (ω p) x = true else True)) := by
      intro r1 _ r2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
      exact hne (h1.symm.trans h2)
    rw [hbi, Finset.card_biUnion hdisj_r, Nat.cast_sum]
    rfl
  · set S1 := S ∩ B1
    set S2 := S \ B1
    have hS_union : S = S1 ∪ S2 := (Finset.inter_union_sdiff S B1).symm
    have hS_disj : Disjoint S1 S2 := Finset.disjoint_inter_sdiff S B1
    have hB1_union : B1 = (B1 \ S) ∪ S1 := by
      ext p; simp only [S1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hB1_disj : Disjoint (B1 \ S) S1 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have hB1_card : B1.card = (B1 \ S).card + S1.card := by
      conv_lhs => rw [hB1_union]
      exact Finset.card_union_of_disjoint hB1_disj
    have hS1_cancel : (1 / 2 : ℝ) ^ S1.card * (∏ p ∈ S1, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) *
        (∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ) / (halfCount p : ℝ)) =
        ∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ) / (p : ℝ) ^ 2 := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hpB1 : p ∈ B1 := (Finset.mem_inter.mp hp).2
      have hpr : p.Prime := (Finset.mem_filter.mp hpB1).2
      have hgt : z1 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpB1).1).1
      have hne2 : p ≠ 2 := by omega
      have h2m := two_mul_halfCount_add_one hpr hne2
      have h2mr : 2 * (halfCount p : ℝ) = (p : ℝ) ^ 2 - 1 := by
        have : ((2 * halfCount p + 1 : ℕ) : ℝ) = ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2m
        push_cast at this; linarith
      have hp2_ne : (p : ℝ) ^ 2 ≠ 0 := by positivity
      have hhc_ne : (halfCount p : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (halfCount_pos hpr hne2))
      field_simp [hp2_ne, hhc_ne]
      nlinarith
    have hprod_S : (∏ p ∈ S, epochSieveG L0 m ω A p) =
        (∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ) / (halfCount p : ℝ)) *
        (∏ p ∈ S2, ((badResModSq p (insert 0 A)).card : ℝ) / (p : ℝ) ^ 2) := by
      conv_lhs => rw [hS_union]
      rw [Finset.prod_union hS_disj]
      congr 1
      · apply Finset.prod_congr rfl; intro p hp
        have hpB1 : p ∈ B1 := (Finset.mem_inter.mp hp).2
        simp [epochSieveG, hpB1]
      · apply Finset.prod_congr rfl; intro p hp
        have hnpB1 : p ∉ B1 := (Finset.mem_sdiff.mp hp).2
        simp [epochSieveG, hnpB1]
    have hprod_B1 : (∏ p ∈ B1, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) =
        (∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) * (∏ p ∈ S1, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) := by
      conv_lhs => rw [hB1_union]
      exact Finset.prod_union hB1_disj
    have hcrt_ratio : ((crtResSet L0 m ω A S q).card : ℝ) / (epochQtot L0 m S q : ℝ) =
        floorDensity L0 m ω A *
        (∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ) / (p : ℝ) ^ 2) *
        (∏ p ∈ S2, ((badResModSq p (insert 0 A)).card : ℝ) / (p : ℝ) ^ 2) *
        (if q = 1 then 1 else ((badResModSq q (insert 0 A)).card : ℝ) / (q : ℝ) ^ 2) := by
      rw [hcard_crt]
      unfold epochQtot floorDensity
      have hS_num : (∏ p ∈ S, (if p ∈ B1 then ((badInHalf p (ω p) A).card : ℝ) else ((badResModSq p (insert 0 A)).card : ℝ))) =
          (∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ)) * (∏ p ∈ S2, ((badResModSq p (insert 0 A)).card : ℝ)) := by
        conv_lhs => rw [hS_union]
        rw [Finset.prod_union hS_disj]
        congr 1
        · apply Finset.prod_congr rfl; intro p hp; simp [(Finset.mem_inter.mp hp).2]
        · apply Finset.prod_congr rfl; intro p hp; simp [(Finset.mem_sdiff.mp hp).2]
      have hS_den : (∏ p ∈ S, (p : ℝ) ^ 2) = (∏ p ∈ S1, (p : ℝ) ^ 2) * (∏ p ∈ S2, (p : ℝ) ^ 2) := by
        conv_lhs => rw [hS_union]; exact Finset.prod_union hS_disj
      have hq_div : ((if q = 1 then 1 else (badResModSq q (insert 0 A)).card : ℕ) : ℝ) / (q : ℝ) ^ 2 =
          if q = 1 then 1 else ((badResModSq q (insert 0 A)).card : ℝ) / (q : ℝ) ^ 2 := by
        split_ifs with hq1 <;> simp [hq1]
      push_cast
      have hif_cast : (∏ p ∈ S, ((if p ∈ B1 then (badInHalf p (ω p) A).card else (badResModSq p (insert 0 A)).card : ℕ) : ℝ)) =
          ∏ p ∈ S, (if p ∈ B1 then ((badInHalf p (ω p) A).card : ℝ) else ((badResModSq p (insert 0 A)).card : ℝ)) := by
        apply Finset.prod_congr rfl; intro p _; split_ifs <;> rfl
      rw [hif_cast, hS_num, hS_den, Finset.prod_div_distrib, Finset.prod_div_distrib]
      rw [← hq_div]
      ring
    unfold epochMainBase
    rw [hcrt_ratio, hprod_S, hprod_B1, hB1_card, pow_add]
    have hmul : (1 / 2 : ℝ) ^ (B1 \ S).card * (1 / 2 : ℝ) ^ S1.card *
        ((∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) * (∏ p ∈ S1, (1 - (1 : ℝ) / (p : ℝ) ^ 2))) *
        (∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ) / (halfCount p : ℝ)) =
        (1 / 2 : ℝ) ^ (B1 \ S).card * (∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) *
        (∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ) / (p : ℝ) ^ 2) := by
      rw [← hS1_cancel]; ring
    calc floorDensity L0 m ω A * (∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ) / (p : ℝ) ^ 2) *
          (∏ p ∈ S2, ((badResModSq p (insert 0 A)).card : ℝ) / (p : ℝ) ^ 2) *
          (if q = 1 then 1 else ((badResModSq q (insert 0 A)).card : ℝ) / (q : ℝ) ^ 2) *
          (1 / 2 : ℝ) ^ (B1 \ S).card * (∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) * (X : ℝ)
        = floorDensity L0 m ω A *
          ((1 / 2 : ℝ) ^ (B1 \ S).card * (∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) *
           (∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ) / (p : ℝ) ^ 2)) *
          (∏ p ∈ S2, ((badResModSq p (insert 0 A)).card : ℝ) / (p : ℝ) ^ 2) * (X : ℝ) *
          (if q = 1 then 1 else ((badResModSq q (insert 0 A)).card : ℝ) / (q : ℝ) ^ 2) := by ring
      _ = floorDensity L0 m ω A *
          ((1 / 2 : ℝ) ^ (B1 \ S).card * (1 / 2 : ℝ) ^ S1.card *
           ((∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) * (∏ p ∈ S1, (1 - (1 : ℝ) / (p : ℝ) ^ 2))) *
           (∏ p ∈ S1, ((badInHalf p (ω p) A).card : ℝ) / (halfCount p : ℝ))) *
          (∏ p ∈ S2, ((badResModSq p (insert 0 A)).card : ℝ) / (p : ℝ) ^ 2) * (X : ℝ) *
          (if q = 1 then 1 else ((badResModSq q (insert 0 A)).card : ℝ) / (q : ℝ) ^ 2) := by rw [hmul]
      _ = _ := by ring

/-- Uniform Bonferroni error bound for Tstar(B1 \ S, AP(X, Q_tot, r)) at epoch m. -/
lemma card_Tstar_ap_epoch_err {L0 : ℝ} {m Q r : ℕ} {B : Finset ℕ}
    (hL : (10 ^ 12 : ℝ) ≤ epochL L0 m)
    (hQ_pos : 0 < Q) (hQ_le : (Q : ℝ) ≤ Real.exp (3 * epochL L0 m / 16)) (hr : r < Q)
    (hB_sub : B ⊆ bandB1 L0 m)
    (hB_cop : ∀ p ∈ B, Nat.Coprime Q (p ^ 2)) :
    |((Tstar B ((Finset.Icc 1 (epochX L0 m)).filter (fun x => x % Q = r))).card : ℝ) -
        ((epochX L0 m : ℝ) / (Q : ℝ)) * ∏ p ∈ B, (1 - (1 : ℝ) / (p : ℝ) ^ 2)| ≤
      ((epochX L0 m : ℝ) / (Q : ℝ)) * (2 * Real.exp (-3 * epochL L0 m / 14)) +
      Real.exp (epochL L0 m / 5) := by
  set L := epochL L0 m
  set X := epochX L0 m
  set t : ℕ := Nat.floor (L / (12 * Real.log L))
  have hlog20 := log_ge_twenty hL
  have hlog_small := log_le_div_10000 hL
  have hz1_ge : L / 128 ≤ (epochZ1 L0 m : ℝ) := by
    have := le_of_lt (Nat.sub_one_lt_floor (L / 64)); linarith
  have hB_pr : ∀ p ∈ B, p.Prime := fun p hp => (Finset.mem_filter.mp (hB_sub hp)).2
  have hB_card : (B.card : ℝ) ≤ L / 128 :=
    le_trans (by exact_mod_cast Finset.card_le_card hB_sub) (card_bandB1_le hL)
  have ht_lo : L / (14 * Real.log L) ≤ (t : ℝ) := by
    have h1 := le_of_lt (Nat.sub_one_lt_floor (L / (12 * Real.log L)))
    have h2 : (84 : ℝ) * Real.log L ≤ L := by linarith
    have h3 : (1 : ℝ) ≤ L / (84 * Real.log L) := by rw [one_le_div (by positivity)]; exact h2
    have h4 : L / (12 * Real.log L) - L / (84 * Real.log L) = L / (14 * Real.log L) := by
      field_simp [show Real.log L ≠ 0 by linarith]; ring
    linarith
  have ht_hi : (t : ℝ) ≤ L / (12 * Real.log L) := Nat.floor_le (by positivity)
  have ht_pos : 1 ≤ t := by
    have h1 : (1 : ℝ) ≤ L / (14 * Real.log L) := by rw [one_le_div (by positivity)]; linarith
    exact_mod_cast le_trans h1 ht_lo
  have happrox := card_Tstar_ap_approx (X := X) (Q := Q) (r := r) (t := t) hQ_pos hr hB_pr hB_cop
  have hmu_le : (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 128 / L := by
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
  have hTail : (∑ j ∈ Finset.Ico (2 * t) (B.card + 1),
      (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)) ≤ 2 * Real.exp (-3 * L / 14) := by
    set μ := ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2
    have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun _ _ => by positivity
    have hst := sum_pow_div_fact_Ico_small hμ_nn (by linarith : μ ≤ 1 / 2) (N := B.card) (by omega)
    refine le_trans hst (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hbase : 3 * μ / ((2 * t : ℕ) : ℝ) ≤ 2688 * Real.log L / L ^ 2 := by
      have h2t_ge : L / (7 * Real.log L) ≤ ((2 * t : ℕ) : ℝ) := by push_cast; linarith
      calc 3 * μ / ((2 * t : ℕ) : ℝ)
          ≤ 3 * (128 / L) / (L / (7 * Real.log L)) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) h2t_ge
        _ = 2688 * Real.log L / L ^ 2 := by
            field_simp [show L ≠ 0 by linarith, show Real.log L ≠ 0 by linarith]; ring
    have hsq : (3 * μ / ((2 * t : ℕ) : ℝ)) ^ 2 ≤ 1 / L ^ 3 := by
      refine le_trans (pow_le_pow_left₀ (by positivity) hbase 2) ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have := log_le_sqrt_div_3000 hL; nlinarith [sq_nonneg L]
    have hpow : (3 * μ / ((2 * t : ℕ) : ℝ)) ^ (2 * t) ≤ (1 / L ^ 3) ^ t := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hsq t
    have hexp : (1 / L ^ 3) ^ t = Real.exp (-3 * (t : ℝ) * Real.log L) := by
      have h1 : 1 / L ^ 3 = Real.exp (-3 * Real.log L) := by
        rw [show -3 * Real.log L = -(3 * Real.log L) by ring, Real.exp_neg, inv_eq_one_div]
        congr 1; rw [show (3 : ℝ) * Real.log L = ((3 : ℕ) : ℝ) * Real.log L by norm_num,
          Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [h1, ← Real.exp_nat_mul]; congr 1; ring
    rw [hexp] at hpow
    refine le_trans hpow (Real.exp_le_exp.mpr ?_)
    have h1 : 3 * (L / (14 * Real.log L)) * Real.log L ≤ 3 * (t : ℝ) * Real.log L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_lo (by norm_num)) (by linarith)
    have h2 : 3 * (L / (14 * Real.log L)) * Real.log L = 3 * L / 14 := by
      field_simp [show Real.log L ≠ 0 by linarith]; ring
    linarith
  have hErr : ((2 * t + 1 : ℕ) : ℝ) * (max 1 (B.card : ℝ)) ^ (2 * t + 1) ≤ Real.exp (L / 5) := by
    have hmax : max 1 (B.card : ℝ) ≤ L := max_le (by linarith) (by linarith)
    have h2t1 : ((2 * t + 1 : ℕ) : ℝ) ≤ L := by
      push_cast
      have h1 : L / (12 * Real.log L) ≤ L / 240 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      linarith
    have hbase : ((2 * t + 1 : ℕ) : ℝ) * (max 1 (B.card : ℝ)) ^ (2 * t + 1) ≤ L ^ (2 * t + 2) := by
      calc _ ≤ L * L ^ (2 * t + 1) :=
            mul_le_mul h2t1 (pow_le_pow_left₀ (by positivity) hmax _) (by positivity) (by linarith)
        _ = L ^ (2 * t + 2) := by rw [pow_succ]; ring
    have hexp : L ^ (2 * t + 2) = Real.exp (((2 * t + 2 : ℕ) : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hexp] at hbase
    refine le_trans hbase (Real.exp_le_exp.mpr ?_)
    have h1 : ((2 * t + 2 : ℕ) : ℝ) * Real.log L ≤ (2 * (L / (12 * Real.log L)) + 2) * Real.log L := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); push_cast; linarith
    have h2 : (2 * (L / (12 * Real.log L)) + 2) * Real.log L = L / 6 + 2 * Real.log L := by
      field_simp [show Real.log L ≠ 0 by linarith]; ring
    linarith
  have hmul : ((X : ℝ) / (Q : ℝ)) *
      (∑ j ∈ Finset.Ico (2 * t) (B.card + 1),
        (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ)) ≤
      ((X : ℝ) / (Q : ℝ)) * (2 * Real.exp (-3 * L / 14)) :=
    mul_le_mul_of_nonneg_left hTail (by positivity)
  linarith

/--
Master deterministic sieve-term approximation for epochPool under an eternal configuration ω.
Bounding the error by the (S, q) slice of epochDiscrep plus exponentially small Bonferroni error.
-/
theorem card_epochPool_filter_approx {L0 : ℝ} {m q : ℕ} {ω : (p : ℕ) → HalfChoice p}
    {A S : Finset ℕ} (hL : (10 ^ 12 : ℝ) ≤ epochL L0 m)
    (hS : S ∈ brunSubsets L0 m) (hq : q ∈ band3Choices L0 m) :
    |(((epochPool L0 m ω A).filter (fun x =>
        (∀ p ∈ S, BadPrime p (insert 0 A) x) ∧ (q ≠ 1 → BadPrime q (insert 0 A) x))).card : ℝ) -
      epochMainBase L0 m ω A * (∏ p ∈ S, epochSieveG L0 m ω A p) *
        (if q = 1 then 1 else ((badResModSq q (insert 0 A)).card : ℝ) / (q : ℝ) ^ 2)| ≤
    (∑ r ∈ Finset.range (epochQtot L0 m S q),
      |poolCount (bandB1 L0 m \ S)
          ((Finset.Icc 1 (epochX L0 m)).filter (fun x => x % epochQtot L0 m S q = r))
          (fun p => ω p.1) -
        (1 / 2 : ℝ) ^ (bandB1 L0 m \ S).card *
          ((Tstar (bandB1 L0 m \ S)
            ((Finset.Icc 1 (epochX L0 m)).filter (fun x => x % epochQtot L0 m S q = r))).card : ℝ)|) +
    (2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ (bandB1 L0 m).card * (epochX L0 m : ℝ) *
      (2 * Real.exp (-3 * epochL L0 m / 14) + 2 * Real.exp (-49 * epochL L0 m / 80)) := by
  classical
  set L := epochL L0 m
  set X := epochX L0 m
  set B1 := bandB1 L0 m
  set Q := epochQtot L0 m S q
  set U := crtResSet L0 m ω A S q
  rcases card_epochPool_filter_eq_sum (L0 := L0) (m := m) (q := q) (ω := ω) (A := A) (S := S) hL hS hq
    with ⟨hsum_eq, hmain_eq, hU_sub⟩
  have hlog20 := log_ge_twenty hL
  have hX_ge : (1 / 2 : ℝ) * Real.exp L ≤ (X : ℝ) := by
    have h1 := le_of_lt (Nat.sub_one_lt_floor (Real.exp L))
    have h2 : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    linarith
  have hSsub : S ⊆ bandM1 L0 m := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hScard : S.card ≤ 2 * epochR L0 m := by have := (Finset.mem_filter.mp hS).2; omega
  have hz1_y1 : epochZ1 L0 m ≤ epochY1 L0 m := Nat.floor_mono (by nlinarith)
  have hy1_z2 : epochY1 L0 m ≤ epochZ2 L0 m := Nat.floor_mono (by nlinarith)
  have hS_pr : ∀ p ∈ S, p.Prime ∧ p ≤ epochZ2 L0 m := by
    intro p hp
    rcases Finset.mem_union.mp (hSsub hp) with h1 | h2
    · have hm := Finset.mem_filter.mp h1
      exact ⟨hm.2, le_trans (Finset.mem_Ioc.mp hm.1).2 hy1_z2⟩
    · have hm := Finset.mem_filter.mp h2
      exact ⟨hm.2, (Finset.mem_Ioc.mp hm.1).2⟩
  have hQ_pos : 0 < Q := by
    unfold Q epochQtot
    have hq_pos : 0 < q := by
      rcases Finset.mem_insert.mp hq with rfl | hq3
      · norm_num
      · exact (Finset.mem_filter.mp hq3).2.pos
    exact Nat.mul_pos (Nat.mul_pos (primorialSq_pos _) (Finset.prod_pos fun p hp => pow_pos (hS_pr p hp).1.pos 2)) (pow_pos hq_pos 2)
  have hQ_le : (Q : ℝ) ≤ Real.exp (3 * L / 16) := by
    unfold Q epochQtot; push_cast
    have hQz1 : (primorialSq (epochZ1 L0 m) : ℝ) ≤ Real.exp (L / 16) := by
      refine le_trans (primorialSq_le_exp primeBounds_proved _) (Real.exp_le_exp.mpr ?_)
      have := Nat.floor_le (show 0 ≤ L / 64 by linarith); linarith
    have hQS : (∏ p ∈ S, (p : ℝ) ^ 2) ≤ Real.exp (L / 16) := by
      have hz2_le : (epochZ2 L0 m : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
      have hR_le : (epochR L0 m : ℝ) ≤ L / (128 * Real.log L) := Nat.floor_le (by positivity)
      have h1 : (∏ p ∈ S, (p : ℝ) ^ 2) ≤ L ^ (4 * S.card) := by
        calc _ ≤ ∏ _p ∈ S, L ^ 4 := Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => by
              have hple : (p : ℝ) ≤ L ^ 2 := le_trans (by exact_mod_cast (hS_pr p hp).2) hz2_le
              calc (p : ℝ) ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hple 2
                _ = L ^ 4 := by ring)
          _ = L ^ (4 * S.card) := by rw [Finset.prod_const, ← pow_mul]
      have h2 : L ^ (4 * S.card) = Real.exp (((4 * S.card : ℕ) : ℝ) * Real.log L) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [h2] at h1
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have h3 : ((4 * S.card : ℕ) : ℝ) ≤ L / (16 * Real.log L) := by
        have : (S.card : ℝ) ≤ 2 * (epochR L0 m : ℝ) := by exact_mod_cast hScard
        push_cast; linarith
      have h4 : (L / (16 * Real.log L)) * Real.log L = L / 16 := by field_simp [show Real.log L ≠ 0 by linarith]
      nlinarith
    have hq2 : (q : ℝ) ^ 2 ≤ Real.exp (L / 16) := by
      have hq_le : (q : ℝ) ≤ Real.exp (L / 32) := by
        rcases Finset.mem_insert.mp hq with rfl | hq3
        · push_cast; linarith [Real.add_one_le_exp (L / 32)]
        · exact le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq3).1).2) (Nat.floor_le (Real.exp_pos _).le)
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le 2
      have h2 : (Real.exp (L / 32)) ^ 2 = Real.exp (L / 16) := by rw [sq, ← Real.exp_add]; congr 1; ring
      linarith
    have hexp3 : Real.exp (L / 16) * Real.exp (L / 16) * Real.exp (L / 16) = Real.exp (3 * L / 16) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hmul := mul_le_mul (mul_le_mul hQz1 hQS (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le)
      hq2 (sq_nonneg _) (by positivity)
    linarith
  have hQ_cop : ∀ p ∈ B1 \ S, Nat.Coprime Q (p ^ 2) := by
    intro p hp
    have hpB := (Finset.mem_sdiff.mp hp).1
    have hpS := (Finset.mem_sdiff.mp hp).2
    have hp_pr : p.Prime := (Finset.mem_filter.mp hpB).2
    have hp_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpB).1
    unfold Q epochQtot primorialSq
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.prod_left; intro r hr
        have hr1 := Finset.mem_filter.mp hr; have hrlt := Finset.mem_range.mp hr1.1
        exact ((Nat.coprime_primes hr1.2 hp_pr).mpr (by omega)).pow 2 2
      · apply Nat.Coprime.prod_left; intro r hr
        exact ((Nat.coprime_primes (hS_pr r hr).1 hp_pr).mpr (fun h => hpS (h ▸ hr))).pow 2 2
    · rcases Finset.mem_insert.mp hq with rfl | hq3
      · simp
      · have hq_pr : q.Prime := (Finset.mem_filter.mp hq3).2
        have hq_gt : epochZ2 L0 m < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq3).1).1
        exact ((Nat.coprime_primes hq_pr hp_pr).mpr (by omega)).pow 2 2
  rw [hsum_eq, ← hmain_eq]
  set M_r : ℝ := (1 / 2 : ℝ) ^ (B1 \ S).card * (((X : ℝ) / (Q : ℝ)) * ∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2))
  have hmain_sum : (U.card : ℝ) / (Q : ℝ) * (1 / 2 : ℝ) ^ (B1 \ S).card *
      (∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) * (X : ℝ) = ∑ _r ∈ U, M_r := by
    simp only [Finset.sum_const, nsmul_eq_mul, M_r]; ring
  rw [hmain_sum, ← Finset.sum_sub_distrib]
  have htri : |∑ r ∈ U, (poolCount (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r)) (fun p => ω p.1) - M_r)| ≤
      (∑ r ∈ U, |poolCount (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r)) (fun p => ω p.1) -
        (1 / 2 : ℝ) ^ (B1 \ S).card * ((Tstar (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r))).card : ℝ)|) +
      (∑ r ∈ U, (1 / 2 : ℝ) ^ (B1 \ S).card *
        |((Tstar (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r))).card : ℝ) -
          ((X : ℝ) / (Q : ℝ)) * ∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)|) := by
    rw [← Finset.sum_add_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => ?_)
    have hsub := abs_sub_le
      (poolCount (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r)) (fun p => ω p.1))
      ((1 / 2 : ℝ) ^ (B1 \ S).card * ((Tstar (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r))).card : ℝ))
      M_r
    have hfac : |(1 / 2 : ℝ) ^ (B1 \ S).card * ((Tstar (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r))).card : ℝ) - M_r| =
        (1 / 2 : ℝ) ^ (B1 \ S).card *
          |((Tstar (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r))).card : ℝ) -
            ((X : ℝ) / (Q : ℝ)) * ∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)| := by
      dsimp only [M_r]; rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    linarith
  have hpart1 : (∑ r ∈ U, |poolCount (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r)) (fun p => ω p.1) -
        (1 / 2 : ℝ) ^ (B1 \ S).card * ((Tstar (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r))).card : ℝ)|) ≤
      ∑ r ∈ Finset.range Q, |poolCount (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r)) (fun p => ω p.1) -
        (1 / 2 : ℝ) ^ (B1 \ S).card * ((Tstar (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r))).card : ℝ)| :=
    Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun _ _ _ => abs_nonneg _)
  have hU_card : (U.card : ℝ) ≤ (Q : ℝ) := by
    have : U.card ≤ Q := by calc U.card ≤ (Finset.range Q).card := Finset.card_le_card hU_sub
      _ = Q := Finset.card_range Q
    exact_mod_cast this
  have hpow2 : (1 / 2 : ℝ) ^ (B1 \ S).card ≤ (2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ B1.card := by
    have hcard_le : B1.card ≤ (B1 \ S).card + 2 * epochR L0 m := by
      have h1 : B1 ⊆ (B1 \ S) ∪ S := fun x hx => by by_cases hxS : x ∈ S <;> simp [hx, hxS]
      have h2 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      omega
    have h1 := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) hcard_le
    rw [pow_add] at h1
    have h2 : (2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ (2 * epochR L0 m) = 1 := by rw [← mul_pow]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ (2 * epochR L0 m) by positivity)
    linarith
  have hQErr : (Q : ℝ) * Real.exp (L / 5) ≤ (X : ℝ) * (2 * Real.exp (-49 * L / 80)) := by
    have h1 : (Q : ℝ) * Real.exp (L / 5) ≤ Real.exp (3 * L / 16) * Real.exp (L / 5) :=
      mul_le_mul_of_nonneg_right hQ_le (Real.exp_pos _).le
    have h2 : Real.exp (3 * L / 16) * Real.exp (L / 5) = Real.exp (31 * L / 80) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp L * Real.exp (-49 * L / 80) = Real.exp (31 * L / 80) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-49 * L / 80)]
  have hpart2 : (∑ r ∈ U, (1 / 2 : ℝ) ^ (B1 \ S).card *
        |((Tstar (B1 \ S) ((Finset.Icc 1 X).filter (fun x => x % Q = r))).card : ℝ) -
          ((X : ℝ) / (Q : ℝ)) * ∏ p ∈ B1 \ S, (1 - (1 : ℝ) / (p : ℝ) ^ 2)|) ≤
      (2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ B1.card * (X : ℝ) *
        (2 * Real.exp (-3 * L / 14) + 2 * Real.exp (-49 * L / 80)) := by
    calc _ ≤ ∑ _r ∈ U, ((1 / 2 : ℝ) ^ (B1 \ S).card *
            (((X : ℝ) / (Q : ℝ)) * (2 * Real.exp (-3 * L / 14)) + Real.exp (L / 5))) := by
          apply Finset.sum_le_sum; intro r hr
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact card_Tstar_ap_epoch_err hL hQ_pos hQ_le (Finset.mem_range.mp (hU_sub hr)) Finset.sdiff_subset hQ_cop
      _ = (U.card : ℝ) * ((1 / 2 : ℝ) ^ (B1 \ S).card *
            (((X : ℝ) / (Q : ℝ)) * (2 * Real.exp (-3 * L / 14)) + Real.exp (L / 5))) := by simp
      _ ≤ (Q : ℝ) * ((1 / 2 : ℝ) ^ (B1 \ S).card *
            (((X : ℝ) / (Q : ℝ)) * (2 * Real.exp (-3 * L / 14)) + Real.exp (L / 5))) :=
          mul_le_mul_of_nonneg_right hU_card (by positivity)
      _ = (1 / 2 : ℝ) ^ (B1 \ S).card * ((X : ℝ) * (2 * Real.exp (-3 * L / 14)) + (Q : ℝ) * Real.exp (L / 5)) := by
          have hQne : (Q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hQ_pos)
          field_simp [hQne]; ring
      _ ≤ (1 / 2 : ℝ) ^ (B1 \ S).card * ((X : ℝ) * (2 * Real.exp (-3 * L / 14)) + (X : ℝ) * (2 * Real.exp (-49 * L / 80))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 / 2 : ℝ) ^ (B1 \ S).card * ((X : ℝ) * (2 * Real.exp (-3 * L / 14) + 2 * Real.exp (-49 * L / 80))) := by ring
      _ ≤ ((2 : ℝ) ^ (2 * epochR L0 m) * (1 / 2 : ℝ) ^ B1.card) *
            ((X : ℝ) * (2 * Real.exp (-3 * L / 14) + 2 * Real.exp (-49 * L / 80))) :=
          mul_le_mul_of_nonneg_right hpow2 (by positivity)
      _ = _ := by ring
  linarith

end Erdos1103
