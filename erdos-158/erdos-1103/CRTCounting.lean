import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Erdos1103.Defs
import Erdos1103.SmallPrimes
import Erdos1103.AnalyticBounds
import Erdos1103.GreedyStep

namespace Erdos1103

/-- Residues r ∈ [0, p²) such that p² ∣ a + r for some a ∈ A₀. -/
def badResModSq (p : ℕ) (A₀ : Finset ℕ) : Finset ℕ :=
  (Finset.range (p ^ 2)).filter (fun r => ∃ a ∈ A₀, p ^ 2 ∣ a + r)

lemma badResModSq_subset (p : ℕ) (A₀ : Finset ℕ) :
    badResModSq p A₀ ⊆ Finset.range (p ^ 2) :=
  Finset.filter_subset _ _

/-- x mod p² lies in badResModSq p A₀ iff BadPrime p A₀ x. -/
lemma mem_badResModSq_iff {p x : ℕ} {A₀ : Finset ℕ} (hp : 0 < p) :
    x % p ^ 2 ∈ badResModSq p A₀ ↔ BadPrime p A₀ x := by
  simp only [badResModSq, Finset.mem_filter, Finset.mem_range, BadPrime]
  have hp2 : 0 < p ^ 2 := pow_pos hp 2
  constructor
  · rintro ⟨_, a, ha, hdvd⟩
    refine ⟨a, ha, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hdvd
  · rintro ⟨a, ha, hdvd⟩
    refine ⟨Nat.mod_lt x hp2, a, ha, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- At most |A₀| residue classes mod p² are bad for A₀. -/
theorem card_badResModSq_le (p : ℕ) (A₀ : Finset ℕ) (hp : 0 < p) :
    (badResModSq p A₀).card ≤ A₀.card := by
  have hp2 : 0 < p ^ 2 := pow_pos hp 2
  have hsub : badResModSq p A₀ ⊆ A₀.image (fun a => (p ^ 2 - a % p ^ 2) % p ^ 2) := by
    intro r hr
    simp only [badResModSq, Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨hrlt, a, ha, hdvd⟩
    refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    have hmod : (a % p ^ 2 + r) % p ^ 2 = 0 := by
      rw [← Nat.add_mod_left, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hdvd
    have halt : a % p ^ 2 < p ^ 2 := Nat.mod_lt a hp2
    by_cases ha0 : a % p ^ 2 = 0
    · rw [ha0, Nat.sub_zero, Nat.mod_self]
      rw [ha0, zero_add, Nat.mod_eq_of_lt hrlt] at hmod
      exact hmod.symm
    · have hsum : a % p ^ 2 + r = p ^ 2 := by
        have hlt2 : a % p ^ 2 + r < 2 * p ^ 2 := by omega
        have hpos : 0 < a % p ^ 2 + r := by omega
        have hd : p ^ 2 ∣ a % p ^ 2 + r := Nat.dvd_of_mod_eq_zero hmod
        rcases hd with ⟨k, hk⟩
        have hk1 : k = 1 := by nlinarith
        omega
      have hsub_lt : p ^ 2 - a % p ^ 2 < p ^ 2 := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      omega
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Safe residue set mod p² used by smallSafePool: {1} for p = 2, allowedResModSq for odd p. -/
def safeRes (A : Finset ℕ) (p : ℕ) : Finset ℕ :=
  if p = 2 then {1} else allowedResModSq p A

lemma safeRes_subset (A : Finset ℕ) (p : ℕ) :
    safeRes A p ⊆ Finset.range (p ^ 2) := by
  unfold safeRes
  split_ifs with h2
  · subst h2
    intro r hr
    simp only [Finset.mem_singleton] at hr
    subst hr
    simp
  · intro r hr
    simp only [allowedResModSq, Finset.mem_filter, Finset.mem_Ico] at hr
    exact Finset.mem_range.mpr hr.1.2

/-- Single-residue count in [1, X]: X / M ≤ |{x ∈ [1, X] : x % M = r}| ≤ X / M + 1. -/
lemma card_Icc_filter_mod_eq_bounds {X M r : ℕ} (hM : 0 < M) (hr : r < M) :
    X / M ≤ ((Finset.Icc 1 X).filter (fun x => x % M = r)).card ∧
    ((Finset.Icc 1 X).filter (fun x => x % M = r)).card ≤ X / M + 1 := by
  set F := (Finset.Icc 1 X).filter (fun x => x % M = r)
  constructor
  · set c := if r = 0 then M else r
    have hle : (Finset.range (X / M)).card ≤ F.card := by
      apply Finset.card_le_card_of_injOn (fun q => q * M + c)
      · intro q hq
        have hqlt : q < X / M := Finset.mem_range.mp (Finset.mem_coe.mp hq)
        have hq1 : (q + 1) * M ≤ X := by
          calc (q + 1) * M ≤ (X / M) * M := Nat.mul_le_mul_right M hqlt
            _ ≤ X := Nat.div_mul_le_self X M
        simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        by_cases hr0 : r = 0
        · have hc : c = M := if_pos hr0
          rw [hc]
          refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
          rw [hr0, show q * M + M = (q + 1) * M by ring, Nat.mul_mod_left]
        · have hc : c = r := if_neg hr0
          rw [hc]
          refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      · intro q₁ _ q₂ _ h
        have h1 : q₁ * M = q₂ * M := by omega
        exact Nat.eq_of_mul_eq_mul_right hM h1
    simpa using hle
  · have hle : F.card ≤ (Finset.range (X / M + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x / M)
      · intro x hx
        have hxX : x ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxX)))
      · intro x hx y hy hxy
        have hmx : x % M = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hmy : y % M = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        have hdx := Nat.div_add_mod x M
        have hdy := Nat.div_add_mod y M
        omega
    simpa using hle

/-- Multi-residue count in [1, X] with error at most |R|. -/
theorem card_Icc_filter_mod_approx {X M : ℕ} {R : Finset ℕ}
    (hM : 0 < M) (hR : R ⊆ Finset.range M) :
    |(((Finset.Icc 1 X).filter (fun x => x % M ∈ R)).card : ℝ) -
        ((R.card : ℝ) / (M : ℝ)) * (X : ℝ)| ≤ (R.card : ℝ) := by
  have hbi : (Finset.Icc 1 X).filter (fun x => x % M ∈ R) =
      R.biUnion (fun r => (Finset.Icc 1 X).filter (fun x => x % M = r)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hmem⟩; exact ⟨x % M, hmem, hx, rfl⟩
    · rintro ⟨r, hr, hx, heq⟩; exact ⟨hx, heq ▸ hr⟩
  have hdisj : (R : Set ℕ).PairwiseDisjoint (fun r => (Finset.Icc 1 X).filter (fun x => x % M = r)) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    exact hne (h1.symm.trans h2)
  have hcard : ((Finset.Icc 1 X).filter (fun x => x % M ∈ R)).card =
      ∑ r ∈ R, ((Finset.Icc 1 X).filter (fun x => x % M = r)).card := by
    rw [hbi, Finset.card_biUnion hdisj]
  have hlo_nat : R.card * (X / M) ≤ ((Finset.Icc 1 X).filter (fun x => x % M ∈ R)).card := by
    rw [hcard]
    calc R.card * (X / M) = ∑ _r ∈ R, (X / M) := by simp
      _ ≤ ∑ r ∈ R, ((Finset.Icc 1 X).filter (fun x => x % M = r)).card := by
          apply Finset.sum_le_sum
          intro r hr
          exact (card_Icc_filter_mod_eq_bounds hM (Finset.mem_range.mp (hR hr))).1
  have hhi_nat : ((Finset.Icc 1 X).filter (fun x => x % M ∈ R)).card ≤ R.card * (X / M + 1) := by
    rw [hcard]
    calc ∑ r ∈ R, ((Finset.Icc 1 X).filter (fun x => x % M = r)).card
        ≤ ∑ _r ∈ R, (X / M + 1) := by
          apply Finset.sum_le_sum
          intro r hr
          exact (card_Icc_filter_mod_eq_bounds hM (Finset.mem_range.mp (hR hr))).2
      _ = R.card * (X / M + 1) := by simp
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiv_hi : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast Nat.div_mul_le_self X M
  have hdiv_lo : (X : ℝ) / (M : ℝ) - 1 ≤ ((X / M : ℕ) : ℝ) := by
    have h1 : X < (X / M + 1) * M := by
      have hmod := Nat.mod_lt X hM
      have hdm := Nat.div_add_mod X M
      nlinarith
    have h2 : (X : ℝ) ≤ ((X / M : ℕ) : ℝ) * (M : ℝ) + (M : ℝ) := by
      have : (X : ℝ) < (((X / M + 1) * M : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hM_pos]
    linarith
  have hlo : (R.card : ℝ) * ((X / M : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun x => x % M ∈ R)).card : ℝ) := by exact_mod_cast hlo_nat
  have hhi : (((Finset.Icc 1 X).filter (fun x => x % M ∈ R)).card : ℝ) ≤
      (R.card : ℝ) * (((X / M : ℕ) : ℝ) + 1) := by exact_mod_cast hhi_nat
  have hRnn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · have h1 : (R.card : ℝ) * ((X : ℝ) / (M : ℝ) - 1) ≤ (R.card : ℝ) * ((X / M : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_lo hRnn
    have h2 : (R.card : ℝ) / (M : ℝ) * (X : ℝ) = (R.card : ℝ) * ((X : ℝ) / (M : ℝ)) := by ring
    linarith
  · have h1 : (R.card : ℝ) * (((X / M : ℕ) : ℝ) + 1) ≤ (R.card : ℝ) * ((X : ℝ) / (M : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hRnn
    have h2 : (R.card : ℝ) / (M : ℝ) * (X : ℝ) = (R.card : ℝ) * ((X : ℝ) / (M : ℝ)) := by ring
    linarith

/-- Binary CRT cardinality for coprime moduli m₁, m₂. -/
lemma card_crt_pair {m₁ m₂ : ℕ} {R₁ R₂ : Finset ℕ}
    (hcop : Nat.Coprime m₁ m₂) (hR₁ : R₁ ⊆ Finset.range m₁) (hR₂ : R₂ ⊆ Finset.range m₂) :
    ((Finset.range (m₁ * m₂)).filter (fun r => r % m₁ ∈ R₁ ∧ r % m₂ ∈ R₂)).card =
      R₁.card * R₂.card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun r _ => (r % m₁, r % m₂))
  · intro r hr
    have hr2 := (Finset.mem_filter.mp hr).2
    exact Finset.mem_product.mpr hr2
  · intro r₁ hr₁ r₂ hr₂ heq
    have hlt₁ : r₁ < m₁ * m₂ := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hlt₂ : r₂ < m₁ * m₂ := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have h1 : r₁ ≡ r₂ [MOD m₁] := congrArg Prod.fst heq
    have h2 : r₁ ≡ r₂ [MOD m₂] := congrArg Prod.snd heq
    have hmul : r₁ ≡ r₂ [MOD m₁ * m₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    change r₁ % (m₁ * m₂) = r₂ % (m₁ * m₂) at hmul
    rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmul
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have halt : p.1 < m₁ := Finset.mem_range.mp (hR₁ ha)
    have hblt : p.2 < m₂ := Finset.mem_range.mp (hR₂ hb)
    have hpos : 0 < m₁ * m₂ := Nat.mul_pos (by omega) (by omega)
    let cr := Nat.chineseRemainder hcop p.1 p.2
    refine ⟨cr.val % (m₁ * m₂), ?_, ?_⟩
    · have hmod₁ : (cr.val % (m₁ * m₂)) % m₁ = p.1 := by
        rw [Nat.mod_mul_right_mod]
        have h := cr.property.1
        change cr.val % m₁ = p.1 % m₁ at h
        rw [h, Nat.mod_eq_of_lt halt]
      have hmod₂ : (cr.val % (m₁ * m₂)) % m₂ = p.2 := by
        rw [Nat.mod_mul_left_mod]
        have h := cr.property.2
        change cr.val % m₂ = p.2 % m₂ at h
        rw [h, Nat.mod_eq_of_lt hblt]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hpos), hmod₁ ▸ ha, hmod₂ ▸ hb⟩
    · apply Prod.ext
      · rw [Nat.mod_mul_right_mod]
        have h := cr.property.1
        change cr.val % m₁ = p.1 % m₁ at h
        rw [h, Nat.mod_eq_of_lt halt]
      · rw [Nat.mod_mul_left_mod]
        have h := cr.property.2
        change cr.val % m₂ = p.2 % m₂ at h
        rw [h, Nat.mod_eq_of_lt hblt]

/-- Combined residue set mod ∏_{p ∈ ps} p². -/
def crtRes (ps : Finset ℕ) (R : ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.range (∏ p ∈ ps, p ^ 2)).filter (fun r => ∀ p ∈ ps, r % p ^ 2 ∈ R p)

lemma crtRes_subset (ps : Finset ℕ) (R : ℕ → Finset ℕ) :
    crtRes ps R ⊆ Finset.range (∏ p ∈ ps, p ^ 2) :=
  Finset.filter_subset _ _

/-- Exact CRT product cardinality for a finite set of distinct primes. -/
theorem crtRes_card (ps : Finset ℕ) (R : ℕ → Finset ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (hR : ∀ p ∈ ps, R p ⊆ Finset.range (p ^ 2)) :
    (crtRes ps R).card = ∏ p ∈ ps, (R p).card := by
  induction ps using Finset.induction_on with
  | empty =>
    simp [crtRes]
  | insert q s hq ih =>
    have hq_prime : q.Prime := hprime q (Finset.mem_insert_self q s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    have hs_R : ∀ p ∈ s, R p ⊆ Finset.range (p ^ 2) := fun p hp => hR p (Finset.mem_insert_of_mem hp)
    have hq_R : R q ⊆ Finset.range (q ^ 2) := hR q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime (q ^ 2) (∏ p ∈ s, p ^ 2) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime : p.Prime := hs_prime p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact ((Nat.coprime_primes hq_prime hp_prime).mpr hne).pow 2 2
    have hprod_pos : 0 < ∏ p ∈ s, p ^ 2 := Finset.prod_pos (fun p hp => pow_pos (hs_prime p hp).pos 2)
    have heq : crtRes (insert q s) R =
        (Finset.range (q ^ 2 * ∏ p ∈ s, p ^ 2)).filter
          (fun r => r % q ^ 2 ∈ R q ∧ r % (∏ p ∈ s, p ^ 2) ∈ crtRes s R) := by
      ext r
      simp only [crtRes, Finset.prod_insert hq, Finset.mem_filter, Finset.mem_range,
        Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hall⟩
        refine ⟨hlt, hall q (Or.inl rfl), Nat.mod_lt r hprod_pos, ?_⟩
        intro p hp
        have hdvd : p ^ 2 ∣ ∏ x ∈ s, x ^ 2 := Finset.dvd_prod_of_mem (fun x => x ^ 2) hp
        rw [Nat.mod_mod_of_dvd r hdvd]
        exact hall p (Or.inr hp)
      · rintro ⟨hlt, hqr, _, hsr⟩
        refine ⟨hlt, ?_⟩
        intro p hp
        rcases hp with rfl | hp
        · exact hqr
        · have hdvd : p ^ 2 ∣ ∏ x ∈ s, x ^ 2 := Finset.dvd_prod_of_mem (fun x => x ^ 2) hp
          have := hsr p hp
          rwa [Nat.mod_mod_of_dvd r hdvd] at this
    rw [heq, card_crt_pair hcop hq_R (crtRes_subset s R), ih hs_prime hs_R, Finset.prod_insert hq]

/-- Local density δ₁ of smallSafePool z₁ X A. -/
noncomputable def safePoolDensity (z₁ : ℕ) (A : Finset ℕ) : ℝ :=
  (∏ p ∈ primesUpTo z₁, ((safeRes A p).card : ℝ)) / (primorialSq z₁ : ℝ)

lemma safePoolDensity_le_one (z₁ : ℕ) (A : Finset ℕ) : safePoolDensity z₁ A ≤ 1 := by
  unfold safePoolDensity primorialSq
  have hpos : (0 : ℝ) < ((∏ p ∈ primesUpTo z₁, p ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast primorialSq_pos z₁
  rw [div_le_one hpos]
  push_cast
  apply Finset.prod_le_prod
  · intro _ _; positivity
  · intro p _
    have hle : (safeRes A p).card ≤ p ^ 2 := by
      calc (safeRes A p).card ≤ (Finset.range (p ^ 2)).card := Finset.card_le_card (safeRes_subset A p)
        _ = p ^ 2 := Finset.card_range _
    exact_mod_cast hle

/-- Lower bound δ₁ ≥ (1/4) * (1/3)^(π(z₁)) for z₁ ≥ 2. -/
theorem safePoolDensity_ge {z₁ : ℕ} {A : Finset ℕ}
    (hA : HasSquarefreeSums A) (hz : 2 ≤ z₁) :
    (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ (primeCount z₁) ≤ safePoolDensity z₁ A := by
  unfold safePoolDensity primorialSq primeCount
  push_cast
  rw [← Finset.prod_div_distrib]
  have h2mem : 2 ∈ primesUpTo z₁ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  rw [← Finset.mul_prod_erase _ _ h2mem]
  have h2val : ((safeRes A 2).card : ℝ) / ((2 : ℝ) ^ 2) = 1 / 4 := by
    simp [safeRes]; norm_num
  rw [h2val]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc (1 / 3 : ℝ) ^ (primesUpTo z₁).card
      ≤ (1 / 3 : ℝ) ^ ((primesUpTo z₁).erase 2).card := by
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        exact Finset.card_le_card (Finset.erase_subset _ _)
    _ = ∏ _p ∈ (primesUpTo z₁).erase 2, (1 / 3 : ℝ) := by simp
    _ ≤ ∏ p ∈ (primesUpTo z₁).erase 2, ((safeRes A p).card : ℝ) / (p : ℝ) ^ 2 := by
        apply Finset.prod_le_prod
        · intro _ _; norm_num
        · intro p hp
          have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
          have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
          have hp3 : 3 ≤ p := by have := hpr.two_le; omega
          have hcard := two_mul_card_allowedResModSq_ge hA hpr
          have hsr : safeRes A p = allowedResModSq p A := if_neg hne2
          rw [hsr, div_le_div_iff₀ (by norm_num) (by positivity)]
          have hcard_real : (p : ℝ) ^ 2 - 1 ≤ 2 * ((allowedResModSq p A).card : ℝ) := by
            have h1 : p ^ 2 ≥ 1 := by nlinarith
            have h2 : ((p ^ 2 - 1 : ℕ) : ℝ) ≤ ((2 * (allowedResModSq p A).card : ℕ) : ℝ) := by
              exact_mod_cast hcard
            rw [Nat.cast_sub h1] at h2
            push_cast at h2
            linarith
          have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          nlinarith

lemma safePoolDensity_pos {z₁ : ℕ} {A : Finset ℕ}
    (hA : HasSquarefreeSums A) (hz : 2 ≤ z₁) : 0 < safePoolDensity z₁ A :=
  lt_of_lt_of_le (by positivity) (safePoolDensity_ge hA hz)

/--
Master CRT counting theorem for the Brun sieve:
Counts x ∈ smallSafePool z₁ X A satisfying BadPrime p A₀ x for all p ∈ S,
where S is a finite set of primes disjoint from primesUpTo z₁.
-/
theorem card_smallSafePool_filter_bad_approx {z₁ X : ℕ} {A A₀ S : Finset ℕ}
    (hz : 2 ≤ z₁) (hS_prime : ∀ p ∈ S, p.Prime) (hS_disj : Disjoint (primesUpTo z₁) S) :
    |(((smallSafePool z₁ X A).filter (fun x => ∀ p ∈ S, BadPrime p A₀ x)).card : ℝ) -
        safePoolDensity z₁ A * (∏ p ∈ S, ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2) * (X : ℝ)| ≤
      safePoolDensity z₁ A * (primorialSq z₁ : ℝ) * (∏ p ∈ S, ((badResModSq p A₀).card : ℝ)) := by
  classical
  set P₁ := primesUpTo z₁
  set ps := P₁ ∪ S
  set R : ℕ → Finset ℕ := fun p => if p ∈ P₁ then safeRes A p else badResModSq p A₀
  set M := ∏ p ∈ ps, p ^ 2
  have hps_prime : ∀ p ∈ ps, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (Finset.mem_filter.mp hp1).2
    · exact hS_prime p hp2
  have hps_R : ∀ p ∈ ps, R p ⊆ Finset.range (p ^ 2) := by
    intro p _
    dsimp only [R]
    split_ifs
    · exact safeRes_subset A p
    · exact badResModSq_subset p A₀
  have hM_pos : 0 < M := Finset.prod_pos (fun p hp => pow_pos (hps_prime p hp).pos 2)
  have h2mem : 2 ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hfilter_eq :
      (smallSafePool z₁ X A).filter (fun x => ∀ p ∈ S, BadPrime p A₀ x) =
        (Finset.Icc 1 X).filter (fun x => x % M ∈ crtRes ps R) := by
    ext x
    simp only [smallSafePool, Finset.mem_filter, crtRes, Finset.mem_range]
    constructor
    · rintro ⟨⟨hxIcc, hx4, hxodd⟩, hxS⟩
      refine ⟨hxIcc, Nat.mod_lt x hM_pos, ?_⟩
      intro p hp
      have hdvd : p ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun q => q ^ 2) hp
      rw [Nat.mod_mod_of_dvd x hdvd]
      dsimp only [R]
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rw [if_pos hp1]
        unfold safeRes
        by_cases h2 : p = 2
        · subst h2; simp [hx4]
        · rw [if_neg h2]; exact hxodd p hp1 h2
      · have hnot : p ∉ P₁ := Finset.disjoint_right.mp hS_disj hp2
        rw [if_neg hnot]
        exact (mem_badResModSq_iff (hS_prime p hp2).pos).mpr (hxS p hp2)
    · rintro ⟨hxIcc, _, hall⟩
      refine ⟨⟨hxIcc, ?_, ?_⟩, ?_⟩
      · have h2 := hall 2 (Finset.mem_union_left S h2mem)
        have hdvd : 2 ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun q => q ^ 2) (Finset.mem_union_left S h2mem)
        rw [Nat.mod_mod_of_dvd x hdvd] at h2
        dsimp only [R] at h2
        rw [if_pos h2mem] at h2
        simpa [safeRes] using h2
      · intro p hp1 hne2
        have hp := hall p (Finset.mem_union_left S hp1)
        have hdvd : p ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun q => q ^ 2) (Finset.mem_union_left S hp1)
        rw [Nat.mod_mod_of_dvd x hdvd] at hp
        dsimp only [R] at hp
        rw [if_pos hp1] at hp
        simpa [safeRes, hne2] using hp
      · intro p hp2
        have hp := hall p (Finset.mem_union_right P₁ hp2)
        have hdvd : p ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun q => q ^ 2) (Finset.mem_union_right P₁ hp2)
        rw [Nat.mod_mod_of_dvd x hdvd] at hp
        dsimp only [R] at hp
        have hnot : p ∉ P₁ := Finset.disjoint_right.mp hS_disj hp2
        rw [if_neg hnot] at hp
        exact (mem_badResModSq_iff (hS_prime p hp2).pos).mp hp
  rw [hfilter_eq]
  have happrox := card_Icc_filter_mod_approx (X := X) hM_pos (crtRes_subset ps R)
  have hcard : (crtRes ps R).card = (∏ p ∈ P₁, (safeRes A p).card) * (∏ p ∈ S, (badResModSq p A₀).card) := by
    rw [crtRes_card ps R hps_prime hps_R, Finset.prod_union hS_disj]
    congr 1
    · apply Finset.prod_congr rfl; intro p hp; simp [R, hp]
    · apply Finset.prod_congr rfl; intro p hp
      have hnot : p ∉ P₁ := Finset.disjoint_right.mp hS_disj hp
      simp [R, hnot]
  have hM_eq : M = primorialSq z₁ * ∏ p ∈ S, p ^ 2 := by
    dsimp only [M, ps, P₁]
    rw [Finset.prod_union hS_disj]
    rfl
  have hQ_ne : (primorialSq z₁ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (primorialSq_pos z₁))
  have hcard_real : ((crtRes ps R).card : ℝ) =
      safePoolDensity z₁ A * (primorialSq z₁ : ℝ) * (∏ p ∈ S, ((badResModSq p A₀).card : ℝ)) := by
    rw [hcard]
    unfold safePoolDensity
    push_cast
    field_simp [hQ_ne]
  have hratio : ((crtRes ps R).card : ℝ) / (M : ℝ) =
      safePoolDensity z₁ A * (∏ p ∈ S, ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2) := by
    rw [hcard, hM_eq]
    unfold safePoolDensity
    push_cast
    rw [Finset.prod_div_distrib]
    ring
  rwa [hratio, hcard_real] at happrox

end Erdos1103
