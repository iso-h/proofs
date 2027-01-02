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
import Erdos1103.Main

namespace Erdos1103

private lemma pow_div_fact_le_exp {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg ht (n + 1))
  exact Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma log_le_div_256 {L : ℝ} (hL : (10 ^ 7 : ℝ) ≤ L) :
    Real.log L ≤ L / 256 := by
  have hLpos : 0 < L := by linarith
  have h512 : Real.log 512 ≤ 9 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2pow : (512 : ℝ) ≤ Real.exp 9 := by
      have h9 : (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
      have hexp9 : Real.exp 9 = (Real.exp 1) ^ 9 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h9, hexp9]
      exact pow_le_pow_left₀ (by norm_num) he1 9
    calc Real.log 512 ≤ Real.log (Real.exp 9) := Real.log_le_log (by norm_num) h2pow
      _ = 9 := Real.log_exp 9
  have hdiv : Real.log (L / 512) ≤ L / 512 := by
    have h1 := Real.add_one_le_exp (Real.log (L / 512))
    rw [Real.exp_log (by linarith)] at h1
    linarith
  rw [Real.log_div (ne_of_gt hLpos) (by norm_num)] at hdiv
  linarith

private lemma cube_le_exp_div_16 {L : ℝ} (hL : (10 ^ 7 : ℝ) ≤ L) :
    L ^ 3 ≤ Real.exp (L / 16) := by
  have h1 := pow_div_fact_le_exp (t := L / 16) (by linarith) 4
  have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  rw [hfact] at h1
  have h2 : L ^ 3 ≤ (L / 16) ^ 4 / 24 := by
    have hcoeff : (L / 16) ^ 4 / 24 = (L / 1572864) * L ^ 3 := by ring
    rw [hcoeff]
    have hL3 : 0 ≤ L ^ 3 := by positivity
    have hge1 : 1 ≤ L / 1572864 := by linarith
    nlinarith
  exact le_trans h2 h1

private lemma sq_mul_le_exp_3_32 {L c : ℝ} (hc : 0 ≤ c) (hLpos : 0 < L) (hL : 8000 * c ≤ L) :
    c * L ^ 2 ≤ Real.exp (3 * L / 32) := by
  have h1 := pow_div_fact_le_exp (t := 3 * L / 32) (by positivity) 3
  have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfact] at h1
  have h2 : c * L ^ 2 ≤ (3 * L / 32) ^ 3 / 6 := by
    have hcoeff : (3 * L / 32) ^ 3 / 6 = (27 / 196608 : ℝ) * L * L ^ 2 := by ring
    rw [hcoeff]
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    have hcmp : c ≤ (27 / 196608 : ℝ) * L := by linarith
    exact mul_le_mul_of_nonneg_right hcmp hL2
  exact le_trans h2 h1

private lemma two_mul_sq_le_exp_div_8 {L : ℝ} (hL : (10 ^ 7 : ℝ) ≤ L) :
    2 * L ^ 2 + 1 ≤ Real.exp (L / 8) := by
  have h1 := pow_div_fact_le_exp (t := L / 8) (by linarith) 3
  have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfact] at h1
  have h2 : 2 * L ^ 2 + 1 ≤ (L / 8) ^ 3 / 6 := by
    have hcoeff : (L / 8) ^ 3 / 6 = (L / 3072) * L ^ 2 := by ring
    rw [hcoeff]
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have hge3 : 3 ≤ L / 3072 := by linarith
    nlinarith
  exact le_trans h2 h1

private lemma exp_neg_two_le_one_third : Real.exp (-2) ≤ (1 / 3 : ℝ) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) he2

/-- Union bound decomposing Band-1 survivors into good candidates, Band-2 hits, Band-3 hits, and A. -/
private lemma card_band1_le_good_add_bad
    {z₁ X : ℕ} {A A₀ M₁ M₂ M₃ : Finset ℕ}
    [∀ p x, Decidable (BadPrime p A₀ x)] :
    ((smallSafePool z₁ X A).filter (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card ≤
      ((smallSafePool z₁ X A).filter
        (fun x => (∀ p ∈ M₁ ∪ M₂ ∪ M₃, ¬ BadPrime p A₀ x) ∧ x ∉ A)).card +
      (∑ q ∈ M₂, (((smallSafePool z₁ X A).filter (fun x => BadPrime q A₀ x)).filter
        (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card) +
      (∑ q ∈ M₃, ∑ a ∈ A₀, ((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card) +
      A.card := by
  set P₁ := smallSafePool z₁ X A
  set S₁ := P₁.filter (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)
  set Sgood := P₁.filter (fun x => (∀ p ∈ M₁ ∪ M₂ ∪ M₃, ¬ BadPrime p A₀ x) ∧ x ∉ A)
  set U₂ := M₂.biUnion (fun q => (P₁.filter (fun x => BadPrime q A₀ x)).filter
    (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x))
  set U₃ := M₃.biUnion (fun q => A₀.biUnion (fun a => (Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)))
  have hsub : S₁ ⊆ Sgood ∪ U₂ ∪ U₃ ∪ A := by
    intro x hx
    have hx1 := Finset.mem_filter.mp hx
    have hxP : x ∈ P₁ := hx1.1
    have hxM1 : ∀ p ∈ M₁, ¬ BadPrime p A₀ x := hx1.2
    have hxIcc : x ∈ Finset.Icc 1 X := (Finset.mem_filter.mp hxP).1
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_right _ hxA
    · by_cases hM2 : ∃ q ∈ M₂, BadPrime q A₀ x
      · rcases hM2 with ⟨q, hqM2, hbq⟩
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨q, hqM2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxP, hbq⟩, hxM1⟩⟩
      · by_cases hM3 : ∃ q ∈ M₃, BadPrime q A₀ x
        · rcases hM3 with ⟨q, hqM3, a, haA0, hdvd⟩
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨q, hqM3, Finset.mem_biUnion.mpr ⟨a, haA0, Finset.mem_filter.mpr ⟨hxIcc, hdvd⟩⟩⟩
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hxP, ?_, hxA⟩
          intro p hp
          simp only [Finset.mem_union] at hp
          rcases hp with (hp1 | hp2) | hp3
          · exact hxM1 p hp1
          · exact fun h => hM2 ⟨p, hp2, h⟩
          · exact fun h => hM3 ⟨p, hp3, h⟩
  have hU₂ : U₂.card ≤ ∑ q ∈ M₂, ((P₁.filter (fun x => BadPrime q A₀ x)).filter
      (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card := Finset.card_biUnion_le
  have hU₃ : U₃.card ≤ ∑ q ∈ M₃, ∑ a ∈ A₀, ((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card := by
    refine le_trans Finset.card_biUnion_le ?_
    exact Finset.sum_le_sum fun q _ => Finset.card_biUnion_le
  have hcard : S₁.card ≤ (Sgood ∪ U₂ ∪ U₃ ∪ A).card := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (Sgood ∪ U₂ ∪ U₃) A
  have hu2 := Finset.card_union_le (Sgood ∪ U₂) U₃
  have hu3 := Finset.card_union_le Sgood U₂
  omega

/-- Any element surviving all three prime bands yields a valid squarefree-sum extension. -/
private lemma mem_good_implies_valid
    {z₁ z₂ z₃ X x : ℕ} {A : Finset ℕ}
    (hA : HasSquarefreeSums A) (hA4 : ∀ a ∈ A, a % 4 = 1) (hAX : ∀ a ∈ A, a ≤ X)
    (hz1 : 2 ≤ z₁) (hz12 : z₁ ≤ z₂) (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ Nat.sqrt (2 * X))
    (hx : x ∈ smallSafePool z₁ X A)
    (hx_notA : x ∉ A)
    (hx_bands : ∀ p ∈ (Finset.Ioc z₁ z₂).filter Nat.Prime ∪
        (Finset.Ioc z₂ z₃).filter Nat.Prime ∪
        (Finset.Ioc z₃ (Nat.sqrt (2 * X))).filter Nat.Prime,
      ¬ BadPrime p (insert 0 A) x) :
    x ∉ A ∧ x % 4 = 1 ∧ x ≤ X ∧ HasSquarefreeSums (insert x A) := by
  have hxIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  have hx4 : x % 4 = 1 := (Finset.mem_filter.mp hx).2.1
  have hx_pos : 1 ≤ x := hxIcc.1
  have hx_le : x ≤ X := hxIcc.2
  have hmem_band : ∀ p : ℕ, p.Prime → z₁ < p → p ≤ Nat.sqrt (2 * X) →
      p ∈ (Finset.Ioc z₁ z₂).filter Nat.Prime ∪
          (Finset.Ioc z₂ z₃).filter Nat.Prime ∪
          (Finset.Ioc z₃ (Nat.sqrt (2 * X))).filter Nat.Prime := by
    intro p hp hgt hle
    by_cases h1 : p ≤ z₂
    · apply Finset.mem_union_left; apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, h1⟩, hp⟩
    · by_cases h2 : p ≤ z₃
      · apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2⟩, hp⟩
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hle⟩, hp⟩
  refine ⟨hx_notA, hx4, hx_le, hasSquarefreeSums_insert hA ?_ ?_⟩
  · rw [squarefree_iff_no_prime_sq_dvd (by omega)]
    intro p hp hp2
    by_cases hle1 : p ≤ z₁
    · exact not_dvd_sq_double_of_mem_smallSafePool hx
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
    · have hp_sqrt : p ≤ Nat.sqrt (2 * X) := by
        rw [Nat.le_sqrt]; rw [sq] at hp2; omega
      have hnb := hx_bands p (hmem_band p hp (by omega) hp_sqrt)
      intro hdvd
      have hne2 : p ≠ 2 := by omega
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hne2
      have hcop : Nat.Coprime (p ^ 2) 2 :=
        Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr (by omega))
      have h2x : p ^ 2 ∣ 2 * x := by simpa [two_mul] using hdvd
      have hpx : p ^ 2 ∣ x := hcop.dvd_of_dvd_mul_left h2x
      exact hnb ⟨0, Finset.mem_insert_self 0 A, by simpa using hpx⟩
  · intro a ha
    rw [squarefree_iff_no_prime_sq_dvd (by omega)]
    intro p hp hp2
    by_cases hle1 : p ≤ z₁
    · have hnb := not_badPrime_of_mem_smallSafePool hA4 hx
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
      exact fun hdvd => hnb ⟨a, ha, hdvd⟩
    · have haX : a ≤ X := hAX a ha
      have hp_sqrt : p ≤ Nat.sqrt (2 * X) := by
        rw [Nat.le_sqrt]; rw [sq] at hp2; omega
      have hnb := hx_bands p (hmem_band p hp (by omega) hp_sqrt)
      exact fun hdvd => hnb ⟨a, Finset.mem_insert_of_mem ha, hdvd⟩

/-- Unconditional discharge of StepExists C for a sufficiently large constant C > 0. -/
theorem stepExists_proved : ∃ C : ℝ, 0 < C ∧ StepExists C := by
  classical
  rcases primeBounds_proved.pi_o_id (1 / 8) (by norm_num) with ⟨Z₀, hpi⟩
  rcases primeBounds_proved.tail_inv_p2 with ⟨C₁, hC₁, Z₁, htail⟩
  let C : ℝ := max (max (10 ^ 7 : ℝ) (32 * (Z₀ : ℝ) + 32 * (Z₁ : ℝ) + 32)) ((10 ^ 7 : ℝ) * C₁)
  have hC_ge1 : (10 ^ 7 : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_geZ : 32 * (Z₀ : ℝ) + 32 * (Z₁ : ℝ) + 32 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_geC1 : (10 ^ 7 : ℝ) * C₁ ≤ C := le_max_right _ _
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, ?_⟩
  intro k A hk hvalid
  rcases hvalid with ⟨hAcard, hAsq, hA4, hAbound⟩
  set L : ℝ := C * Real.sqrt ((k + 1 : ℕ) : ℝ)
  have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk1_ge1
  have hL_geC : C ≤ L := by nlinarith
  have hL_ge7 : (10 ^ 7 : ℝ) ≤ L := le_trans hC_ge1 hL_geC
  have hLpos : 0 < L := by linarith
  have hLsq : L ^ 2 = C ^ 2 * ((k + 1 : ℕ) : ℝ) := by
    dsimp only [L]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  set X : ℕ := Nat.floor (Real.exp L)
  have hX_le : (X : ℝ) ≤ Real.exp L := Nat.floor_le (Real.exp_pos L).le
  have hexpL_ge2 : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hX_ge : (1 / 2 : ℝ) * Real.exp L ≤ (X : ℝ) := by
    have h1 := le_of_lt (Nat.sub_one_lt_floor (Real.exp L))
    linarith
  have hAX : ∀ a ∈ A, a ≤ X := by
    intro a ha
    have h1 : (a : ℝ) ≤ Real.exp (C * Real.sqrt (k : ℝ)) := hAbound a ha
    have h2 : Real.exp (C * Real.sqrt (k : ℝ)) ≤ Real.exp L := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hCpos.le
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    exact Nat.le_floor (le_trans h1 h2)
  set A₀ : Finset ℕ := insert 0 A
  have hA0_card : (A₀.card : ℝ) ≤ L ^ 2 / C ^ 2 := by
    have h1 : A₀.card ≤ k + 1 := by
      calc A₀.card ≤ A.card + 1 := Finset.card_insert_le 0 A
        _ = k + 1 := by rw [hAcard]
    have h2 : (A₀.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((k + 1 : ℕ) : ℝ) = L ^ 2 / C ^ 2 := by
      rw [hLsq]; field_simp [ne_of_gt hCpos]
    linarith
  have hA0_le_L2 : (A₀.card : ℝ) ≤ L ^ 2 := by
    have h1 : (1 : ℝ) ≤ C ^ 2 := by nlinarith
    have h2 : L ^ 2 / C ^ 2 ≤ L ^ 2 := div_le_self (sq_nonneg L) h1
    linarith
  set z₁ : ℕ := Nat.floor (L / 16)
  have hz1_le : (z₁ : ℝ) ≤ L / 16 := Nat.floor_le (by positivity)
  have hz1_ge : L / 32 ≤ (z₁ : ℝ) := by
    have h1 := le_of_lt (Nat.sub_one_lt_floor (L / 16))
    linarith
  have hz1_2 : 2 ≤ z₁ := by
    have : (2 : ℝ) ≤ (z₁ : ℝ) := by linarith
    exact_mod_cast this
  have hz1_Z0 : Z₀ ≤ z₁ := by
    have : (Z₀ : ℝ) ≤ (z₁ : ℝ) := by linarith
    exact_mod_cast this
  have hz1_Z1 : Z₁ ≤ z₁ := by
    have : (Z₁ : ℝ) ≤ (z₁ : ℝ) := by linarith
    exact_mod_cast this
  have hlogL_ge1 : (1 : ℝ) ≤ Real.log L := by
    have he3 : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 1) he3
  have hlogL_pos : 0 < Real.log L := by linarith
  have hlogz1_ge : (1 / 2 : ℝ) * Real.log L ≤ Real.log (z₁ : ℝ) := by
    have hz1_sq : L ≤ (z₁ : ℝ) ^ 2 := by nlinarith
    have h1 : Real.log L ≤ Real.log ((z₁ : ℝ) ^ 2) := Real.log_le_log hLpos hz1_sq
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  set z₂ : ℕ := Nat.floor (L ^ 2)
  have hz2_le : (z₂ : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have hz2_ge : (1 / 2 : ℝ) * L ^ 2 ≤ (z₂ : ℝ) := by
    have h1 := le_of_lt (Nat.sub_one_lt_floor (L ^ 2))
    nlinarith
  have hz12 : z₁ ≤ z₂ := by
    have : (z₁ : ℝ) ≤ (z₂ : ℝ) := by nlinarith
    exact_mod_cast this
  have hz2_Z1 : Z₁ ≤ z₂ := le_trans hz1_Z1 hz12
  have hlogz2_ge1 : (1 : ℝ) ≤ Real.log (z₂ : ℝ) := by
    have h1 : Real.exp 1 ≤ (z₂ : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (z₂ : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
  set z₃ : ℕ := Nat.floor (Real.exp (L / 8))
  have hz3_le : (z₃ : ℝ) ≤ Real.exp (L / 8) := Nat.floor_le (Real.exp_pos _).le
  have hz3_ge : (1 / 2 : ℝ) * Real.exp (L / 8) ≤ (z₃ : ℝ) := by
    have h1 := le_of_lt (Nat.sub_one_lt_floor (Real.exp (L / 8)))
    have h2 : (2 : ℝ) ≤ Real.exp (L / 8) := by linarith [Real.add_one_le_exp (L / 8)]
    linarith
  have hz23 : z₂ ≤ z₃ := by
    have h1 := two_mul_sq_le_exp_div_8 hL_ge7
    have h2 : (z₂ : ℝ) ≤ (z₃ : ℝ) := by nlinarith
    exact_mod_cast h2
  have hz3_Z1 : Z₁ ≤ z₃ := le_trans hz2_Z1 hz23
  have hlogz3_ge1 : (1 : ℝ) ≤ Real.log (z₃ : ℝ) := by
    have h1 : (z₂ : ℝ) ≤ (z₃ : ℝ) := by exact_mod_cast hz23
    exact le_trans hlogz2_ge1 (Real.log_le_log (by nlinarith) h1)
  set z₄ : ℕ := Nat.sqrt (2 * X)
  have hz34 : z₃ ≤ z₄ := by
    rw [Nat.le_sqrt]
    have h1 : (z₃ : ℝ) * (z₃ : ℝ) ≤ Real.exp (L / 4) := by
      have h2 : Real.exp (L / 8) * Real.exp (L / 8) = Real.exp (L / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (L / 8)]
    have h2 : Real.exp (L / 4) ≤ 2 * (X : ℝ) := by
      have h3 : Real.exp (L / 4) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h3 : ((z₃ * z₃ : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  set u : ℝ := L / (64 * Real.log L)
  have hu_ge4 : (4 : ℝ) ≤ u := by
    dsimp only [u]
    rw [le_div_iff₀ (by positivity)]
    have := log_le_div_256 hL_ge7
    linarith
  set r : ℕ := Nat.floor u
  have hr_lo : u - 1 ≤ (r : ℝ) := le_of_lt (Nat.sub_one_lt_floor u)
  have hr_hi : (r : ℝ) ≤ u := Nat.floor_le (by positivity)
  have h2r_ge : u + 2 ≤ ((2 * r : ℕ) : ℝ) := by push_cast; linarith
  have h2r1_le_4u : ((2 * r + 1 : ℕ) : ℝ) ≤ 4 * u := by push_cast; linarith
  have h2r1_le_L : ((2 * r + 1 : ℕ) : ℝ) ≤ L := by
    have h1 : 4 * u = L / (16 * Real.log L) := by
      dsimp only [u]; field_simp [ne_of_gt hlogL_pos]; ring
    have h2 : L / (16 * Real.log L) ≤ L := div_le_self hLpos.le (by linarith)
    linarith
  set M₁ : Finset ℕ := (Finset.Ioc z₁ z₂).filter Nat.Prime
  set M₂ : Finset ℕ := (Finset.Ioc z₂ z₃).filter Nat.Prime
  set M₃ : Finset ℕ := (Finset.Ioc z₃ z₄).filter Nat.Prime
  have hM1_prime : ∀ p ∈ M₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hM1_disj : Disjoint (primesUpTo z₁) M₁ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  set g : ℕ → ℝ := fun p => ((badResModSq p A₀).card : ℝ) / (p : ℝ) ^ 2
  have hg1 : ∀ p ∈ M₁, g p ≤ 1 / 2 := by
    intro p hp
    have hpr : p.Prime := hM1_prime p hp
    have hp_gt : z₁ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hp_ge : L / 32 ≤ (p : ℝ) := by
      have : (z₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
      linarith
    have hp2_ge : (L / 32) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hp_ge 2
    have hcard : ((badResModSq p A₀).card : ℝ) ≤ L ^ 2 / C ^ 2 := by
      have h1 : ((badResModSq p A₀).card : ℝ) ≤ (A₀.card : ℝ) := by
        exact_mod_cast card_badResModSq_le p A₀ hpr.pos
      exact le_trans h1 hA0_card
    dsimp only [g]
    rw [div_le_iff₀ (by positivity)]
    have hC2 : (2048 : ℝ) ≤ C ^ 2 := by nlinarith
    have hdiv : L ^ 2 / C ^ 2 ≤ L ^ 2 / 2048 := div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num) hC2
    nlinarith
  have hmu_le : (∑ p ∈ M₁, g p) ≤ (1 / 6 : ℝ) * u := by
    have hsum1 : (∑ p ∈ M₁, g p) ≤ (A₀.card : ℝ) * ∑ p ∈ M₁, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hpr : p.Prime := hM1_prime p hp
      have hle : ((badResModSq p A₀).card : ℝ) ≤ (A₀.card : ℝ) := by
        exact_mod_cast card_badResModSq_le p A₀ hpr.pos
      dsimp only [g]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hle (by positivity)
    have htail1 := htail z₁ hz1_Z1 z₂ hz12
    have hdenom : (L / 32) * ((1 / 2 : ℝ) * Real.log L) ≤ (z₁ : ℝ) * Real.log (z₁ : ℝ) :=
      mul_le_mul hz1_ge hlogz1_ge (by positivity) (by positivity)
    have hdiv_le : C₁ / ((z₁ : ℝ) * Real.log (z₁ : ℝ)) ≤
        C₁ / ((L / 32) * ((1 / 2 : ℝ) * Real.log L)) :=
      div_le_div_of_nonneg_left hC₁.le (by positivity) hdenom
    have hnum_le : (A₀.card : ℝ) * (C₁ / ((z₁ : ℝ) * Real.log (z₁ : ℝ))) ≤
        (L ^ 2 / C ^ 2) * (C₁ / ((L / 32) * ((1 / 2 : ℝ) * Real.log L))) :=
      mul_le_mul hA0_card hdiv_le (by positivity) (by positivity)
    have hsimp : (L ^ 2 / C ^ 2) * (C₁ / ((L / 32) * ((1 / 2 : ℝ) * Real.log L))) =
        (4096 * C₁ / C ^ 2) * u := by
      dsimp only [u]
      field_simp [ne_of_gt hCpos, ne_of_gt hLpos, ne_of_gt hlogL_pos]
      ring
    have hcoef : 4096 * C₁ / C ^ 2 ≤ 1 / 6 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [hsimp] at hnum_le
    exact le_trans hsum1 (le_trans (mul_le_mul_of_nonneg_left htail1 (Nat.cast_nonneg _))
      (le_trans hnum_le (by nlinarith)))
  have hK : 6 * (∑ p ∈ M₁, g p) + 2 ≤ ((2 * r : ℕ) : ℝ) := by linarith
  set B : ℝ := L ^ 4
  have hB1 : (1 : ℝ) ≤ B := by dsimp only [B]; nlinarith
  have hBsum : (∑ p ∈ M₁, ((badResModSq p A₀).card : ℝ)) ≤ B := by
    have hcardM1 : (M₁.card : ℝ) ≤ L ^ 2 := by
      have h1 : M₁.card ≤ z₂ := by
        calc M₁.card ≤ (Finset.Ioc z₁ z₂).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = z₂ - z₁ := Nat.card_Ioc z₁ z₂
          _ ≤ z₂ := Nat.sub_le z₂ z₁
      exact le_trans (by exact_mod_cast h1) hz2_le
    calc ∑ p ∈ M₁, ((badResModSq p A₀).card : ℝ)
        ≤ ∑ _p ∈ M₁, L ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have h1 : ((badResModSq p A₀).card : ℝ) ≤ (A₀.card : ℝ) := by
            exact_mod_cast card_badResModSq_le p A₀ (hM1_prime p hp).pos
          exact le_trans h1 hA0_le_L2
      _ = (M₁.card : ℝ) * L ^ 2 := by simp
      _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hcardM1 (sq_nonneg L)
      _ = B := by dsimp only [B]; ring
  have hBpow : B ^ (2 * r + 1) ≤ Real.exp (L / 4) := by
    have hBeq : B ^ (2 * r + 1) = Real.exp (((4 * (2 * r + 1) : ℕ) : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hLpos]
      dsimp only [B]
      rw [← pow_mul]
    rw [hBeq]
    apply Real.exp_le_exp.mpr
    have h1 : ((4 * (2 * r + 1) : ℕ) : ℝ) ≤ 16 * u := by push_cast; linarith
    have h2 : 16 * u * Real.log L = L / 4 := by
      dsimp only [u]
      field_simp [ne_of_gt hlogL_pos]
      ring
    nlinarith
  have hBpow2r : B ^ (2 * r) ≤ Real.exp (L / 4) :=
    le_trans (pow_le_pow_right₀ hB1 (Nat.le_succ (2 * r))) hBpow
  have hQ_le : (primorialSq z₁ : ℝ) ≤ Real.exp (L / 4) := by
    refine le_trans (primorialSq_le_exp primeBounds_proved z₁) ?_
    apply Real.exp_le_exp.mpr
    linarith
  set δ : ℝ := safePoolDensity z₁ A
  set W : ℝ := ∏ p ∈ M₁, (1 - g p)
  have hδ_pos : 0 < δ := safePoolDensity_pos hAsq hz1_2
  have hδ_ge : (1 / 4 : ℝ) * Real.exp (-L / 64) ≤ δ := by
    have h1 := safePoolDensity_ge hAsq hz1_2
    have hpc : (primeCount z₁ : ℝ) ≤ (1 / 8 : ℝ) * (z₁ : ℝ) := hpi z₁ hz1_Z0
    have h2 : Real.exp (-L / 64) ≤ (1 / 3 : ℝ) ^ (primeCount z₁) := by
      calc Real.exp (-L / 64)
          ≤ Real.exp (-2 * (primeCount z₁ : ℝ)) := by
            apply Real.exp_le_exp.mpr
            linarith
        _ = (Real.exp (-2)) ^ (primeCount z₁) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 / 3 : ℝ) ^ (primeCount z₁) :=
            pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_two_le_one_third _
    nlinarith
  have hW_ge : Real.exp (-L / 64) ≤ W := by
    have h1 := prod_one_sub_ge_exp_neg_two_sum M₁ g (fun _ _ => by positivity) hg1
    have h2 : Real.exp (-L / 64) ≤ Real.exp (-2 * ∑ p ∈ M₁, g p) := by
      apply Real.exp_le_exp.mpr
      have hu_le : u ≤ L / 64 := by
        dsimp only [u]
        exact div_le_div_of_nonneg_left hLpos.le (by norm_num) (by linarith)
      linarith
    exact le_trans h2 h1
  have hW_pos : 0 < W := lt_of_lt_of_le (Real.exp_pos _) hW_ge
  have hXW_ge : (1 / 2 : ℝ) * Real.exp (63 * L / 64) ≤ (X : ℝ) * W := by
    have h1 : (1 / 2 : ℝ) * Real.exp L * Real.exp (-L / 64) ≤ (X : ℝ) * W :=
      mul_le_mul hX_ge hW_ge (Real.exp_pos _).le (by positivity)
    have h2 : Real.exp L * Real.exp (-L / 64) = Real.exp (63 * L / 64) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hδXW_ge : (1 / 8 : ℝ) * Real.exp (31 * L / 32) ≤ δ * (X : ℝ) * W := by
    have h1 : ((1 / 4 : ℝ) * Real.exp (-L / 64)) * ((1 / 2 : ℝ) * Real.exp (63 * L / 64)) ≤
        δ * ((X : ℝ) * W) :=
      mul_le_mul hδ_ge hXW_ge (by positivity) hδ_pos.le
    have h2 : Real.exp (-L / 64) * Real.exp (63 * L / 64) = Real.exp (31 * L / 32) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  have hband1 := brun_band1_lower (z₁ := z₁) (X := X) (r := r) (A := A) (A₀ := A₀) (M₁ := M₁)
    hz1_2 hM1_prime hM1_disj hg1 hK hB1 hBsum
  have hE1_le : δ * (primorialSq z₁ : ℝ) * ((2 * r : ℕ) : ℝ) * B ^ (2 * r) ≤
      (1 / 16 : ℝ) * (δ * (X : ℝ) * W) := by
    have h2r_L : ((2 * r : ℕ) : ℝ) ≤ L := by push_cast at h2r1_le_L ⊢; linarith
    have hL_le : L ≤ Real.exp (L / 16) := by
      have h1 := cube_le_exp_div_16 hL_ge7
      have h2 : L ≤ L ^ 3 := by nlinarith
      linarith
    have hprod : (primorialSq z₁ : ℝ) * ((2 * r : ℕ) : ℝ) * B ^ (2 * r) ≤ Real.exp (9 * L / 16) := by
      have h1 : (primorialSq z₁ : ℝ) * ((2 * r : ℕ) : ℝ) ≤ Real.exp (L / 4) * Real.exp (L / 16) :=
        mul_le_mul hQ_le (le_trans h2r_L hL_le) (Nat.cast_nonneg _) (Real.exp_pos _).le
      have h2 : (primorialSq z₁ : ℝ) * ((2 * r : ℕ) : ℝ) * B ^ (2 * r) ≤
          Real.exp (L / 4) * Real.exp (L / 16) * Real.exp (L / 4) :=
        mul_le_mul h1 hBpow2r (by positivity) (by positivity)
      have h3 : Real.exp (L / 4) * Real.exp (L / 16) * Real.exp (L / 4) = Real.exp (9 * L / 16) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    have hgap : (32 : ℝ) * Real.exp (9 * L / 16) ≤ Real.exp (63 * L / 64) := by
      have h1 : (32 : ℝ) ≤ Real.exp (27 * L / 64) := by linarith [Real.add_one_le_exp (27 * L / 64)]
      have h2 : Real.exp (27 * L / 64) * Real.exp (9 * L / 16) = Real.exp (63 * L / 64) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (9 * L / 16)]
    have h4 : (primorialSq z₁ : ℝ) * ((2 * r : ℕ) : ℝ) * B ^ (2 * r) ≤ (1 / 16 : ℝ) * ((X : ℝ) * W) := by
      linarith
    nlinarith
  have hband2 : (∑ q ∈ M₂, ((((smallSafePool z₁ X A).filter (fun x => BadPrime q A₀ x)).filter
      (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℝ)) ≤
      (5 / 16 : ℝ) * (δ * (X : ℝ) * W) := by
    have hsum_le : (∑ q ∈ M₂, ((((smallSafePool z₁ X A).filter (fun x => BadPrime q A₀ x)).filter
        (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℝ)) ≤
        (∑ q ∈ M₂, (5 / 4 : ℝ) * δ * (X : ℝ) * W * g q) +
        (∑ q ∈ M₂, δ * (primorialSq z₁ : ℝ) * ((badResModSq q A₀).card : ℝ) *
          ((2 * r + 1 : ℕ) : ℝ) * B ^ (2 * r + 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q hq
      have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
      have hq_gt : z₂ < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hq_nz1 : q ∉ primesUpTo z₁ := by
        intro hm; have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega
      have hq_nM1 : q ∉ M₁ := by
        intro hm; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2; omega
      exact brun_band2_upper_single hz1_2 hq_pr hq_nz1 hq_nM1 hM1_prime hM1_disj hg1 hK hB1 hBsum
    have hM2_main : (∑ q ∈ M₂, (5 / 4 : ℝ) * δ * (X : ℝ) * W * g q) ≤ (1 / 4 : ℝ) * (δ * (X : ℝ) * W) := by
      rw [← Finset.mul_sum]
      have hsum_g : (∑ q ∈ M₂, g q) ≤ (A₀.card : ℝ) * ∑ q ∈ M₂, (1 : ℝ) / (q : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro q hq
        have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
        have hle : ((badResModSq q A₀).card : ℝ) ≤ (A₀.card : ℝ) := by
          exact_mod_cast card_badResModSq_le q A₀ hq_pr.pos
        dsimp only [g]; rw [mul_one_div]
        exact div_le_div_of_nonneg_right hle (by positivity)
      have htail2 := htail z₂ hz2_Z1 z₃ hz23
      have hdiv2 : C₁ / ((z₂ : ℝ) * Real.log (z₂ : ℝ)) ≤ C₁ / ((1 / 2 : ℝ) * L ^ 2) := by
        apply div_le_div_of_nonneg_left hC₁.le (by positivity)
        nlinarith
      have hprod2 : (A₀.card : ℝ) * (C₁ / ((1 / 2 : ℝ) * L ^ 2)) ≤ 1 / 5 := by
        have h1 : (A₀.card : ℝ) * (C₁ / ((1 / 2 : ℝ) * L ^ 2)) ≤ (L ^ 2 / C ^ 2) * (C₁ / ((1 / 2 : ℝ) * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hA0_card (by positivity)
        have h2 : (L ^ 2 / C ^ 2) * (C₁ / ((1 / 2 : ℝ) * L ^ 2)) = 2 * C₁ / C ^ 2 := by
          field_simp [ne_of_gt hCpos, ne_of_gt hLpos]
        have h3 : 2 * C₁ / C ^ 2 ≤ 1 / 5 := by rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith
      have hg_le : (∑ q ∈ M₂, g q) ≤ 1 / 5 := by
        exact le_trans hsum_g (le_trans (mul_le_mul_of_nonneg_left (le_trans htail2 hdiv2) (Nat.cast_nonneg _)) hprod2)
      have hpos_coef : 0 ≤ δ * (X : ℝ) * W := by positivity
      nlinarith
    have hM2_err : (∑ q ∈ M₂, δ * (primorialSq z₁ : ℝ) * ((badResModSq q A₀).card : ℝ) *
        ((2 * r + 1 : ℕ) : ℝ) * B ^ (2 * r + 1)) ≤ (1 / 16 : ℝ) * (δ * (X : ℝ) * W) := by
      have hcardM2 : (M₂.card : ℝ) ≤ Real.exp (L / 8) := by
        have h1 : M₂.card ≤ z₃ := by
          calc M₂.card ≤ (Finset.Ioc z₂ z₃).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = z₃ - z₂ := Nat.card_Ioc z₂ z₃
            _ ≤ z₃ := Nat.sub_le z₃ z₂
        exact le_trans (by exact_mod_cast h1) hz3_le
      have hterm_le : ∀ q ∈ M₂, δ * (primorialSq z₁ : ℝ) * ((badResModSq q A₀).card : ℝ) *
          ((2 * r + 1 : ℕ) : ℝ) * B ^ (2 * r + 1) ≤
          δ * Real.exp (L / 4) * L ^ 2 * L * Real.exp (L / 4) := by
        intro q hq
        have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
        have hb_le : ((badResModSq q A₀).card : ℝ) ≤ L ^ 2 := by
          have h1 : ((badResModSq q A₀).card : ℝ) ≤ (A₀.card : ℝ) := by
            exact_mod_cast card_badResModSq_le q A₀ hq_pr.pos
          exact le_trans h1 hA0_le_L2
        have h1 : δ * (primorialSq z₁ : ℝ) ≤ δ * Real.exp (L / 4) :=
          mul_le_mul_of_nonneg_left hQ_le hδ_pos.le
        have h2 : δ * (primorialSq z₁ : ℝ) * ((badResModSq q A₀).card : ℝ) ≤
            δ * Real.exp (L / 4) * L ^ 2 :=
          mul_le_mul h1 hb_le (Nat.cast_nonneg _) (by positivity)
        have h3 : δ * (primorialSq z₁ : ℝ) * ((badResModSq q A₀).card : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ≤
            δ * Real.exp (L / 4) * L ^ 2 * L :=
          mul_le_mul h2 h2r1_le_L (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul h3 hBpow (by positivity) (by positivity)
      have hsum2 : (∑ q ∈ M₂, δ * (primorialSq z₁ : ℝ) * ((badResModSq q A₀).card : ℝ) *
          ((2 * r + 1 : ℕ) : ℝ) * B ^ (2 * r + 1)) ≤
          Real.exp (L / 8) * (δ * Real.exp (L / 4) * L ^ 2 * L * Real.exp (L / 4)) := by
        calc _ ≤ ∑ _q ∈ M₂, (δ * Real.exp (L / 4) * L ^ 2 * L * Real.exp (L / 4)) :=
              Finset.sum_le_sum hterm_le
          _ = (M₂.card : ℝ) * (δ * Real.exp (L / 4) * L ^ 2 * L * Real.exp (L / 4)) := by simp
          _ ≤ Real.exp (L / 8) * (δ * Real.exp (L / 4) * L ^ 2 * L * Real.exp (L / 4)) :=
              mul_le_mul_of_nonneg_right hcardM2 (by positivity)
      have hcube : L ^ 2 * L ≤ Real.exp (L / 16) := by
        simpa [pow_succ, pow_two] using cube_le_exp_div_16 hL_ge7
      have hexp_eq : Real.exp (L / 8) * Real.exp (L / 4) * Real.exp (L / 16) * Real.exp (L / 4) =
          Real.exp (11 * L / 16) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hgap : (32 : ℝ) * Real.exp (11 * L / 16) ≤ Real.exp (63 * L / 64) := by
        have h1 : (32 : ℝ) ≤ Real.exp (19 * L / 64) := by linarith [Real.add_one_le_exp (19 * L / 64)]
        have h2 : Real.exp (19 * L / 64) * Real.exp (11 * L / 16) = Real.exp (63 * L / 64) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (11 * L / 16)]
      have hcomb : Real.exp (L / 8) * (δ * Real.exp (L / 4) * L ^ 2 * L * Real.exp (L / 4)) ≤
          δ * Real.exp (11 * L / 16) := by
        have hmul : Real.exp (L / 8) * (δ * Real.exp (L / 4) * (L ^ 2 * L) * Real.exp (L / 4)) ≤
            Real.exp (L / 8) * (δ * Real.exp (L / 4) * Real.exp (L / 16) * Real.exp (L / 4)) := by
          have hnonneg : 0 ≤ Real.exp (L / 8) * (δ * Real.exp (L / 4)) * Real.exp (L / 4) := by positivity
          nlinarith
        have hre : Real.exp (L / 8) * (δ * Real.exp (L / 4) * Real.exp (L / 16) * Real.exp (L / 4)) =
            δ * Real.exp (11 * L / 16) := by rw [← hexp_eq]; ring
        linarith
      nlinarith
    linarith
  have hT3_le : (∑ q ∈ M₃, ∑ a ∈ A₀, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)) ≤
      (1 / 16 : ℝ) * (δ * (X : ℝ) * W) := by
    have hinner : ∀ q ∈ M₃, (∑ a ∈ A₀, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)) ≤
        (A₀.card : ℝ) * (3 * (X : ℝ) / (q : ℝ) ^ 2) := by
      intro q hq
      have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
      have hq_le4 : q ≤ z₄ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hq2_le : q ^ 2 ≤ 2 * X := by
        have h1 : q * q ≤ z₄ * z₄ := Nat.mul_le_mul hq_le4 hq_le4
        have h2 : z₄ * z₄ ≤ 2 * X := Nat.sqrt_le (2 * X)
        simpa [sq] using le_trans h1 h2
      have hq2_real : (q : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by exact_mod_cast hq2_le
      have hterm : ∀ a ∈ A₀, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ) ≤
          3 * (X : ℝ) / (q : ℝ) ^ 2 := by
        intro a _
        have h1 : ((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card ≤ X / q ^ 2 + 1 :=
          card_filter_dvd_add_le a X (q ^ 2) (pow_pos hq_pr.pos 2)
        have h2 : (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ) ≤
            ((X / q ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have hdiv : ((X / q ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (q : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self X (q ^ 2)
        have hone : (1 : ℝ) ≤ 2 * (X : ℝ) / (q : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hadd : (X : ℝ) / (q : ℝ) ^ 2 + 2 * (X : ℝ) / (q : ℝ) ^ 2 = 3 * (X : ℝ) / (q : ℝ) ^ 2 := by ring
        linarith
      calc ∑ a ∈ A₀, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)
          ≤ ∑ _a ∈ A₀, (3 * (X : ℝ) / (q : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = (A₀.card : ℝ) * (3 * (X : ℝ) / (q : ℝ) ^ 2) := by simp
    have hsum3 : (∑ q ∈ M₃, ∑ a ∈ A₀, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)) ≤
        (A₀.card : ℝ) * (3 * (X : ℝ)) * ∑ q ∈ M₃, (1 : ℝ) / (q : ℝ) ^ 2 := by
      calc _ ≤ ∑ q ∈ M₃, (A₀.card : ℝ) * (3 * (X : ℝ) / (q : ℝ) ^ 2) := Finset.sum_le_sum hinner
        _ = (A₀.card : ℝ) * (3 * (X : ℝ)) * ∑ q ∈ M₃, (1 : ℝ) / (q : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
    have htail3 := htail z₃ hz3_Z1 z₄ hz34
    have hdiv3 : C₁ / ((z₃ : ℝ) * Real.log (z₃ : ℝ)) ≤ 2 * C₁ / Real.exp (L / 8) := by
      have hdenom : (1 / 2 : ℝ) * Real.exp (L / 8) ≤ (z₃ : ℝ) * Real.log (z₃ : ℝ) := by
        have h1 := mul_le_mul hz3_ge hlogz3_ge1 (by norm_num) (by positivity)
        linarith
      calc C₁ / ((z₃ : ℝ) * Real.log (z₃ : ℝ))
          ≤ C₁ / ((1 / 2 : ℝ) * Real.exp (L / 8)) := div_le_div_of_nonneg_left hC₁.le (by positivity) hdenom
        _ = 2 * C₁ / Real.exp (L / 8) := by ring
    have h3_bound : (A₀.card : ℝ) * (3 * (X : ℝ)) * (2 * C₁ / Real.exp (L / 8)) ≤
        6 * C₁ * L ^ 2 * Real.exp (7 * L / 8) := by
      have h1 : (A₀.card : ℝ) * (3 * (X : ℝ)) ≤ L ^ 2 * (3 * Real.exp L) :=
        mul_le_mul hA0_le_L2 (by linarith) (by positivity) (sq_nonneg L)
      have h2 : (A₀.card : ℝ) * (3 * (X : ℝ)) * (2 * C₁ / Real.exp (L / 8)) ≤
          (L ^ 2 * (3 * Real.exp L)) * (2 * C₁ / Real.exp (L / 8)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (L ^ 2 * (3 * Real.exp L)) * (2 * C₁ / Real.exp (L / 8)) =
          6 * C₁ * L ^ 2 * Real.exp (7 * L / 8) := by
        have hdiv_exp : Real.exp L / Real.exp (L / 8) = Real.exp (7 * L / 8) := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [← hdiv_exp]; ring
      linarith
    have hgap3 : (128 : ℝ) * (6 * C₁ * L ^ 2) * Real.exp (7 * L / 8) ≤ Real.exp (31 * L / 32) := by
      have hL_c : 8000 * (768 * C₁) ≤ L := by linarith
      have h1 := sq_mul_le_exp_3_32 (c := 768 * C₁) (by positivity) hLpos hL_c
      have h2 : Real.exp (3 * L / 32) * Real.exp (7 * L / 8) = Real.exp (31 * L / 32) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : (128 : ℝ) * (6 * C₁ * L ^ 2) = (768 * C₁) * L ^ 2 := by ring
      rw [h3]
      nlinarith [Real.exp_pos (7 * L / 8)]
    have hfin3 : (A₀.card : ℝ) * (3 * (X : ℝ)) * ∑ q ∈ M₃, (1 : ℝ) / (q : ℝ) ^ 2 ≤
        6 * C₁ * L ^ 2 * Real.exp (7 * L / 8) :=
      le_trans (mul_le_mul_of_nonneg_left (le_trans htail3 hdiv3) (by positivity)) h3_bound
    linarith
  have hA_le : (A.card : ℝ) ≤ (1 / 16 : ℝ) * (δ * (X : ℝ) * W) := by
    have h1 : (A.card : ℝ) ≤ L ^ 2 := by
      have hsub : A ⊆ A₀ := Finset.subset_insert 0 A
      have hle : (A.card : ℝ) ≤ (A₀.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      exact le_trans hle hA0_le_L2
    have h2 : (128 : ℝ) * L ^ 2 ≤ Real.exp (3 * L / 32) :=
      sq_mul_le_exp_3_32 (c := 128) (by norm_num) hLpos (by linarith)
    have h3 : Real.exp (3 * L / 32) ≤ Real.exp (31 * L / 32) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hunion_nat := card_band1_le_good_add_bad (z₁ := z₁) (X := X) (A := A) (A₀ := A₀)
    (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
  have hunion : (((smallSafePool z₁ X A).filter (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℝ) ≤
      (((smallSafePool z₁ X A).filter
        (fun x => (∀ p ∈ M₁ ∪ M₂ ∪ M₃, ¬ BadPrime p A₀ x) ∧ x ∉ A)).card : ℝ) +
      (∑ q ∈ M₂, ((((smallSafePool z₁ X A).filter (fun x => BadPrime q A₀ x)).filter
        (fun x => ∀ p ∈ M₁, ¬ BadPrime p A₀ x)).card : ℝ)) +
      (∑ q ∈ M₃, ∑ a ∈ A₀, (((Finset.Icc 1 X).filter (fun x => q ^ 2 ∣ a + x)).card : ℝ)) +
      (A.card : ℝ) := by
    exact_mod_cast hunion_nat
  have hgood_pos : (0 : ℝ) < (((smallSafePool z₁ X A).filter
      (fun x => (∀ p ∈ M₁ ∪ M₂ ∪ M₃, ¬ BadPrime p A₀ x) ∧ x ∉ A)).card : ℝ) := by
    have hpos_main : 0 < δ * (X : ℝ) * W := by positivity
    linarith
  have hgood_card_pos : 0 < ((smallSafePool z₁ X A).filter
      (fun x => (∀ p ∈ M₁ ∪ M₂ ∪ M₃, ¬ BadPrime p A₀ x) ∧ x ∉ A)).card := by
    exact_mod_cast hgood_pos
  rcases Finset.card_pos.mp hgood_card_pos with ⟨x, hx⟩
  have hx1 := Finset.mem_filter.mp hx
  have hvalid_x := mem_good_implies_valid hAsq hA4 hAX hz1_2 hz12 hz23 hz34 hx1.1 hx1.2.2 hx1.2.1
  refine ⟨x, hvalid_x.1, hvalid_x.2.1, ?_, hvalid_x.2.2.2⟩
  have hx_real : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hvalid_x.2.2.1
  exact le_trans hx_real hX_le

/--
Main unconditional theorem for Erdős Problem #1103:
There exists an infinite injective sequence f : ℕ → ℕ with squarefree pairwise sums
(including diagonal sums 2 * f(i)) such that f(j) ≤ exp(C √j) and |f(ℕ) ∩ [0, N]| ≥ c (log N)².
-/
theorem erdos_1103_unconditional :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ HasSquarefreeSumsSeq f ∧
      SubExpSqrtGrowth f ∧ AsymptoticLogSq f := by
  rcases stepExists_proved with ⟨C, hC, hstep⟩
  exact exists_infinite_logSq_of_step hC hstep

end Erdos1103
