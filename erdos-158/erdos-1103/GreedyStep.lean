import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Erdos1103.Defs
import Erdos1103.SmallPrimes
import Erdos1103.BrunSieve
import Erdos1103.AnalyticBounds

namespace Erdos1103

/-- Safe candidate pool inside [1, X]: x ≡ 1 (mod 4) and x mod p² avoids {0} ∪ (-A) for odd p ≤ z₁. -/
def smallSafePool (z₁ X : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun x =>
    x % 4 = 1 ∧ ∀ p ∈ primesUpTo z₁, p ≠ 2 → x % p ^ 2 ∈ allowedResModSq p A)

/-- For x ≡ 1 (mod 4) and a ≡ 1 (mod 4), 4 never divides a + x. -/
lemma not_badPrime_two_of_mod_four {A : Finset ℕ} {x : ℕ}
    (hA4 : ∀ a ∈ A, a % 4 = 1) (hx4 : x % 4 = 1) :
    ¬ BadPrime 2 A x := by
  rintro ⟨a, ha, hdvd⟩
  have ha4 := hA4 a ha
  have hmod : (a + x) % 4 = 0 := by
    have : 2 ^ 2 = 4 := by norm_num
    rw [this] at hdvd
    exact Nat.mod_eq_zero_of_dvd hdvd
  omega

/-- Every x in smallSafePool avoids BadPrime p A x for every prime p ≤ z₁. -/
theorem not_badPrime_of_mem_smallSafePool {z₁ X x p : ℕ} {A : Finset ℕ}
    (hA4 : ∀ a ∈ A, a % 4 = 1)
    (hx : x ∈ smallSafePool z₁ X A)
    (hp : p ∈ primesUpTo z₁) :
    ¬ BadPrime p A x := by
  have hx' := (Finset.mem_filter.mp hx).2
  by_cases h2 : p = 2
  · subst h2
    exact not_badPrime_two_of_mod_four hA4 hx'.1
  · have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    exact not_badPrime_of_mem_allowedResModSq hpr (hx'.2 p hp h2)

/-- Every x in smallSafePool has x + x not divisible by p² for every prime p ≤ z₁. -/
theorem not_dvd_sq_double_of_mem_smallSafePool {z₁ X x p : ℕ} {A : Finset ℕ}
    (hx : x ∈ smallSafePool z₁ X A)
    (hp : p ∈ primesUpTo z₁) :
    ¬ p ^ 2 ∣ x + x := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  by_cases h2 : p = 2
  · subst h2
    intro hdvd
    have : 2 ^ 2 = 4 := by norm_num
    rw [this] at hdvd
    have hmod : (x + x) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  · intro hdvd
    have hmem := hx'.2 p hp h2
    simp only [allowedResModSq, Finset.mem_filter, Finset.mem_Ico] at hmem
    have hpos : 0 < x % p ^ 2 := hmem.1.1
    have hlt : x % p ^ 2 < p ^ 2 := hmem.1.2
    have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left h2
    have hcop : Nat.Coprime (p ^ 2) 2 := by
      apply Nat.Coprime.pow_left
      exact hpr.coprime_iff_not_dvd.mpr (by omega)
    have h2x : p ^ 2 ∣ 2 * x := by simpa [two_mul] using hdvd
    have hx_dvd : p ^ 2 ∣ x := hcop.dvd_of_dvd_mul_left h2x
    have : x % p ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hx_dvd
    omega

/-- A positive integer n is squarefree iff no prime p with p² ≤ n has p² ∣ n. -/
theorem squarefree_iff_no_prime_sq_dvd {n : ℕ} (hn : n ≠ 0) :
    Squarefree n ↔ ∀ p : ℕ, p.Prime → p ^ 2 ≤ n → ¬ p ^ 2 ∣ n := by
  constructor
  · intro hsq p hp _ hdvd
    rw [sq] at hdvd
    exact hp.not_isUnit (hsq p hdvd)
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hdvd' : p ^ 2 ∣ n := by simpa [sq] using hdvd
    have hle : p ^ 2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd'
    exact h p hp hle hdvd'

/--
Brun's pure lower bound averaged over a finite candidate pool P and prime set M:
∑_{S ⊆ M, |S| < 2r} (-1)^|S| * |{x ∈ P : ∀ p ∈ S, BadPrime p A x}|
  ≤ |{x ∈ P : ∀ p ∈ M, ¬ BadPrime p A x}|.
-/
theorem brun_avg_lower (P M : Finset ℕ) (A : Finset ℕ) (r : ℕ)
    [∀ p x, Decidable (BadPrime p A x)] :
    (∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r),
        (-1 : ℤ) ^ S.card * ((P.filter (fun x => ∀ p ∈ S, BadPrime p A x)).card : ℤ))
      ≤ ((P.filter (fun x => ∀ p ∈ M, ¬ BadPrime p A x)).card : ℤ) := by
  have hL :
      (∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r),
          (-1 : ℤ) ^ S.card * ((P.filter (fun x => ∀ p ∈ S, BadPrime p A x)).card : ℤ))
        = ∑ x ∈ P,
            ∑ S ∈ (M.filter (fun p => BadPrime p A x)).powerset.filter (fun S => S.card < 2 * r),
              (-1 : ℤ) ^ S.card := by
    calc (∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r),
            (-1 : ℤ) ^ S.card * ((P.filter (fun x => ∀ p ∈ S, BadPrime p A x)).card : ℤ))
        = ∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r),
            ∑ x ∈ P, if (∀ p ∈ S, BadPrime p A x) then (-1 : ℤ) ^ S.card else 0 := by
          apply Finset.sum_congr rfl
          intro S _
          simp [Finset.sum_ite, Finset.filter_card_eq]
      _ = ∑ x ∈ P,
            ∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r),
              if (∀ p ∈ S, BadPrime p A x) then (-1 : ℤ) ^ S.card else 0 :=
          Finset.sum_comm
      _ = ∑ x ∈ P,
            ∑ S ∈ (M.filter (fun p => BadPrime p A x)).powerset.filter (fun S => S.card < 2 * r),
              (-1 : ℤ) ^ S.card := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.sum_filter]
          congr 1
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hsub, hlt⟩, hall⟩
            exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp, hall p hp⟩, hlt⟩
          · rintro ⟨hsub, hlt⟩
            exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hlt⟩,
                   fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
  rw [hL]
  have hR :
      ((P.filter (fun x => ∀ p ∈ M, ¬ BadPrime p A x)).card : ℤ) =
        ∑ x ∈ P, if M.filter (fun p => BadPrime p A x) = ∅ then (1 : ℤ) else 0 := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, mul_zero, add_zero]
    congr 2
    ext x
    simp [Finset.filter_eq_empty_iff]
  rw [hR]
  exact Finset.sum_le_sum fun x _ => brun_finset_lower (M.filter (fun p => BadPrime p A x)) r

/--
Brun's pure upper bound averaged over a finite candidate pool P and prime set M:
|{x ∈ P : ∀ p ∈ M, ¬ BadPrime p A x}|
  ≤ ∑_{S ⊆ M, |S| < 2r + 1} (-1)^|S| * |{x ∈ P : ∀ p ∈ S, BadPrime p A x}|.
-/
theorem brun_avg_upper (P M : Finset ℕ) (A : Finset ℕ) (r : ℕ)
    [∀ p x, Decidable (BadPrime p A x)] :
    ((P.filter (fun x => ∀ p ∈ M, ¬ BadPrime p A x)).card : ℤ)
      ≤ ∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r + 1),
          (-1 : ℤ) ^ S.card * ((P.filter (fun x => ∀ p ∈ S, BadPrime p A x)).card : ℤ) := by
  have hR :
      (∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r + 1),
          (-1 : ℤ) ^ S.card * ((P.filter (fun x => ∀ p ∈ S, BadPrime p A x)).card : ℤ))
        = ∑ x ∈ P,
            ∑ S ∈ (M.filter (fun p => BadPrime p A x)).powerset.filter (fun S => S.card < 2 * r + 1),
              (-1 : ℤ) ^ S.card := by
    calc (∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r + 1),
            (-1 : ℤ) ^ S.card * ((P.filter (fun x => ∀ p ∈ S, BadPrime p A x)).card : ℤ))
        = ∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r + 1),
            ∑ x ∈ P, if (∀ p ∈ S, BadPrime p A x) then (-1 : ℤ) ^ S.card else 0 := by
          apply Finset.sum_congr rfl
          intro S _
          simp [Finset.sum_ite, Finset.filter_card_eq]
      _ = ∑ x ∈ P,
            ∑ S ∈ M.powerset.filter (fun S => S.card < 2 * r + 1),
              if (∀ p ∈ S, BadPrime p A x) then (-1 : ℤ) ^ S.card else 0 :=
          Finset.sum_comm
      _ = ∑ x ∈ P,
            ∑ S ∈ (M.filter (fun p => BadPrime p A x)).powerset.filter (fun S => S.card < 2 * r + 1),
              (-1 : ℤ) ^ S.card := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.sum_filter]
          congr 1
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hsub, hlt⟩, hall⟩
            exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp, hall p hp⟩, hlt⟩
          · rintro ⟨hsub, hlt⟩
            exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hlt⟩,
                   fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
  rw [hR]
  have hL :
      ((P.filter (fun x => ∀ p ∈ M, ¬ BadPrime p A x)).card : ℤ) =
        ∑ x ∈ P, if M.filter (fun p => BadPrime p A x) = ∅ then (1 : ℤ) else 0 := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, mul_zero, add_zero]
    congr 2
    ext x
    simp [Finset.filter_eq_empty_iff]
  rw [hL]
  exact Finset.sum_le_sum fun x _ => brun_finset_upper (M.filter (fun p => BadPrime p A x)) r

/-- Elementary tail bound: at most X / q + 1 integers x ∈ [1, X] satisfy q ∣ a + x. -/
theorem card_filter_dvd_add_le (a X q : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 X).filter (fun x => q ∣ a + x)).card ≤ X / q + 1 := by
  set F := (Finset.Icc 1 X).filter (fun x => q ∣ a + x)
  have hinj : Set.InjOn (fun x => (a + x) / q) (F : Set ℕ) := by
    intro x hx y hy hxy
    have hdx : q ∣ a + x := (Finset.mem_filter.mp (by exact_mod_cast hx)).2
    have hdy : q ∣ a + y := (Finset.mem_filter.mp (by exact_mod_cast hy)).2
    have hmx : (a + x) % q = 0 := Nat.mod_eq_zero_of_dvd hdx
    have hmy : (a + y) % q = 0 := Nat.mod_eq_zero_of_dvd hdy
    have := Nat.div_add_mod (a + x) q
    have := Nat.div_add_mod (a + y) q
    omega
  have hsub : F.image (fun x => (a + x) / q) ⊆ Finset.Ioc (a / q) (a / q + (X / q + 1)) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_filter.mp hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx'.1).1
    have hxX : x ≤ X := (Finset.mem_Icc.mp hx'.1).2
    have hdx : q ∣ a + x := hx'.2
    rw [Finset.mem_Ioc]
    constructor
    · by_contra hle
      push_neg at hle
      have h1 : (a + x) / q * q = a + x := Nat.div_mul_cancel hdx
      have h2 : a / q * q ≤ a := Nat.div_mul_le_self a q
      have h3 : (a + x) / q * q ≤ a / q * q := Nat.mul_le_mul_right q hle
      omega
    · have h1 : (a + x) / q * q = a + x := Nat.div_mul_cancel hdx
      have h2 : a < (a / q + 1) * q := by
        have := Nat.div_add_mod a q
        have := Nat.mod_lt a hq
        nlinarith
      have h3 : X < (X / q + 1) * q := by
        have := Nat.div_add_mod X q
        have := Nat.mod_lt X hq
        nlinarith
      have h4 : (a + x) / q * q < (a / q + (X / q + 1) + 1) * q := by
        nlinarith
      exact Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_right h4 (Nat.zero_le q))
  calc F.card
      = (F.image (fun x => (a + x) / q)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ioc (a / q) (a / q + (X / q + 1))).card := Finset.card_le_card hsub
    _ = X / q + 1 := by simp [Nat.card_Ioc]

end Erdos1103
