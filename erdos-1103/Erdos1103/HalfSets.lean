import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Erdos1103

/-- Number of complementary pairs in (Z / p^2 Z) \ {0}: (p^2 - 1) / 2. -/
def halfCount (p : ℕ) : ℕ := (p ^ 2 - 1) / 2

/-- A complement-free half-set choice mod p^2 encoded as one Bool per complementary pair. -/
abbrev HalfChoice (p : ℕ) := Fin (halfCount p) → Bool

/-- Product configuration space over a finite set of primes B. -/
abbrev Config (B : Finset ℕ) := (p : B) → HalfChoice p.1

lemma two_mul_halfCount_add_one {p : ℕ} (hp : p.Prime) (hne2 : p ≠ 2) :
    2 * halfCount p + 1 = p ^ 2 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hne2
  have hsq : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hodd]
  unfold halfCount
  omega

lemma halfCount_pos {p : ℕ} (hp : p.Prime) (hne2 : p ≠ 2) : 0 < halfCount p := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have h9 : 9 ≤ p ^ 2 := by nlinarith
  unfold halfCount
  omega

/-- Membership of x mod p^2 in the complement-free half-set determined by c. -/
def inHalfSet (p : ℕ) (c : HalfChoice p) (x : ℕ) : Bool :=
  let r := x % p ^ 2
  if h1 : 1 ≤ r ∧ r ≤ halfCount p then
    c ⟨r - 1, by omega⟩
  else if h2 : halfCount p < r ∧ r < p ^ 2 ∧ p ^ 2 - r ≤ halfCount p then
    !(c ⟨p ^ 2 - r - 1, by omega⟩)
  else
    false

/-- Pair representative min(x % p^2, p^2 - x % p^2) in [1, halfCount p] for x % p^2 != 0. -/
def pairRep (p x : ℕ) : ℕ := min (x % p ^ 2) (p ^ 2 - x % p ^ 2)

/-- Sign +1 if x % p^2 <= halfCount p, else -1. -/
def pairSign (p x : ℕ) : ℝ := if x % p ^ 2 ≤ halfCount p then 1 else -1

/-- Signed residue u (true) or p^2 - u (false). -/
def signedRes (p u : ℕ) (b : Bool) : ℕ := if b then u else p ^ 2 - u

/-- Zero-mean Rademacher character on nonzero residues mod p^2. -/
def chi (p : ℕ) (c : HalfChoice p) (x : ℕ) : ℝ :=
  if x % p ^ 2 = 0 then 0
  else if inHalfSet p c x then 1 else -1

lemma inHalfSet_mod (p : ℕ) (c : HalfChoice p) (x : ℕ) :
    inHalfSet p c (x % p ^ 2) = inHalfSet p c x := by
  unfold inHalfSet
  simp [Nat.mod_mod]

lemma inHalfSet_zero_eq_false {p : ℕ} {c : HalfChoice p} {x : ℕ} (hx : x % p ^ 2 = 0) :
    inHalfSet p c x = false := by
  unfold inHalfSet
  simp [hx]

lemma not_dvd_sq_add_of_inHalfSet {p x y : ℕ} {c : HalfChoice p}
    (hp : p.Prime) (hne2 : p ≠ 2)
    (hx : inHalfSet p c x = true) (hy : inHalfSet p c y = true) :
    ¬ p ^ 2 ∣ x + y := by
  have h2m := two_mul_halfCount_add_one hp hne2
  have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
  have hxr_ne : x % p ^ 2 ≠ 0 := by
    intro h0; rw [inHalfSet_zero_eq_false h0] at hx; simp at hx
  have hyr_ne : y % p ^ 2 ≠ 0 := by
    intro h0; rw [inHalfSet_zero_eq_false h0] at hy; simp at hy
  have hxr_lt : x % p ^ 2 < p ^ 2 := Nat.mod_lt x hp2
  have hyr_lt : y % p ^ 2 < p ^ 2 := Nat.mod_lt y hp2
  intro hdvd
  have hmod : (x % p ^ 2 + y % p ^ 2) % p ^ 2 = 0 := by
    rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdvd
  have hsum : x % p ^ 2 + y % p ^ 2 = p ^ 2 := by
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    omega
  unfold inHalfSet at hx hy
  by_cases h1 : x % p ^ 2 ≤ halfCount p
  · have hx1 : 1 ≤ x % p ^ 2 ∧ x % p ^ 2 ≤ halfCount p := ⟨by omega, h1⟩
    have hy1 : ¬ (1 ≤ y % p ^ 2 ∧ y % p ^ 2 ≤ halfCount p) := by omega
    have hy2 : halfCount p < y % p ^ 2 ∧ y % p ^ 2 < p ^ 2 ∧ p ^ 2 - y % p ^ 2 ≤ halfCount p := by omega
    rw [dif_pos hx1] at hx
    rw [dif_neg hy1, dif_pos hy2] at hy
    have heq : (⟨p ^ 2 - y % p ^ 2 - 1, by omega⟩ : Fin (halfCount p)) = ⟨x % p ^ 2 - 1, by omega⟩ := by
      ext; omega
    rw [heq, hx] at hy
    simp at hy
  · have hy1 : 1 ≤ y % p ^ 2 ∧ y % p ^ 2 ≤ halfCount p := ⟨by omega, by omega⟩
    have hx1 : ¬ (1 ≤ x % p ^ 2 ∧ x % p ^ 2 ≤ halfCount p) := by omega
    have hx2 : halfCount p < x % p ^ 2 ∧ x % p ^ 2 < p ^ 2 ∧ p ^ 2 - x % p ^ 2 ≤ halfCount p := by omega
    rw [dif_neg hx1, dif_pos hx2] at hx
    rw [dif_pos hy1] at hy
    have heq : (⟨p ^ 2 - x % p ^ 2 - 1, by omega⟩ : Fin (halfCount p)) = ⟨y % p ^ 2 - 1, by omega⟩ := by
      ext; omega
    rw [heq, hy] at hx
    simp at hx

lemma indicator_inHalfSet_eq {p x : ℕ} {c : HalfChoice p} (hx : x % p ^ 2 ≠ 0) :
    (if inHalfSet p c x = true then (1 : ℝ) else 0) = (1 + chi p c x) / 2 := by
  unfold chi
  rw [if_neg hx]
  cases inHalfSet p c x <;> norm_num

lemma pairRep_bounds {p x : ℕ} (hp : p.Prime) (hne2 : p ≠ 2) (hx : x % p ^ 2 ≠ 0) :
    1 ≤ pairRep p x ∧ pairRep p x ≤ halfCount p := by
  have h2m := two_mul_halfCount_add_one hp hne2
  have hlt : x % p ^ 2 < p ^ 2 := Nat.mod_lt x (pow_pos hp.pos 2)
  unfold pairRep
  omega

/-- Finite uniform expectation over any Fintype. -/
noncomputable def finExp {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ ω : α, f ω) / (Fintype.card α : ℝ)

lemma finExp_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    finExp (fun _ : α => c) = c := by
  unfold finExp
  have hpos : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  simp [hpos]

lemma finExp_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    finExp (fun ω => f ω + g ω) = finExp f + finExp g := by
  unfold finExp
  rw [Finset.sum_add_distrib, add_div]

lemma finExp_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    finExp (fun ω => f ω - g ω) = finExp f - finExp g := by
  unfold finExp
  rw [Finset.sum_sub_distrib, sub_div]

lemma finExp_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    finExp (fun ω => c * f ω) = c * finExp f := by
  unfold finExp
  rw [← Finset.mul_sum, mul_div_assoc]

lemma finExp_sum {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    finExp (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, finExp (f i) := by
  unfold finExp
  rw [Finset.sum_comm, Finset.sum_div]

lemma finExp_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ finExp f := by
  unfold finExp
  exact div_nonneg (Finset.sum_nonneg fun ω _ => hf ω) (Nat.cast_nonneg _)

lemma finExp_mono {α : Type*} [Fintype α] {f g : α → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    finExp f ≤ finExp g := by
  unfold finExp
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hfg ω) (Nat.cast_nonneg _)

/-- Finite Markov inequality. -/
theorem finExp_markov {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {t : ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (ht : 0 < t) [DecidablePred (fun ω => t ≤ f ω)] :
    ((Finset.univ.filter (fun ω => t ≤ f ω)).card : ℝ) / (Fintype.card α : ℝ) ≤
      finExp f / t := by
  unfold finExp
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ ht]
  calc ((Finset.univ.filter (fun ω => t ≤ f ω)).card : ℝ) * t
      = ∑ _ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), t := by simp
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), f ω :=
        Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
    _ ≤ ∑ ω ∈ Finset.univ, f ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ω _ _ => hf ω)

/-- Jensen / Cauchy-Schwarz for finite expectation: (E[f])^2 <= E[f^2]. -/
theorem finExp_sq_ge_sq_finExp {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (finExp f) ^ 2 ≤ finExp (fun ω => (f ω) ^ 2) := by
  have h0 : 0 ≤ finExp (fun ω => (f ω - finExp f) ^ 2) :=
    finExp_nonneg fun ω => sq_nonneg _
  have hexp : finExp (fun ω => (f ω - finExp f) ^ 2) =
      finExp (fun ω => (f ω) ^ 2) - (finExp f) ^ 2 := by
    have hrew : (fun ω => (f ω - finExp f) ^ 2) =
        (fun ω => (f ω) ^ 2 + (-(2 * finExp f)) * f ω + (finExp f) ^ 2) := by
      funext ω; ring
    rw [hrew, finExp_add, finExp_add, finExp_mul_left, finExp_const]
    ring
  linarith

theorem finExp_abs_le_sqrt_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    finExp (fun ω => |f ω|) ≤ Real.sqrt (finExp (fun ω => (f ω) ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  have h := finExp_sq_ge_sq_finExp (fun ω => |f ω|)
  simpa [sq_abs] using h

private def flipAt {n : ℕ} (i : Fin n) (c : Fin n → Bool) : Fin n → Bool :=
  Function.update c i (!(c i))

private lemma flipAt_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flipAt i) := by
  intro c
  funext j
  unfold flipAt
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private lemma chi_eq_sign_bit {p x : ℕ} {c : HalfChoice p}
    (hp : p.Prime) (hne2 : p ≠ 2) (hx : x % p ^ 2 ≠ 0) :
    chi p c x = pairSign p x * (if c ⟨pairRep p x - 1, by
      have := pairRep_bounds hp hne2 hx; omega⟩ then (1 : ℝ) else -1) := by
  have h2m := two_mul_halfCount_add_one hp hne2
  have hlt : x % p ^ 2 < p ^ 2 := Nat.mod_lt x (pow_pos hp.pos 2)
  unfold chi inHalfSet pairSign pairRep
  rw [if_neg hx]
  by_cases hle : x % p ^ 2 ≤ halfCount p
  · have h1 : 1 ≤ x % p ^ 2 ∧ x % p ^ 2 ≤ halfCount p := ⟨by omega, hle⟩
    rw [dif_pos h1, if_pos hle, one_mul]
    have hmin : min (x % p ^ 2) (p ^ 2 - x % p ^ 2) = x % p ^ 2 := min_eq_left (by omega)
    have hfin : (⟨x % p ^ 2 - 1, by omega⟩ : Fin (halfCount p)) =
        ⟨min (x % p ^ 2) (p ^ 2 - x % p ^ 2) - 1, by omega⟩ := by ext; omega
    rw [hfin]
  · have h1 : ¬ (1 ≤ x % p ^ 2 ∧ x % p ^ 2 ≤ halfCount p) := by omega
    have h2 : halfCount p < x % p ^ 2 ∧ x % p ^ 2 < p ^ 2 ∧ p ^ 2 - x % p ^ 2 ≤ halfCount p := by omega
    rw [dif_neg h1, dif_pos h2, if_neg hle]
    have hmin : min (x % p ^ 2) (p ^ 2 - x % p ^ 2) = p ^ 2 - x % p ^ 2 := min_eq_right (by omega)
    have hfin : (⟨p ^ 2 - x % p ^ 2 - 1, by omega⟩ : Fin (halfCount p)) =
        ⟨min (x % p ^ 2) (p ^ 2 - x % p ^ 2) - 1, by omega⟩ := by ext; omega
    rw [hfin]
    cases c ⟨min (x % p ^ 2) (p ^ 2 - x % p ^ 2) - 1, by omega⟩ <;> norm_num

/-- Every odd-prime Rademacher character has exact expectation zero. -/
theorem finExp_chi_eq_zero {p : ℕ} (hp : p.Prime) (hne2 : p ≠ 2) (x : ℕ) :
    finExp (fun c : HalfChoice p => chi p c x) = 0 := by
  by_cases hx : x % p ^ 2 = 0
  · unfold finExp chi; simp [hx]
  · set idx : Fin (halfCount p) := ⟨pairRep p x - 1, by have := pairRep_bounds hp hne2 hx; omega⟩
    have hneg : ∀ c : HalfChoice p, chi p (flipAt idx c) x = - chi p c x := by
      intro c
      rw [chi_eq_sign_bit hp hne2 hx, chi_eq_sign_bit hp hne2 hx]
      change pairSign p x * (if flipAt idx c idx then (1 : ℝ) else -1) =
        -(pairSign p x * (if c idx then (1 : ℝ) else -1))
      unfold flipAt
      rw [Function.update_self]
      cases c idx <;> ring
    have hsum : (∑ c : HalfChoice p, chi p c x) = -(∑ c : HalfChoice p, chi p c x) := by
      have heq : (∑ c : HalfChoice p, chi p (flipAt idx c) x) = ∑ c : HalfChoice p, chi p c x :=
        Fintype.sum_equiv (Equiv.ofBijective (flipAt idx) (flipAt_involutive idx).bijective)
          _ _ (fun _ => rfl)
      rw [← heq, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => hneg c
    unfold finExp
    have hzero : (∑ c : HalfChoice p, chi p c x) = 0 := by linarith
    rw [hzero, zero_div]

/-- Exact pairwise expectation of Rademacher characters at a single odd prime. -/
theorem finExp_chi_mul_chi {p x y : ℕ} (hp : p.Prime) (hne2 : p ≠ 2)
    (hx : x % p ^ 2 ≠ 0) (hy : y % p ^ 2 ≠ 0) :
    finExp (fun c : HalfChoice p => chi p c x * chi p c y) =
      (if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
      (if p ^ 2 ∣ x + y then (1 : ℝ) else 0) := by
  have h2m := two_mul_halfCount_add_one hp hne2
  have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
  have hxlt : x % p ^ 2 < p ^ 2 := Nat.mod_lt x hp2
  have hylt : y % p ^ 2 < p ^ 2 := Nat.mod_lt y hp2
  set idx : Fin (halfCount p) := ⟨pairRep p x - 1, by have := pairRep_bounds hp hne2 hx; omega⟩
  set idy : Fin (halfCount p) := ⟨pairRep p y - 1, by have := pairRep_bounds hp hne2 hy; omega⟩
  by_cases heq : x % p ^ 2 = y % p ^ 2
  · have hndvd : ¬ p ^ 2 ∣ x + y := by
      intro hdvd
      have hmod : (x % p ^ 2 + y % p ^ 2) % p ^ 2 = 0 := by
        rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdvd
      rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
      have hk1 : k = 1 := by nlinarith
      omega
    rw [if_pos heq, if_neg hndvd, sub_zero]
    have hconst : (fun c : HalfChoice p => chi p c x * chi p c y) = fun _ => 1 := by
      funext c
      rw [chi_eq_sign_bit hp hne2 hx, chi_eq_sign_bit hp hne2 hy]
      have hps : pairSign p x = pairSign p y := by unfold pairSign; rw [heq]
      have hpr : pairRep p x = pairRep p y := by unfold pairRep; rw [heq]
      have hidx : idx = idy := by ext; simp [idx, idy, hpr]
      change (pairSign p x * (if c idx then (1 : ℝ) else -1)) *
          (pairSign p y * (if c idy then (1 : ℝ) else -1)) = 1
      rw [hps, hidx]
      unfold pairSign
      split_ifs <;> cases c idy <;> norm_num
    rw [hconst, finExp_const]
  · by_cases hdvd : p ^ 2 ∣ x + y
    · rw [if_neg heq, if_pos hdvd, zero_sub]
      have hmod : (x % p ^ 2 + y % p ^ 2) % p ^ 2 = 0 := by
        rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdvd
      have hsum : x % p ^ 2 + y % p ^ 2 = p ^ 2 := by
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
        have hk1 : k = 1 := by nlinarith
        omega
      have hconst : (fun c : HalfChoice p => chi p c x * chi p c y) = fun _ => -1 := by
        funext c
        rw [chi_eq_sign_bit hp hne2 hx, chi_eq_sign_bit hp hne2 hy]
        have hpr : pairRep p x = pairRep p y := by unfold pairRep; omega
        have hidx : idx = idy := by ext; simp [idx, idy, hpr]
        have hps : pairSign p x * pairSign p y = -1 := by
          unfold pairSign
          by_cases h1 : x % p ^ 2 ≤ halfCount p
          · rw [if_pos h1, if_neg (by omega)]; norm_num
          · rw [if_neg h1, if_pos (by omega)]; norm_num
        change (pairSign p x * (if c idx then (1 : ℝ) else -1)) *
            (pairSign p y * (if c idy then (1 : ℝ) else -1)) = -1
        rw [hidx]
        have hbit : (if c idy then (1 : ℝ) else -1) * (if c idy then (1 : ℝ) else -1) = 1 := by
          cases c idy <;> norm_num
        nlinarith
      rw [hconst, finExp_const]
    · rw [if_neg heq, if_neg hdvd, sub_self]
      have hne_rep : pairRep p x ≠ pairRep p y := by
        intro hrep
        unfold pairRep at hrep
        have hsum_ne : x % p ^ 2 + y % p ^ 2 ≠ p ^ 2 := by
          intro hsum
          apply hdvd
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hsum, Nat.mod_self]
        omega
      have hne_id : idx ≠ idy := by
        intro h
        have h1 : pairRep p x - 1 = pairRep p y - 1 := congrArg Fin.val h
        have hbx := pairRep_bounds hp hne2 hx
        have hby := pairRep_bounds hp hne2 hy
        omega
      have hneg : ∀ c : HalfChoice p, chi p (flipAt idx c) x * chi p (flipAt idx c) y =
          -(chi p c x * chi p c y) := by
        intro c
        rw [chi_eq_sign_bit hp hne2 hx, chi_eq_sign_bit hp hne2 hy,
            chi_eq_sign_bit hp hne2 hx, chi_eq_sign_bit hp hne2 hy]
        change (pairSign p x * (if flipAt idx c idx then (1 : ℝ) else -1)) *
            (pairSign p y * (if flipAt idx c idy then (1 : ℝ) else -1)) =
          -((pairSign p x * (if c idx then (1 : ℝ) else -1)) *
            (pairSign p y * (if c idy then (1 : ℝ) else -1)))
        unfold flipAt
        rw [Function.update_self, Function.update_of_ne hne_id.symm]
        cases c idx <;> ring
      have hsum : (∑ c : HalfChoice p, chi p c x * chi p c y) =
          -(∑ c : HalfChoice p, chi p c x * chi p c y) := by
        have hcomp : (∑ c : HalfChoice p, chi p (flipAt idx c) x * chi p (flipAt idx c) y) =
            ∑ c : HalfChoice p, chi p c x * chi p c y :=
          Fintype.sum_equiv (Equiv.ofBijective (flipAt idx) (flipAt_involutive idx).bijective)
            _ _ (fun _ => rfl)
        rw [← hcomp, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun c _ => hneg c
      unfold finExp
      have hzero : (∑ c : HalfChoice p, chi p c x * chi p c y) = 0 := by linarith
      rw [hzero, zero_div]

private def configEquivInsert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) :
    Config (insert a s) ≃ HalfChoice a × Config s where
  toFun ω := (ω ⟨a, Finset.mem_insert_self a s⟩, fun p => ω ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
  invFun pair p :=
    if h : p.1 = a then h.symm ▸ pair.1
    else pair.2 ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left h⟩
  left_inv ω := by
    funext ⟨p, hp⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv pair := by
    rcases pair with ⟨c, ω⟩
    apply Prod.ext
    · simp
    · funext ⟨p, hp⟩
      have hne : p ≠ a := fun h => ha (h ▸ hp)
      simp [hne]

/-- Product expectation factorization over independent prime coordinates in Config B. -/
theorem finExp_prod_config (B : Finset ℕ) (f : (p : ℕ) → HalfChoice p → ℝ) :
    finExp (fun ω : Config B => ∏ p ∈ B, if h : p ∈ B then f p (ω ⟨p, h⟩) else 1) =
      ∏ p ∈ B, finExp (f p) := by
  induction B using Finset.induction_on with
  | empty =>
    unfold finExp
    have hcard : Fintype.card (Config ∅) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨fun p => nomatch p.2, fun ω => funext fun p => nomatch p.2⟩
    simp [hcard]
  | insert a s ha ih =>
    set e := configEquivInsert ha
    have hcard : (Fintype.card (Config (insert a s)) : ℝ) =
        (Fintype.card (HalfChoice a) : ℝ) * (Fintype.card (Config s) : ℝ) := by
      have h1 : Fintype.card (Config (insert a s)) = Fintype.card (HalfChoice a × Config s) :=
        Fintype.card_congr e
      rw [h1, Fintype.card_prod]
      push_cast; rfl
    have hsum : (∑ ω : Config (insert a s),
        ∏ p ∈ insert a s, if h : p ∈ insert a s then f p (ω ⟨p, h⟩) else 1) =
        (∑ c : HalfChoice a, f a c) *
        (∑ ω : Config s, ∏ p ∈ s, if h : p ∈ s then f p (ω ⟨p, h⟩) else 1) := by
      have h1 : (∑ ω : Config (insert a s),
          ∏ p ∈ insert a s, if h : p ∈ insert a s then f p (ω ⟨p, h⟩) else 1) =
          ∑ pair : HalfChoice a × Config s,
            f a pair.1 * ∏ p ∈ s, if h : p ∈ s then f p (pair.2 ⟨p, h⟩) else 1 := by
        apply Fintype.sum_equiv e
        intro ω
        rw [Finset.prod_insert ha, dif_pos (Finset.mem_insert_self a s)]
        congr 1
        apply Finset.prod_congr rfl
        intro p hp
        rw [dif_pos (Finset.mem_insert_of_mem hp), dif_pos hp]
        rfl
      rw [h1, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
    rw [Finset.prod_insert ha, ← ih]
    unfold finExp
    rw [hsum, hcard, mul_div_mul_comm]

/-- Product of characters over a subset I of B. -/
def chiProd (B I : Finset ℕ) (ω : Config B) (x : ℕ) : ℝ :=
  ∏ p ∈ I, if h : p ∈ B then chi p (ω ⟨p, h⟩) x else 1

lemma chiProd_eq_full (B I : Finset ℕ) (hI : I ⊆ B) (ω : Config B) (x : ℕ) :
    chiProd B I ω x =
      ∏ p ∈ B, if h : p ∈ B then (if p ∈ I then chi p (ω ⟨p, h⟩) x else 1) else 1 := by
  unfold chiProd
  rw [← Finset.prod_subset hI]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [dif_pos (hI hp), dif_pos (hI hp), if_pos hp]
  · intro p hp hnot
    rw [dif_pos hp, if_neg hnot]

theorem finExp_chiProd_eq_zero {B I : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2)
    (hI : I ⊆ B) (hne : I.Nonempty) (x : ℕ) :
    finExp (fun ω : Config B => chiProd B I ω x) = 0 := by
  have hrew : (fun ω : Config B => chiProd B I ω x) =
      (fun ω : Config B => ∏ p ∈ B, if h : p ∈ B then (if p ∈ I then chi p (ω ⟨p, h⟩) x else 1) else 1) := by
    funext ω; exact chiProd_eq_full B I hI ω x
  rw [hrew, finExp_prod_config B (fun p c => if p ∈ I then chi p c x else 1)]
  rcases hne with ⟨q, hq⟩
  apply Finset.prod_eq_zero (hI hq)
  simp only [if_pos hq]
  exact finExp_chi_eq_zero (hB q (hI hq)).1 (hB q (hI hq)).2 x

theorem finExp_chiProd_mul_chiProd {B I J : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2)
    (hI : I ⊆ B) (hJ : J ⊆ B) {x y : ℕ}
    (hx : ∀ p ∈ B, x % p ^ 2 ≠ 0) (hy : ∀ p ∈ B, y % p ^ 2 ≠ 0) :
    finExp (fun ω : Config B => chiProd B I ω x * chiProd B J ω y) =
      if I = J then
        ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                  (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))
      else 0 := by
  have hrew : (fun ω : Config B => chiProd B I ω x * chiProd B J ω y) =
      (fun ω : Config B => ∏ p ∈ B, if h : p ∈ B then
        ((if p ∈ I then chi p (ω ⟨p, h⟩) x else 1) * (if p ∈ J then chi p (ω ⟨p, h⟩) y else 1)) else 1) := by
    funext ω
    rw [chiProd_eq_full B I hI ω x, chiProd_eq_full B J hJ ω y, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [dif_pos hp, dif_pos hp, dif_pos hp]
  rw [hrew, finExp_prod_config B (fun p c => (if p ∈ I then chi p c x else 1) * (if p ∈ J then chi p c y else 1))]
  by_cases hIJ : I = J
  · subst hIJ
    rw [if_pos rfl, ← Finset.prod_subset hI]
    · apply Finset.prod_congr rfl
      intro p hp
      simp only [if_pos hp]
      exact finExp_chi_mul_chi (hB p (hI hp)).1 (hB p (hI hp)).2 (hx p (hI hp)) (hy p (hI hp))
    · intro p _ hnot
      simp only [if_neg hnot, mul_one]
      exact finExp_const 1
  · rw [if_neg hIJ]
    have hex : ∃ q ∈ B, (q ∈ I ∧ q ∉ J) ∨ (q ∈ J ∧ q ∉ I) := by
      by_contra hall
      push_neg at hall
      apply hIJ
      ext q
      constructor
      · intro hq; exact (hall q (hI hq)).1 hq
      · intro hq; exact (hall q (hJ hq)).2 hq
    rcases hex with ⟨q, hqB, ⟨hqI, hqJ⟩ | ⟨hqJ, hqI⟩⟩
    · apply Finset.prod_eq_zero hqB
      simp only [if_pos hqI, if_neg hqJ, mul_one]
      exact finExp_chi_eq_zero (hB q hqB).1 (hB q hqB).2 x
    · apply Finset.prod_eq_zero hqB
      simp only [if_neg hqI, if_pos hqJ, one_mul]
      exact finExp_chi_eq_zero (hB q hqB).1 (hB q hqB).2 y

/-- Elements of T not divisible by p^2 for any p in B. -/
def Tstar (B T : Finset ℕ) : Finset ℕ :=
  T.filter (fun x => ∀ p ∈ B, x % p ^ 2 ≠ 0)

/-- Number of x in T lying in the complement-free half-set at every p in B. -/
noncomputable def poolCount (B T : Finset ℕ) (ω : Config B) : ℝ :=
  ((T.filter (fun x => ∀ p ∈ B, if h : p ∈ B then inHalfSet p (ω ⟨p, h⟩) x = true else True)).card : ℝ)

lemma poolCount_eq_sum_walsh (B T : Finset ℕ) (ω : Config B) :
    poolCount B T ω =
      (1 / 2 : ℝ) ^ B.card * ∑ I ∈ B.powerset, ∑ x ∈ Tstar B T, chiProd B I ω x := by
  have hfilt : T.filter (fun x => ∀ p ∈ B, if h : p ∈ B then inHalfSet p (ω ⟨p, h⟩) x = true else True) =
      (Tstar B T).filter (fun x => ∀ p ∈ B, if h : p ∈ B then inHalfSet p (ω ⟨p, h⟩) x = true else True) := by
    ext x
    simp only [Tstar, Finset.mem_filter]
    constructor
    · rintro ⟨hxT, hall⟩
      refine ⟨⟨hxT, ?_⟩, hall⟩
      intro p hp h0
      have h1 := hall p hp
      rw [dif_pos hp, inHalfSet_zero_eq_false h0] at h1
      simp at h1
    · rintro ⟨⟨hxT, _⟩, hall⟩; exact ⟨hxT, hall⟩
  unfold poolCount
  rw [hfilt]
  have hind : (((Tstar B T).filter (fun x => ∀ p ∈ B, if h : p ∈ B then inHalfSet p (ω ⟨p, h⟩) x = true else True)).card : ℝ) =
      ∑ x ∈ Tstar B T, ∏ p ∈ B, if h : p ∈ B then (if inHalfSet p (ω ⟨p, h⟩) x = true then (1 : ℝ) else 0) else 1 := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hall : ∀ p ∈ B, if h : p ∈ B then inHalfSet p (ω ⟨p, h⟩) x = true else True
    · rw [if_pos hall]
      symm
      apply Finset.prod_eq_one
      intro p hp
      have h1 := hall p hp
      rw [dif_pos hp] at h1 ⊢
      rw [if_pos h1]
    · rw [if_neg hall]
      push_neg at hall
      rcases hall with ⟨q, hq, hnq⟩
      rw [dif_pos hq] at hnq
      symm
      apply Finset.prod_eq_zero hq
      rw [dif_pos hq, if_neg hnq]
  rw [hind, Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hx_nz : ∀ p ∈ B, x % p ^ 2 ≠ 0 := (Finset.mem_filter.mp hx).2
  have hprod : (∏ p ∈ B, if h : p ∈ B then (if inHalfSet p (ω ⟨p, h⟩) x = true then (1 : ℝ) else 0) else 1) =
      (1 / 2 : ℝ) ^ B.card * ∏ p ∈ B, (1 + (if h : p ∈ B then chi p (ω ⟨p, h⟩) x else 0)) := by
    calc (∏ p ∈ B, if h : p ∈ B then (if inHalfSet p (ω ⟨p, h⟩) x = true then (1 : ℝ) else 0) else 1)
        = ∏ p ∈ B, ((1 / 2 : ℝ) * (1 + (if h : p ∈ B then chi p (ω ⟨p, h⟩) x else 0))) := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [dif_pos hp, dif_pos hp, indicator_inHalfSet_eq (hx_nz p hp)]
          ring
      _ = (1 / 2 : ℝ) ^ B.card * ∏ p ∈ B, (1 + (if h : p ∈ B then chi p (ω ⟨p, h⟩) x else 0)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hprod, Finset.mul_sum]
  congr 1
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro I hI
  unfold chiProd
  apply Finset.prod_congr rfl
  intro p hp
  have hpB : p ∈ B := Finset.mem_powerset.mp hI hp
  rw [dif_pos hpB, dif_pos hpB]

/-- Exact expectation of poolCount: E[Z(T)] = 2^(-|B|) * |T*|. -/
theorem finExp_poolCount {B T : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2) :
    finExp (poolCount B T) = (1 / 2 : ℝ) ^ B.card * ((Tstar B T).card : ℝ) := by
  have hrew : poolCount B T =
      fun ω => (1 / 2 : ℝ) ^ B.card * ∑ I ∈ B.powerset, ∑ x ∈ Tstar B T, chiProd B I ω x := by
    funext ω; exact poolCount_eq_sum_walsh B T ω
  rw [hrew, finExp_mul_left, finExp_sum]
  congr 1
  have hempty : ∅ ∈ B.powerset := Finset.empty_mem_powerset B
  rw [← Finset.add_sum_erase _ _ hempty]
  have h0 : finExp (fun ω : Config B => ∑ x ∈ Tstar B T, chiProd B ∅ ω x) = ((Tstar B T).card : ℝ) := by
    have hconst : (fun ω : Config B => ∑ x ∈ Tstar B T, chiProd B ∅ ω x) =
        fun _ => ((Tstar B T).card : ℝ) := by
      funext ω; simp [chiProd]
    rw [hconst, finExp_const]
  have hrest : ∑ I ∈ B.powerset.erase ∅, finExp (fun ω : Config B => ∑ x ∈ Tstar B T, chiProd B I ω x) = 0 := by
    apply Finset.sum_eq_zero
    intro I hI
    have hne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
    have hsub : I ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp hI).2
    rw [finExp_sum]
    apply Finset.sum_eq_zero
    intro x _
    exact finExp_chiProd_eq_zero hB hsub hne x
  rw [h0, hrest, add_zero]

/-- Exact variance identity for poolCount over independent odd-prime half-sets. -/
theorem finVar_poolCount {B T : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2) :
    finExp (fun ω : Config B => (poolCount B T ω - finExp (poolCount B T)) ^ 2) =
      (1 / 4 : ℝ) ^ B.card *
        ∑ I ∈ B.powerset.filter Finset.Nonempty,
          ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
            ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                      (if p ^ 2 ∣ x + y then (1 : ℝ) else 0)) := by
  set Pne := B.powerset.filter Finset.Nonempty
  have hdiff : ∀ ω : Config B, poolCount B T ω - finExp (poolCount B T) =
      (1 / 2 : ℝ) ^ B.card * ∑ I ∈ Pne, ∑ x ∈ Tstar B T, chiProd B I ω x := by
    intro ω
    rw [poolCount_eq_sum_walsh, finExp_poolCount hB]
    have hempty : ∅ ∈ B.powerset := Finset.empty_mem_powerset B
    have hsplit : ∑ I ∈ B.powerset, ∑ x ∈ Tstar B T, chiProd B I ω x =
        ((Tstar B T).card : ℝ) + ∑ I ∈ Pne, ∑ x ∈ Tstar B T, chiProd B I ω x := by
      rw [← Finset.add_sum_erase _ _ hempty]
      congr 1
      · simp [chiProd]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext I
        simp only [Pne, Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
        tauto
    rw [hsplit]; ring
  have hsq : (fun ω : Config B => (poolCount B T ω - finExp (poolCount B T)) ^ 2) =
      (fun ω : Config B => (1 / 4 : ℝ) ^ B.card *
        ∑ I ∈ Pne, ∑ J ∈ Pne, ∑ x ∈ Tstar B T, ∑ y ∈ Tstar B T,
          chiProd B I ω x * chiProd B J ω y) := by
    funext ω
    rw [hdiff ω, mul_pow, show ((1 / 2 : ℝ) ^ B.card) ^ 2 = (1 / 4 : ℝ) ^ B.card by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    congr 1
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
  rw [hsq, finExp_mul_left, finExp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  have hIsub : I ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
  rw [finExp_sum, Finset.sum_eq_single I]
  · rw [finExp_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [finExp_sum]
    apply Finset.sum_congr rfl
    intro y hy
    have hx_nz := (Finset.mem_filter.mp hx).2
    have hy_nz := (Finset.mem_filter.mp hy).2
    rw [finExp_chiProd_mul_chiProd hB hIsub hIsub hx_nz hy_nz, if_pos rfl]
  · intro J hJ hJI
    have hJsub : J ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
    rw [finExp_sum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [finExp_sum]
    apply Finset.sum_eq_zero
    intro y hy
    have hx_nz := (Finset.mem_filter.mp hx).2
    have hy_nz := (Finset.mem_filter.mp hy).2
    rw [finExp_chiProd_mul_chiProd hB hIsub hJsub hx_nz hy_nz, if_neg hJI.symm]
  · intro hnot; exact absurd hI hnot

/-- Tuple of pair representatives u_p in [1, halfCount p] for p in I. -/
abbrev PairTuple (I : Finset ℕ) := (p : I) → Fin (halfCount p.1)

/-- Alternating signed count Delta_{T*}(I; u). -/
noncomputable def deltaCount (I T : Finset ℕ) (u : PairTuple I) : ℝ :=
  ∑ x ∈ T.filter (fun x => ∀ p : I, pairRep p.1 x = (u p).1 + 1),
    ∏ p ∈ I, pairSign p x

/-- Exact sum-of-squares identity: Sigma_I = sum_u Delta_{T*}(I; u)^2. -/
theorem sum_pair_prod_eq_sum_delta_sq (I T : Finset ℕ)
    (hI : ∀ p ∈ I, p.Prime ∧ p ≠ 2)
    (hT : ∀ x ∈ T, ∀ p ∈ I, x % p ^ 2 ≠ 0) :
    (∑ x ∈ T, ∑ y ∈ T,
      ∏ p ∈ I, ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
                (if p ^ 2 ∣ x + y then (1 : ℝ) else 0))) =
    ∑ u : PairTuple I, (deltaCount I T u) ^ 2 := by
  have hpair : ∀ p ∈ I, ∀ x ∈ T, ∀ y ∈ T,
      ((if x % p ^ 2 = y % p ^ 2 then (1 : ℝ) else 0) -
       (if p ^ 2 ∣ x + y then (1 : ℝ) else 0)) =
      if pairRep p x = pairRep p y then pairSign p x * pairSign p y else 0 := by
    intro p hp x hx y hy
    have hpr := (hI p hp).1
    have hne2 := (hI p hp).2
    have h2m := two_mul_halfCount_add_one hpr hne2
    have hp2 : 0 < p ^ 2 := pow_pos hpr.pos 2
    have hxnz := hT x hx p hp
    have hynz := hT y hy p hp
    have hxlt : x % p ^ 2 < p ^ 2 := Nat.mod_lt x hp2
    have hylt : y % p ^ 2 < p ^ 2 := Nat.mod_lt y hp2
    by_cases heq : x % p ^ 2 = y % p ^ 2
    · have hndvd : ¬ p ^ 2 ∣ x + y := by
        intro hdvd
        have hmod : (x % p ^ 2 + y % p ^ 2) % p ^ 2 = 0 := by
          rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdvd
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
        have hk1 : k = 1 := by nlinarith
        omega
      have hrep : pairRep p x = pairRep p y := by unfold pairRep; rw [heq]
      rw [if_pos heq, if_neg hndvd, if_pos hrep, sub_zero]
      unfold pairSign; rw [heq]; split_ifs <;> norm_num
    · by_cases hdvd : p ^ 2 ∣ x + y
      · have hmod : (x % p ^ 2 + y % p ^ 2) % p ^ 2 = 0 := by
          rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdvd
        have hsum : x % p ^ 2 + y % p ^ 2 = p ^ 2 := by
          rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
          have hk1 : k = 1 := by nlinarith
          omega
        have hrep : pairRep p x = pairRep p y := by unfold pairRep; omega
        rw [if_neg heq, if_pos hdvd, if_pos hrep, zero_sub]
        unfold pairSign
        by_cases h1 : x % p ^ 2 ≤ halfCount p
        · rw [if_pos h1, if_neg (by omega)]; norm_num
        · rw [if_neg h1, if_pos (by omega)]; norm_num
      · have hsum_ne : x % p ^ 2 + y % p ^ 2 ≠ p ^ 2 := by
          intro hsum; apply hdvd
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hsum, Nat.mod_self]
        have hne_rep : pairRep p x ≠ pairRep p y := by unfold pairRep; omega
        rw [if_neg heq, if_neg hdvd, if_neg hne_rep, sub_self]
  have hrhs : (∑ u : PairTuple I, (deltaCount I T u) ^ 2) =
      ∑ x ∈ T, ∑ y ∈ T, ∑ u : PairTuple I,
        if (∀ p : I, pairRep p.1 x = (u p).1 + 1) ∧ (∀ p : I, pairRep p.1 y = (u p).1 + 1)
        then (∏ p ∈ I, pairSign p x) * (∏ p ∈ I, pairSign p y) else 0 := by
    have h1 : ∀ u : PairTuple I, (deltaCount I T u) ^ 2 =
        ∑ x ∈ T, ∑ y ∈ T,
          if (∀ p : I, pairRep p.1 x = (u p).1 + 1) ∧ (∀ p : I, pairRep p.1 y = (u p).1 + 1)
          then (∏ p ∈ I, pairSign p x) * (∏ p ∈ I, pairSign p y) else 0 := by
      intro u
      unfold deltaCount
      rw [sq, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : ∀ p : I, pairRep p.1 x = (u p).1 + 1
      · rw [if_pos hx, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : ∀ p : I, pairRep p.1 y = (u p).1 + 1
        · rw [if_pos hy, if_pos ⟨hx, hy⟩]
        · rw [if_neg hy, if_neg (by tauto)]
      · rw [if_neg hx, zero_mul]
        symm; apply Finset.sum_eq_zero; intro y _; rw [if_neg (by tauto)]
    calc ∑ u : PairTuple I, (deltaCount I T u) ^ 2
        = ∑ u : PairTuple I, ∑ x ∈ T, ∑ y ∈ T,
            if (∀ p : I, pairRep p.1 x = (u p).1 + 1) ∧ (∀ p : I, pairRep p.1 y = (u p).1 + 1)
            then (∏ p ∈ I, pairSign p x) * (∏ p ∈ I, pairSign p y) else 0 :=
          Finset.sum_congr rfl fun u _ => h1 u
      _ = ∑ x ∈ T, ∑ u : PairTuple I, ∑ y ∈ T, _ := Finset.sum_comm
      _ = ∑ x ∈ T, ∑ y ∈ T, ∑ u : PairTuple I, _ :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hrhs]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  let ux : PairTuple I := fun p => ⟨pairRep p.1 x - 1, by
    have := pairRep_bounds (hI p.1 p.2).1 (hI p.1 p.2).2 (hT x hx p.1 p.2); omega⟩
  have hux : ∀ p : I, pairRep p.1 x = (ux p).1 + 1 := by
    intro p
    have := pairRep_bounds (hI p.1 p.2).1 (hI p.1 p.2).2 (hT x hx p.1 p.2)
    dsimp only [ux]; omega
  rw [Finset.sum_eq_single ux]
  · by_cases hall : ∀ p ∈ I, pairRep p x = pairRep p y
    · have huy : ∀ p : I, pairRep p.1 y = (ux p).1 + 1 := by
        intro p; rw [← hall p.1 p.2]; exact hux p
      rw [if_pos ⟨hux, huy⟩, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [hpair p hp x hx y hy, if_pos (hall p hp)]
    · have hnoty : ¬ ∀ p : I, pairRep p.1 y = (ux p).1 + 1 := by
        intro huy; apply hall; intro p hp
        rw [hux ⟨p, hp⟩, huy ⟨p, hp⟩]
      rw [if_neg (by tauto)]
      push_neg at hall
      rcases hall with ⟨q, hq, hqne⟩
      apply Finset.prod_eq_zero hq
      rw [hpair q hq x hx y hy, if_neg hqne]
  · intro u _ hne
    rw [if_neg]
    rintro ⟨h1, _⟩
    apply hne
    funext p
    ext
    have hp1 := h1 p
    have hpx := hux p
    omega
  · intro hnot; exact absurd (Finset.mem_univ ux) hnot

/-- Decomposition of deltaCount into signed residue-class counts mod prod_{p in I} p^2. -/
theorem deltaCount_eq_sum_signs (I T : Finset ℕ) (u : PairTuple I)
    (hI : ∀ p ∈ I, p.Prime ∧ p ≠ 2)
    (hT : ∀ x ∈ T, ∀ p ∈ I, x % p ^ 2 ≠ 0) :
    deltaCount I T u =
      ∑ σ : (p : I) → Bool,
        (∏ p : I, if σ p then (1 : ℝ) else -1) *
        ((T.filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))).card : ℝ) := by
  unfold deltaCount
  have hsum_card : (∑ σ : (p : I) → Bool,
      (∏ p : I, if σ p then (1 : ℝ) else -1) *
      ((T.filter (fun x => ∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))).card : ℝ)) =
      ∑ x ∈ T, ∑ σ : (p : I) → Bool,
        if (∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))
        then (∏ p : I, if σ p then (1 : ℝ) else -1) else 0 := by
    calc _ = ∑ σ : (p : I) → Bool, ∑ x ∈ T,
            if (∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p))
            then (∏ p : I, if σ p then (1 : ℝ) else -1) else 0 := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _; split_ifs <;> ring
      _ = _ := Finset.sum_comm
  rw [hsum_card, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  let σx : (p : I) → Bool := fun p => decide (x % p.1 ^ 2 ≤ halfCount p.1)
  by_cases hmatch : ∀ p : I, pairRep p.1 x = (u p).1 + 1
  · rw [if_pos hmatch]
    have huniq : ∀ σ : (p : I) → Bool,
        (∀ p : I, x % p.1 ^ 2 = signedRes p.1 ((u p).1 + 1) (σ p)) ↔ σ = σx := by
      intro σ
      constructor
      · intro h
        funext p
        have hp := h p
        have hpr := (hI p.1 p.2).1
        have hne2 := (hI p.1 p.2).2
        have h2m := two_mul_halfCount_add_one hpr hne2
        have hult : (u p).1 + 1 ≤ halfCount p.1 := (u p).2
        dsimp only [σx]
        unfold signedRes at hp
        cases hsp : σ p
        · rw [hsp] at hp; simp [hp]; omega
        · rw [hsp] at hp; simp [hp]; omega
      · rintro rfl p
        have hm := hmatch p
        have hpr := (hI p.1 p.2).1
        have hne2 := (hI p.1 p.2).2
        have h2m := two_mul_halfCount_add_one hpr hne2
        have hxlt : x % p.1 ^ 2 < p.1 ^ 2 := Nat.mod_lt x (pow_pos hpr.pos 2)
        unfold pairRep at hm
        dsimp only [σx, signedRes]
        by_cases hle : x % p.1 ^ 2 ≤ halfCount p.1
        · simp [hle]; omega
        · simp [hle]; omega
    symm
    rw [Finset.sum_eq_single σx]
    · rw [if_pos ((huniq σx).mpr rfl)]
      rw [← Finset.prod_coe_sort]
      apply Finset.prod_congr rfl
      intro p _
      dsimp only [σx, pairSign]
      by_cases hle : x % p.1 ^ 2 ≤ halfCount p.1 <;> simp [hle]
    · intro σ _ hne
      rw [if_neg (by rw [huniq σ]; exact hne)]
    · intro hnot; exact absurd (Finset.mem_univ σx) hnot
  · rw [if_neg hmatch]
    symm
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    intro hall
    apply hmatch
    intro p
    have hp := hall p
    have hpr := (hI p.1 p.2).1
    have hne2 := (hI p.1 p.2).2
    have h2m := two_mul_halfCount_add_one hpr hne2
    have hult : (u p).1 + 1 ≤ halfCount p.1 := (u p).2
    unfold pairRep
    unfold signedRes at hp
    cases hsp : σ p <;> rw [hsp] at hp <;> simp at hp <;> omega

/-- Cancellation of alternating sign sums for any nonempty finite set I. -/
theorem sum_sign_prod_eq_zero {I : Finset ℕ} (hne : I.Nonempty) :
    (∑ σ : (p : I) → Bool, ∏ p : I, if σ p then (1 : ℝ) else -1) = 0 := by
  rcases hne with ⟨q, hq⟩
  let idx : I := ⟨q, hq⟩
  let flip : ((p : I) → Bool) → ((p : I) → Bool) := fun σ => Function.update σ idx (!(σ idx))
  have hinv : Function.Involutive flip := by
    intro σ; funext p; dsimp only [flip]
    by_cases h : p = idx
    · subst h; simp
    · simp [h]
  have hneg : ∀ σ : (p : I) → Bool,
      (∏ p : I, if flip σ p then (1 : ℝ) else -1) =
      -(∏ p : I, if σ p then (1 : ℝ) else -1) := by
    intro σ
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
    have hrest : (∏ p ∈ Finset.univ.erase idx, if flip σ p then (1 : ℝ) else -1) =
        ∏ p ∈ Finset.univ.erase idx, if σ p then (1 : ℝ) else -1 := by
      apply Finset.prod_congr rfl
      intro p hp
      have hne_p : p ≠ idx := (Finset.mem_erase.mp hp).1
      dsimp only [flip]; rw [Function.update_of_ne hne_p]
    rw [hrest]
    have hhead : (if flip σ idx then (1 : ℝ) else -1) = -(if σ idx then (1 : ℝ) else -1) := by
      dsimp only [flip]; rw [Function.update_self]; cases σ idx <;> norm_num
    rw [hhead]; ring
  have hsum : (∑ σ : (p : I) → Bool, ∏ p : I, if σ p then (1 : ℝ) else -1) =
      -(∑ σ : (p : I) → Bool, ∏ p : I, if σ p then (1 : ℝ) else -1) := by
    have hcomp : (∑ σ : (p : I) → Bool, ∏ p : I, if flip σ p then (1 : ℝ) else -1) =
        ∑ σ : (p : I) → Bool, ∏ p : I, if σ p then (1 : ℝ) else -1 :=
      Fintype.sum_equiv (Equiv.ofBijective flip hinv.bijective) _ _ (fun _ => rfl)
    rw [← hcomp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => hneg σ
  linarith

/-- Finite-branching Konig Infinity Lemma on dependent finite types (zero measure theory). -/
theorem konig_pi {F : ℕ → Type*} [∀ n, Fintype (F n)]
    (V : (N : ℕ) → ((k : ℕ) → k < N → F k) → Prop)
    (hmono : ∀ N f, V (N + 1) f → V N (fun k hk => f k (Nat.lt_succ_of_lt hk)))
    (hne : ∀ N, ∃ f, V N f) :
    ∃ g : (k : ℕ) → F k, ∀ N, V N (fun k _ => g k) := by
  classical
  have hmono_le : ∀ {M N : ℕ} (hNM : N ≤ M) (f : (k : ℕ) → k < M → F k),
      V M f → V N (fun k hk => f k (lt_of_lt_of_le hk hNM)) := by
    intro M N hNM
    induction hNM with
    | refl => intro f hf; exact hf
    | @step m hNm ih =>
      intro f hf
      exact ih (fun k hk => f k (Nat.lt_succ_of_lt hk)) (hmono m f hf)
  let snoc : {n : ℕ} → ((k : ℕ) → k < n → F k) → F n → ((k : ℕ) → k < n + 1 → F k) :=
    fun {n} pref a k hk =>
      if h : k < n then pref k h
      else (show n = k by omega) ▸ a
  let Ext : (n : ℕ) → ((k : ℕ) → k < n → F k) → Prop :=
    fun n pref => ∀ M (hM : n ≤ M), ∃ f : (k : ℕ) → k < M → F k,
      V M f ∧ ∀ k (hk : k < n), f k (lt_of_lt_of_le hk hM) = pref k hk
  have hbase : Ext 0 (fun k hk => absurd hk (Nat.not_lt_zero k)) := by
    intro M _
    rcases hne M with ⟨f, hf⟩
    exact ⟨f, hf, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  have hstep : ∀ n (pref : (k : ℕ) → k < n → F k), Ext n pref →
      ∃ a : F n, Ext (n + 1) (snoc pref a) := by
    intro n pref hExt
    by_contra hnone
    push_neg at hnone
    have hexM : ∀ a : F n, ∃ M : ℕ, n + 1 ≤ M ∧
        ∀ f : (k : ℕ) → k < M → F k, V M f →
          ∃ k, ∃ hk : k < n + 1, f k (lt_of_lt_of_le hk (by assumption)) ≠ snoc pref a k hk := by
      intro a
      have h1 := hnone a
      dsimp only [Ext] at h1
      push_neg at h1
      rcases h1 with ⟨M, hM, hbad⟩
      refine ⟨M, hM, fun f hf => ?_⟩
      exact hbad f hf
    let Mfn : F n → ℕ := fun a => Classical.choose (hexM a)
    let M : ℕ := max (n + 1) (Finset.univ.sup Mfn)
    have hM_ge : n ≤ M := le_trans (Nat.le_succ n) (le_max_left _ _)
    rcases hExt M hM_ge with ⟨f, hfV, hfEq⟩
    let a : F n := f n (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _))
    have hMa_spec := Classical.choose_spec (hexM a)
    have hMa_le : Mfn a ≤ M := le_trans (Finset.le_sup (Finset.mem_univ a)) (le_max_right _ _)
    have hfVa : V (Mfn a) (fun k hk => f k (lt_of_lt_of_le hk hMa_le)) := hmono_le hMa_le f hfV
    rcases hMa_spec.2 _ hfVa with ⟨k, hk, hneq⟩
    apply hneq
    dsimp only [snoc]
    split_ifs with hlt
    · exact hfEq k hlt
    · have hkn : n = k := by omega
      subst hkn
      rfl
  let chain : (n : ℕ) → { pref : (k : ℕ) → k < n → F k // Ext n pref } :=
    Nat.rec
      ⟨fun k hk => absurd hk (Nat.not_lt_zero k), hbase⟩
      (fun n prev =>
        let hEx := hstep n prev.1 prev.2
        ⟨snoc prev.1 (Classical.choose hEx), Classical.choose_spec hEx⟩)
  have hchain_agree : ∀ {m n : ℕ} (hmn : m ≤ n) (k : ℕ) (hkm : k < m),
      (chain n).1 k (lt_of_lt_of_le hkm hmn) = (chain m).1 k hkm := by
    intro m n hmn
    induction hmn with
    | refl => intro k hkm; rfl
    | @step j hmj ih =>
      intro k hkm
      have hlt : k < j := lt_of_lt_of_le hkm hmj
      have h1 : (chain (j + 1)).1 k (lt_of_lt_of_le hkm (Nat.le_succ_of_le hmj)) =
          (chain j).1 k hlt := by
        change snoc (chain j).1 _ k _ = (chain j).1 k hlt
        dsimp only [snoc]
        rw [dif_pos hlt]
      rw [h1, ih k hkm]
  let g : (k : ℕ) → F k := fun k => (chain (k + 1)).1 k (Nat.lt_succ_self k)
  refine ⟨g, fun N => ?_⟩
  rcases (chain N).2 N le_rfl with ⟨f, hfV, hfEq⟩
  have hfg : (fun k (_ : k < N) => g k) = f := by
    funext k hk
    rw [hfEq k hk]
    exact (hchain_agree hk k (Nat.lt_succ_self k)).symm
  rwa [hfg]

end Erdos1103
