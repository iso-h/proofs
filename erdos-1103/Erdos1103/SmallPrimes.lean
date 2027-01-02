import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import Erdos1103.Defs

namespace Erdos1103

/-- No element of a squarefree-sum set is divisible by p² for any prime p. -/
lemma not_dvd_sq_of_mem_of_sqfree {A : Finset ℕ} {a p : ℕ}
    (hA : HasSquarefreeSums A) (ha : a ∈ A) (hp : p.Prime) :
    ¬ p ^ 2 ∣ a := by
  intro hdvd
  have hsum : p * p ∣ a + a := by
    rw [← sq]
    exact dvd_add hdvd hdvd
  have hunit : IsUnit p := hA a ha a ha p hsum
  exact hp.not_isUnit hunit

/-- No sum a + b of elements in A is divisible by p² for any prime p. -/
lemma not_dvd_sq_add_of_sqfree {A : Finset ℕ} {a b p : ℕ}
    (hA : HasSquarefreeSums A) (ha : a ∈ A) (hb : b ∈ A) (hp : p.Prime) :
    ¬ p ^ 2 ∣ a + b := by
  intro hdvd
  rw [sq] at hdvd
  exact hp.not_isUnit (hA a ha b hb p hdvd)

/-- Residue image of A modulo p². -/
def resModSq (p : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.image (fun a => a % p ^ 2)

/-- Residues in [1, p² - 1] avoiding all -a mod p² for a ∈ A. -/
def allowedResModSq (p : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Ico 1 (p ^ 2)).filter (fun r => p ^ 2 - r ∉ resModSq p A)

/-- For any prime p, resModSq p A lies inside Ico 1 (p²). -/
lemma resModSq_subset_Ico {A : Finset ℕ} {p : ℕ}
    (hA : HasSquarefreeSums A) (hp : p.Prime) :
    resModSq p A ⊆ Finset.Ico 1 (p ^ 2) := by
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
  rw [Finset.mem_Ico]
  refine ⟨?_, Nat.mod_lt a (by positivity)⟩
  by_contra h
  have h0 : a % p ^ 2 = 0 := by omega
  exact not_dvd_sq_of_mem_of_sqfree hA ha hp (Nat.dvd_of_mod_eq_zero h0)

/-- A squarefree-sum set occupies no complementary pair {r, p² - r} mod p². -/
lemma resModSq_disjoint_comp {A : Finset ℕ} {p : ℕ}
    (hA : HasSquarefreeSums A) (hp : p.Prime) :
    Disjoint (resModSq p A) ((resModSq p A).image (fun r => p ^ 2 - r)) := by
  rw [Finset.disjoint_left]
  intro r hr hcomp
  rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hcomp with ⟨s, hs, hsub⟩
  rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩
  have ha_lt : a % p ^ 2 < p ^ 2 := Nat.mod_lt a (by positivity)
  have hb_lt : b % p ^ 2 < p ^ 2 := Nat.mod_lt b (by positivity)
  have hb_pos : 0 < b % p ^ 2 := by
    have := resModSq_subset_Ico hA hp (Finset.mem_image_of_mem _ hb)
    exact (Finset.mem_Ico.mp this).1
  have hsum_eq : a % p ^ 2 + b % p ^ 2 = p ^ 2 := by omega
  have hdvd : p ^ 2 ∣ a + b := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hsum_eq, Nat.mod_self]
  exact not_dvd_sq_add_of_sqfree hA ha hb hp hdvd

/-- Complement map r ↦ p² - r is injective on Ico 1 (p²). -/
lemma comp_injOn_Ico (p : ℕ) :
    Set.InjOn (fun r => p ^ 2 - r) (Finset.Ico 1 (p ^ 2) : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
  omega

/-- Key half-space bound: 2 * |A mod p²| ≤ p² - 1 for every prime p. -/
theorem two_mul_card_resModSq_le {A : Finset ℕ} {p : ℕ}
    (hA : HasSquarefreeSums A) (hp : p.Prime) :
    2 * (resModSq p A).card ≤ p ^ 2 - 1 := by
  set S := resModSq p A
  set T := S.image (fun r => p ^ 2 - r)
  have hS_sub : S ⊆ Finset.Ico 1 (p ^ 2) := resModSq_subset_Ico hA hp
  have hT_sub : T ⊆ Finset.Ico 1 (p ^ 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_Ico.mp (hS_sub hx)
    rw [Finset.mem_Ico]; omega
  have hcardT : T.card = S.card :=
    Finset.card_image_of_injOn ((comp_injOn_Ico p).mono (by exact_mod_cast hS_sub))
  have hdisj : Disjoint S T := resModSq_disjoint_comp hA hp
  have hunion : (S ∪ T).card ≤ (Finset.Ico 1 (p ^ 2)).card :=
    Finset.card_le_card (Finset.union_subset hS_sub hT_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcardT, Nat.card_Ico] at hunion
  omega

/-- Therefore at least half of nonzero residues mod p² remain safe for new elements. -/
theorem two_mul_card_allowedResModSq_ge {A : Finset ℕ} {p : ℕ}
    (hA : HasSquarefreeSums A) (hp : p.Prime) :
    p ^ 2 - 1 ≤ 2 * (allowedResModSq p A).card := by
  set S := resModSq p A
  set T := S.image (fun r => p ^ 2 - r)
  have hS_sub : S ⊆ Finset.Ico 1 (p ^ 2) := resModSq_subset_Ico hA hp
  have hT_sub : T ⊆ Finset.Ico 1 (p ^ 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_Ico.mp (hS_sub hx)
    rw [Finset.mem_Ico]; omega
  have heq : allowedResModSq p A = Finset.Ico 1 (p ^ 2) \ T := by
    ext r
    simp only [allowedResModSq, Finset.mem_filter, Finset.mem_sdiff, T, Finset.mem_image]
    constructor
    · rintro ⟨hr, hnot⟩
      refine ⟨hr, ?_⟩
      rintro ⟨s, hs, hsub⟩
      have hr' := Finset.mem_Ico.mp hr
      have hs' := Finset.mem_Ico.mp (hS_sub hs)
      have hseq : s = p ^ 2 - r := by omega
      exact hnot (hseq ▸ hs)
    · rintro ⟨hr, hnot⟩
      refine ⟨hr, ?_⟩
      intro hmem
      have hr' := Finset.mem_Ico.mp hr
      exact hnot ⟨p ^ 2 - r, hmem, by omega⟩
  have hcardT : T.card = S.card :=
    Finset.card_image_of_injOn ((comp_injOn_Ico p).mono (by exact_mod_cast hS_sub))
  have hbound : 2 * S.card ≤ p ^ 2 - 1 := two_mul_card_resModSq_le hA hp
  rw [heq, Finset.card_sdiff hT_sub, hcardT, Nat.card_Ico]
  omega

/-- Safe residue mod p² guarantees ¬ BadPrime p A x. -/
lemma not_badPrime_of_mem_allowedResModSq {A : Finset ℕ} {p x : ℕ}
    (hp : p.Prime) (hx : x % p ^ 2 ∈ allowedResModSq p A) :
    ¬ BadPrime p A x := by
  simp only [allowedResModSq, Finset.mem_filter, Finset.mem_Ico, resModSq, Finset.mem_image] at hx
  rcases hx with ⟨⟨hx_pos, hx_lt⟩, hnot⟩
  rintro ⟨a, ha, hdvd⟩
  apply hnot
  refine ⟨a, ha, ?_⟩
  have ha_lt : a % p ^ 2 < p ^ 2 := Nat.mod_lt a (by positivity)
  have hmod : (a % p ^ 2 + x % p ^ 2) % p ^ 2 = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hdvd
  omega

end Erdos1103
