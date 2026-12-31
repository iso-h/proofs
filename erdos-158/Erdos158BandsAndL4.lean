/-
  Erdos158BandsAndL4.lean
  Companion formalization for Erdős Problem #158:
    - Theorem 10: Fresh-Band Budget, Cauchy–Schwarz Lower Bound, and Cross-Rectangle Decoupling
    - Fourier L^4–Fiber Identity, B_2[2] Deficit Identity, and Exact Additive Energy of mB + H

  Target: leanprover/lean4:v4.38.0-rc2 + Mathlib
  Status: Verified with Mathlib v4.38.0-rc2 (zero `sorry`s).
-/

import Mathlib

namespace Erdos158BandsAndL4

open Finset
open scoped BigOperators

/-! ### 1. Core Definitions -/

/-- Number of ordered pairs `(a, b) ∈ A × A` with `b = a + d`. -/
def diffCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.2 = p.1 + d)).card

/-- Number of ordered pairs `(a, b) ∈ A × A` with `a + b = n`. -/
def sumCount (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)).card

/-- Discrete additive energy `|{(a, b, c, d) ∈ A^4 : a + b = c + d}|`. -/
def additiveEnergy (A : Finset ℕ) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

/-- Finite set of all sums `a + b` with `a, b ∈ A`. -/
def sumSet (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image (fun p => p.1 + p.2)

/-- Diagonal sums `{2 * a : a ∈ A}`. -/
def diagSums (A : Finset ℕ) : Finset ℕ :=
  A.image (fun a => 2 * a)

/-- Non-diagonal sums with unique unordered pair (`sumCount A n = 2`). -/
def U1Sums (A : Finset ℕ) : Finset ℕ :=
  (sumSet A \ diagSums A).filter (fun n => sumCount A n = 2)

/-- Finite `B_2[2]` predicate in ordered representation form:
every diagonal sum `2a` (`a ∈ A`) has at most 3 ordered representations,
and every non-diagonal sum has at most 4 ordered representations. -/
def IsB22 (A : Finset ℕ) : Prop :=
  (∀ n ∈ diagSums A, sumCount A n ≤ 3) ∧
  (∀ n ∉ diagSums A, sumCount A n ≤ 4)

/-- Finite Sidon (`B_2[1]`) predicate. -/
def IsSidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Sum of linear difference counts over a band `B`. -/
def bandLin (A B : Finset ℕ) : ℕ :=
  ∑ d ∈ B, diffCount A d

/-- Sum of quadratic difference pairs `C(r_d(A), 2)` over a band `B`. -/
def bandQuad (A B : Finset ℕ) : ℕ :=
  ∑ d ∈ B, (diffCount A d).choose 2

/-- Fresh dyadic band `[2^(r - 2), 2^(r - 1))`. -/
def dyadicBand (r : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (r - 2)) (2 ^ (r - 1))

/-! ### 2. Basic Identities for `sumCount` and `diffCount` -/

lemma sum_sumCount_eq_card_sq (A : Finset ℕ) :
    ∑ n ∈ sumSet A, sumCount A n = A.card ^ 2 := by
  have h := Finset.card_eq_sum_card_image (fun p : ℕ × ℕ => p.1 + p.2) (A ×ˢ A)
  rw [Finset.card_product, ← sq] at h
  simpa [sumSet, sumCount] using h.symm

lemma sum_sumCount_sq_eq_additiveEnergy (A : Finset ℕ) :
    ∑ n ∈ sumSet A, (sumCount A n) ^ 2 = additiveEnergy A := by
  classical
  unfold additiveEnergy sumCount
  have hpart :
      ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2) =
        (sumSet A).biUnion (fun n =>
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = n)) ×ˢ
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = n))) := by
    ext ⟨p, q⟩
    simp only [mem_filter, mem_product, mem_biUnion, sumSet, mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨hp, hq⟩, heq⟩
      refine ⟨p.1 + p.2, ⟨p.1, p.2, hp, rfl⟩, ⟨hp, rfl⟩, ⟨hq, heq.symm⟩⟩
    · rintro ⟨n, _, ⟨hp, hpn⟩, ⟨hq, hqn⟩⟩
      exact ⟨⟨hp, hq⟩, hpn.trans hqn.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.card_product, ← sq]
  · intro n _ m _ hnm
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ hp hm
    simp only [mem_product, mem_filter] at hp hm
    exact hnm (hp.1.2.symm.trans hm.1.2)

lemma sum_diffCount_sq_eq_pos_quads (A D : Finset ℕ)
    (hD : ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∈ D) (h0 : 0 ∉ D) :
    ∑ d ∈ D, (diffCount A d) ^ 2 =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.2.1 < q.1.1 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  classical
  unfold diffCount
  have hbij :
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
          (fun q => q.2.1 < q.1.1 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
        (D.biUnion (fun d =>
          ((A ×ˢ A).filter (fun p => p.2 = p.1 + d)) ×ˢ
          ((A ×ˢ A).filter (fun p => p.2 = p.1 + d)))).card := by
    refine Finset.card_bij (fun q _ => ((q.2.1, q.1.1), (q.1.2, q.2.2))) ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ hq
      simp only [mem_filter, mem_product, mem_biUnion] at hq ⊢
      rcases hq with ⟨⟨⟨ha, hb⟩, ⟨hc, he⟩⟩, hca, heq⟩
      exact ⟨a - c, hD c hc a ha hca, ⟨⟨hc, ha⟩, by omega⟩, ⟨⟨hb, he⟩, by omega⟩⟩
    · rintro ⟨⟨a₁, b₁⟩, ⟨c₁, e₁⟩⟩ _ ⟨⟨a₂, b₂⟩, ⟨c₂, e₂⟩⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · rintro ⟨⟨c, a⟩, ⟨b, e⟩⟩ hq
      simp only [mem_biUnion, mem_product, mem_filter] at hq
      rcases hq with ⟨d, hd, ⟨⟨hc, ha⟩, h1⟩, ⟨⟨hb, he⟩, h2⟩⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hd))
      refine ⟨((a, b), (c, e)), ?_, rfl⟩
      simp only [mem_filter, mem_product]
      exact ⟨⟨⟨ha, hb⟩, ⟨hc, he⟩⟩, by omega, by omega⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_product, ← sq]
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ h1 h2
    simp only [mem_product, mem_filter] at h1 h2
    omega

/-- **Discrete Fourier `L^4`–Fiber Identity** (Parseval on `|f|^4` vs `|f|^2`):
for every finite set `A ⊆ ℕ` and any finite set `D` containing all positive differences of `A`
(with `0 ∉ D`),
`∑ n ∈ sumSet A, (sumCount A n)^2 = A.card^2 + 2 * ∑ d ∈ D, (diffCount A d)^2`. -/
theorem fourier_L4_fiber_identity (A D : Finset ℕ)
    (hD : ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∈ D) (h0 : 0 ∉ D) :
    ∑ n ∈ sumSet A, (sumCount A n) ^ 2 =
      A.card ^ 2 + 2 * ∑ d ∈ D, (diffCount A d) ^ 2 := by
  classical
  rw [sum_sumCount_sq_eq_additiveEnergy, sum_diffCount_sq_eq_pos_quads A D hD h0]
  unfold additiveEnergy
  set Q := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  set Qeq := Q.filter (fun q => q.2.1 = q.1.1)
  set Qgt := Q.filter (fun q => q.2.1 < q.1.1)
  set Qlt := Q.filter (fun q => q.1.1 < q.2.1)
  have hQgt_eq : Qgt = ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.2.1 < q.1.1 ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2) := by
    ext q
    simp only [Qgt, Q, mem_filter]
    tauto
  have hcard_eq : Qeq.card = A.card ^ 2 := by
    have : Qeq = (A ×ˢ A).image (fun p => (p, p)) := by
      ext ⟨⟨a, b⟩, ⟨c, e⟩⟩
      simp only [Qeq, Q, mem_filter, mem_product, mem_image]
      constructor
      · rintro ⟨⟨⟨⟨ha, hb⟩, ⟨_, _⟩⟩, heq⟩, hca⟩
        exact ⟨(a, b), ⟨ha, hb⟩, by change a + b = c + e at heq; change c = a at hca; exact Prod.ext rfl (Prod.ext hca.symm (show b = e by omega))⟩
      · rintro ⟨⟨a', b'⟩, ⟨ha', hb'⟩, h⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨⟨ha', hb'⟩, ⟨ha', hb'⟩⟩, rfl⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun p₁ p₂ h => (Prod.mk.inj h).1),
      Finset.card_product, sq]
  have hcard_symm : Qlt.card = Qgt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · rintro ⟨p, r⟩ hq
      simp only [Qlt, Qgt, Q, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩
    · rintro ⟨p₁, r₁⟩ _ ⟨p₂, r₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨p, r⟩ hq
      refine ⟨(r, p), ?_, rfl⟩
      simp only [Qlt, Qgt, Q, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩
  have hpart : Q = Qeq ∪ (Qgt ∪ Qlt) := by
    ext q
    simp only [Qeq, Qgt, Qlt, mem_union, mem_filter]
    constructor
    · intro hq
      rcases lt_trichotomy q.2.1 q.1.1 with h | h | h
      · exact Or.inr (Or.inl ⟨hq, h⟩)
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr (Or.inr ⟨hq, h⟩)
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hd1 : Disjoint Qeq (Qgt ∪ Qlt) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Qeq, Qgt, Qlt, mem_union, mem_filter] at h1 h2
    rcases h2 with h2 | h2 <;> omega
  have hd2 : Disjoint Qgt Qlt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Qgt, Qlt, mem_filter] at h1 h2
    omega
  rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    hcard_eq, hcard_symm, ← hQgt_eq]
  ring

/-! ### 3. `B_2[2]` Deficit Identity -/

/-- Exact parity of `sumCount A n` modulo 2:
`sumCount A n` is odd iff `n ∈ diagSums A`. -/
lemma sumCount_odd_iff_diag (A : Finset ℕ) (n : ℕ) :
    Odd (sumCount A n) ↔ n ∈ diagSums A := by
  classical
  set S := (A ×ˢ A).filter (fun p => p.1 + p.2 = n)
  set Sdiag := S.filter (fun p => p.1 = p.2)
  set Soff := S.filter (fun p => p.1 ≠ p.2)
  have hS : S.card = Sdiag.card + Soff.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.1 = p.2)
    simpa [Sdiag, Soff] using this.symm
  have hSoff_even : Even Soff.card := by
    set Slt := Soff.filter (fun p => p.1 < p.2)
    set Sgt := Soff.filter (fun p => p.2 < p.1)
    have hsplit : Soff.card = Slt.card + Sgt.card := by
      have hpart : Soff = Slt ∪ Sgt := by
        ext p; simp only [Slt, Sgt, Soff, mem_union, mem_filter]
        constructor
        · rintro ⟨hp, hne⟩
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨⟨hp, hne⟩, h⟩
          · exact Or.inr ⟨⟨hp, hne⟩, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Slt, Sgt, mem_filter] at h1 h2; omega
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    have hbij : Sgt.card = Slt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h; simp only [Sgt, Slt, Soff, S, mem_filter, mem_product] at h ⊢
        exact ⟨⟨⟨⟨h.1.1.1.2, h.1.1.1.1⟩, by omega⟩, by omega⟩, h.2⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · rintro ⟨a, b⟩ h; refine ⟨(b, a), ?_, rfl⟩
        simp only [Sgt, Slt, Soff, S, mem_filter, mem_product] at h ⊢
        exact ⟨⟨⟨⟨h.1.1.1.2, h.1.1.1.1⟩, by omega⟩, by omega⟩, h.2⟩
    exact ⟨Slt.card, by omega⟩
  have hdiag_card : Sdiag.card = if n ∈ diagSums A then 1 else 0 := by
    by_cases hn : n ∈ diagSums A
    · rw [ite_eq_left hn]
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      have : Sdiag = {(a, a)} := by
        ext ⟨x, y⟩
        simp only [Sdiag, S, mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hxy⟩, rfl⟩; omega
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨ha, ha⟩, by ring⟩, rfl⟩
      rw [this, Finset.card_singleton]
    · rw [ite_eq_right hn]
      have : Sdiag = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨x, y⟩ h
        simp only [Sdiag, S, mem_filter, mem_product] at h
        apply hn
        exact Finset.mem_image.mpr ⟨x, h.1.1.1, by omega⟩
      rw [this, Finset.card_empty]
  unfold sumCount
  rw [hS, hdiag_card]
  rcases hSoff_even with ⟨k, hk⟩
  by_cases hn : n ∈ diagSums A
  · simp [hn, hk, Odd]
    exact ⟨k, by omega⟩
  · simp only [hn, ↓reduceIte, zero_add, iff_false]
    rw [Nat.not_odd_iff_even]
    exact ⟨k, hk⟩

/-- **Exact `B_2[2]` Fourier Deficit Identity:**
for every finite `B_2[2]` set `A ⊆ ℕ`,
`∑ n ∈ sumSet A, (sumCount A n)^2 + 4 * (U1Sums A).card + 3 * A.card = 4 * A.card^2`. -/
theorem b22_fourier_deficit_identity (A : Finset ℕ) (hA : IsB22 A) :
    ∑ n ∈ sumSet A, (sumCount A n) ^ 2 + 4 * (U1Sums A).card + 3 * A.card =
      4 * A.card ^ 2 := by
  classical
  have hle4 : ∀ n ∈ sumSet A, sumCount A n ≤ 4 := by
    intro n _
    by_cases hn : n ∈ diagSums A
    · exact le_trans (hA.1 n hn) (by norm_num)
    · exact hA.2 n hn
  have hsum_split :
      ∑ n ∈ sumSet A, (sumCount A n) ^ 2 +
        ∑ n ∈ sumSet A, sumCount A n * (4 - sumCount A n) =
      4 * A.card ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ n ∈ sumSet A, ((sumCount A n) ^ 2 + sumCount A n * (4 - sumCount A n)) =
        ∑ n ∈ sumSet A, 4 * sumCount A n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have h := hle4 n hn
      rw [sq, ← Nat.mul_add, Nat.add_sub_cancel' h, mul_comm]
    rw [hcongr, ← Finset.mul_sum, sum_sumCount_eq_card_sq]
  have hdef :
      ∑ n ∈ sumSet A, sumCount A n * (4 - sumCount A n) =
        4 * (U1Sums A).card + 3 * A.card := by
    have hsub : diagSums A ⊆ sumSet A := by
      intro n hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_image.mpr ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩, by ring⟩
    have hdiag_card : (diagSums A).card = A.card :=
      Finset.card_image_of_injective A (fun a b h => by omega)
    rw [← Finset.sum_sdiff hsub]
    have hdiag_sum :
        ∑ n ∈ diagSums A, sumCount A n * (4 - sumCount A n) = 3 * A.card := by
      calc ∑ n ∈ diagSums A, sumCount A n * (4 - sumCount A n)
          = ∑ _n ∈ diagSums A, 3 := by
              refine Finset.sum_congr rfl fun n hn => ?_
              have hodd := (sumCount_odd_iff_diag A n).mpr hn
              have hle3 := hA.1 n hn
              rcases hodd with ⟨k, hk⟩
              have hk' : k = 0 ∨ k = 1 := by omega
              rcases hk' with rfl | rfl <;> simp [hk]
        _ = 3 * (diagSums A).card := by simp [mul_comm]
        _ = 3 * A.card := by rw [hdiag_card]
    have hnon_sum :
        ∑ n ∈ sumSet A \ diagSums A, sumCount A n * (4 - sumCount A n) =
          4 * (U1Sums A).card := by
      have : ∀ n ∈ sumSet A \ diagSums A,
          sumCount A n * (4 - sumCount A n) = if sumCount A n = 2 then 4 else 0 := by
        intro n hn
        have hnot : n ∉ diagSums A := (Finset.mem_sdiff.mp hn).2
        have heven : Even (sumCount A n) :=
          Nat.not_odd_iff_even.mp (mt (sumCount_odd_iff_diag A n).mp hnot)
        have hle := hA.2 n hnot
        rcases heven with ⟨k, hk⟩
        by_cases h2 : sumCount A n = 2
        · simp [h2]
        · rw [ite_eq_right h2]
          have hk' : k = 0 ∨ k = 2 := by omega
          rcases hk' with rfl | rfl <;> simp [hk]
      rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      simp [U1Sums, mul_comm]
    rw [hnon_sum, hdiag_sum]
  omega

/-- Universal `L^4` upper bound for finite `B_2[2]` sets:
`∑ n ∈ sumSet A, (sumCount A n)^2 + 3 * A.card ≤ 4 * A.card^2`. -/
theorem b22_L4_cap (A : Finset ℕ) (hA : IsB22 A) :
    ∑ n ∈ sumSet A, (sumCount A n) ^ 2 + 3 * A.card ≤ 4 * A.card ^ 2 := by
  have h := b22_fourier_deficit_identity A hA
  omega

/-! ### 4. Theorem 10: Fresh-Band Budget, Cauchy–Schwarz Lower Bound, and Decoupling -/

lemma sum_diffCount_eq_choose_two (A D : Finset ℕ)
    (hD : ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∈ D) (h0 : 0 ∉ D) :
    ∑ d ∈ D, diffCount A d = A.card.choose 2 := by
  classical
  set P := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have hcardP : P.card = A.card.choose 2 := by
    rw [← Finset.card_powersetCard 2 A]
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [P, mem_filter, mem_product] at hp
      exact Finset.mem_powersetCard.mpr ⟨by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp.1.1
        · exact hp.1.2,
        Finset.card_pair (ne_of_lt hp.2)⟩
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [P, mem_filter, mem_product] at h1 h2
      have ha : a₁ ∈ ({a₂, b₂} : Finset ℕ) := heq ▸ by simp
      have hb : b₁ ∈ ({a₂, b₂} : Finset ℕ) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
    · intro s hs
      obtain ⟨hsA, hscard⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hscard
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [P, mem_filter, mem_product]
        exact ⟨⟨hsA (by simp), hsA (by simp)⟩, hlt⟩
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp only [P, mem_filter, mem_product]
        exact ⟨⟨hsA (by simp), hsA (by simp)⟩, hgt⟩
  have hpart : P = D.biUnion (fun d => (A ×ˢ A).filter (fun p => p.2 = p.1 + d)) := by
    ext ⟨a, b⟩
    simp only [P, mem_filter, mem_product, mem_biUnion]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt⟩
      exact ⟨b - a, hD a ha b hb hlt, ⟨ha, hb⟩, by omega⟩
    · rintro ⟨d, hd, ⟨ha, hb⟩, heq⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hd))
      exact ⟨⟨ha, hb⟩, by omega⟩
  rw [← hcardP, hpart, Finset.card_biUnion]
  · rfl
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [mem_filter] at h1 h2
    omega

/-- **Theorem 10(a) — Global `L^2` Difference Cap:**
for every finite `B_2[2]` set `A ⊆ ℕ` and any `D : Finset ℕ` with `0 ∉ D`,
`∑ d ∈ D, (diffCount A d)^2 ≤ 3 * A.card.choose 2`. -/
theorem theorem10_global_L2_diff_bound (A D : Finset ℕ) (hA : IsB22 A) (h0 : 0 ∉ D) :
    ∑ d ∈ D, (diffCount A d) ^ 2 ≤ 3 * A.card.choose 2 := by
  classical
  set Dsup := ((A ×ˢ A).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)
  set D' := D ∪ Dsup
  have h0' : 0 ∉ D' := by
    simp only [D', Dsup, mem_union, mem_image, mem_filter, mem_product, not_or, not_exists,
      not_and]
    refine ⟨h0, ?_⟩
    rintro ⟨a, b⟩ _ hlt
    omega
  have hD' : ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∈ D' := by
    intro a ha b hb hlt
    exact Finset.mem_union_right D
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩, rfl⟩)
  have hL4 := fourier_L4_fiber_identity A D' hD' h0'
  have hcap := b22_L4_cap A hA
  have hmono : ∑ d ∈ D, (diffCount A d) ^ 2 ≤ ∑ d ∈ D', (diffCount A d) ^ 2 :=
    Finset.sum_le_sum_of_subset (Finset.subset_union_left)
  have hchoose : 2 * A.card.choose 2 = A.card * (A.card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd]
  have hsq : A.card ^ 2 = A.card * (A.card - 1) + A.card := by
    cases A.card with
    | zero => simp
    | succ k => simp [sq]; ring
  omega

/-- **Theorem 10(b) — Global Quadratic Difference Budget:**
for every finite `B_2[2]` set `A ⊆ ℕ` and any `D : Finset ℕ` with `0 ∉ D`,
`∑ d ∈ D, (diffCount A d).choose 2 ≤ A.card.choose 2`. -/
theorem theorem10_global_quad_budget (A D : Finset ℕ) (hA : IsB22 A) (h0 : 0 ∉ D) :
    ∑ d ∈ D, (diffCount A d).choose 2 ≤ A.card.choose 2 := by
  classical
  set Dsup := ((A ×ˢ A).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)
  set D' := D ∪ Dsup
  have h0' : 0 ∉ D' := by
    simp only [D', Dsup, mem_union, mem_image, mem_filter, mem_product, not_or, not_exists,
      not_and]
    refine ⟨h0, ?_⟩
    rintro ⟨a, b⟩ _ hlt
    omega
  have hD' : ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∈ D' := by
    intro a ha b hb hlt
    exact Finset.mem_union_right D
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩, rfl⟩)
  have hL2 := theorem10_global_L2_diff_bound A D' hA h0'
  have hlin := sum_diffCount_eq_choose_two A D' hD' h0'
  have hident :
      2 * (∑ d ∈ D', (diffCount A d).choose 2) + ∑ d ∈ D', diffCount A d =
        ∑ d ∈ D', (diffCount A d) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hc := Nat.choose_two_right (diffCount A d)
    cases h : diffCount A d with
    | zero => simp
    | succ k =>
      have hc' : (k + 1).choose 2 = (k + 1) * k / 2 := by simpa [h] using hc
      have heven : 2 ∣ (k + 1) * k := Nat.even_mul_pred_self (k + 1) |> Even.two_dvd
      have hmul : 2 * (k + 1).choose 2 = (k + 1) * k := by
        rw [hc', Nat.mul_div_cancel' heven]
      rw [hmul]; ring
  have hmono :
      ∑ d ∈ D, (diffCount A d).choose 2 ≤ ∑ d ∈ D', (diffCount A d).choose 2 :=
    Finset.sum_le_sum_of_subset Finset.subset_union_left
  omega

/-- **Theorem 10(c) — Disjoint-Band Summability:**
for any pairwise disjoint family of bands `B : ι → Finset ℕ` with `0 ∉ B i`,
`∑ i ∈ I, bandQuad A (B i) ≤ A.card.choose 2`. -/
theorem theorem10_disjoint_band_budget {ι : Type*} [DecidableEq ι]
    (A : Finset ℕ) (I : Finset ι) (B : ι → Finset ℕ) (hA : IsB22 A)
    (hdisj : (I : Set ι).PairwiseDisjoint B)
    (h0 : ∀ i ∈ I, 0 ∉ B i) :
    ∑ i ∈ I, bandQuad A (B i) ≤ A.card.choose 2 := by
  classical
  unfold bandQuad
  rw [← Finset.sum_biUnion hdisj]
  refine theorem10_global_quad_budget A (I.biUnion B) hA ?_
  simp only [mem_biUnion, not_exists, not_and]
  exact h0

lemma dyadicBand_not_zero (r : ℕ) : 0 ∉ dyadicBand r := by
  simp only [dyadicBand, Finset.mem_Ico, not_and, not_lt]
  intro h
  have : 1 ≤ 2 ^ (r - 2) := Nat.one_le_two_pow
  omega

lemma dyadicBand_pairwiseDisjoint (I : Finset ℕ) (hI : ∀ r ∈ I, 2 ≤ r) :
    (I : Set ℕ).PairwiseDisjoint dyadicBand := by
  intro r hr s hs hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro d hdr hds
  simp only [dyadicBand, Finset.mem_Ico] at hdr hds
  have hr2 : 2 ≤ r := hI r hr
  have hs2 : 2 ≤ s := hI s hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (r - 1) ≤ 2 ^ (s - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 2 ^ (s - 1) ≤ 2 ^ (r - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- Dyadic specialization of Theorem 10(c) across `r ∈ Icc 2 R`. -/
theorem theorem10_dyadic_band_budget (A : Finset ℕ) (R : ℕ) (hA : IsB22 A) :
    ∑ r ∈ Finset.Icc 2 R, bandQuad A (dyadicBand r) ≤ A.card.choose 2 := by
  refine theorem10_disjoint_band_budget A (Finset.Icc 2 R) dyadicBand hA ?_ ?_
  · exact dyadicBand_pairwiseDisjoint _ (fun r hr => (Finset.mem_Icc.mp hr).1)
  · exact fun r _ => dyadicBand_not_zero r

/-- Monotonicity of `bandQuad` under subset inclusion `A₁ ⊆ A₂`. -/
lemma bandQuad_mono {A₁ A₂ B : Finset ℕ} (hsub : A₁ ⊆ A₂) :
    bandQuad A₁ B ≤ bandQuad A₂ B := by
  refine Finset.sum_le_sum fun d _ => ?_
  refine Nat.choose_le_choose 2 ?_
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hsub hsub))

private lemma nat_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        2 * ((s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    calc ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i ∈ s, ((s.card : ℤ) * (f i : ℤ) ^ 2 -
            2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) + ∑ j ∈ s, (f j : ℤ) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 2 * ((s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
            ring
  have hint : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hint

/-- **Theorem 10(d) — Cauchy–Schwarz Band Lower Bound (cleared-denominator `ℕ` form):**
`bandLin A B ^ 2 ≤ B.card * (2 * bandQuad A B + bandLin A B)`. -/
theorem theorem10_band_cauchy_schwarz (A B : Finset ℕ) :
    (bandLin A B) ^ 2 ≤ B.card * (2 * bandQuad A B + bandLin A B) := by
  have hcs : (∑ d ∈ B, diffCount A d) ^ 2 ≤ B.card * ∑ d ∈ B, (diffCount A d) ^ 2 :=
    nat_sq_sum_le_card_mul_sum_sq B (diffCount A)
  have hident : 2 * bandQuad A B + bandLin A B = ∑ d ∈ B, (diffCount A d) ^ 2 := by
    unfold bandQuad bandLin
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hc := Nat.choose_two_right (diffCount A d)
    cases h : diffCount A d with
    | zero => simp
    | succ k =>
      have hc' : (k + 1).choose 2 = (k + 1) * k / 2 := by simpa [h] using hc
      have heven : 2 ∣ (k + 1) * k := Nat.even_mul_pred_self (k + 1) |> Even.two_dvd
      have hmul : 2 * (k + 1).choose 2 = (k + 1) * k := by
        rw [hc', Nat.mul_div_cancel' heven]
      rw [hmul]; ring
  rw [hident]
  exact hcs

/-- **Theorem 10(e) — Fresh-Band Cross-Rectangle Decoupling:**
if `A₁ ⊆ [0, N₁]` and every `d ∈ B` satisfies `N₁ < d`, then `diffCount A₁ d = 0`
on `B`, and hence `∑ d ∈ B, diffCount A₁ d * diffCount A₂ d = 0`. -/
theorem theorem10_fresh_band_decoupling (A₁ A₂ B : Finset ℕ) (N₁ : ℕ)
    (hA₁ : ∀ a ∈ A₁, a ≤ N₁) (hB : ∀ d ∈ B, N₁ < d) :
    ∑ d ∈ B, diffCount A₁ d * diffCount A₂ d = 0 := by
  refine Finset.sum_eq_zero fun d hd => ?_
  have hzero : diffCount A₁ d = 0 := by
    unfold diffCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product] at h
    have hb := hA₁ b h.1.2
    have hgt := hB d hd
    omega
  simp [hzero]

/-- Fresh-band specialization for `B = Ico (N₂ / 4) (N₂ / 2)` when `4 * (N₁ + 1) ≤ N₂`.
(Note: strict `4 * N₁ < N₂` allows `N₂ = 4 * N₁ + 1`, where `N₂ / 4 = N₁`.) -/
theorem theorem10_fresh_dyadic_decoupling (A₁ A₂ : Finset ℕ) (N₁ N₂ : ℕ)
    (hA₁ : ∀ a ∈ A₁, a ≤ N₁) (hscale : 4 * (N₁ + 1) ≤ N₂) :
    ∑ d ∈ Finset.Ico (N₂ / 4) (N₂ / 2), diffCount A₁ d * diffCount A₂ d = 0 := by
  refine theorem10_fresh_band_decoupling A₁ A₂ _ N₁ hA₁ ?_
  intro d hd
  have hlo : N₂ / 4 ≤ d := (Finset.mem_Ico.mp hd).1
  omega

/-! ### 5. Exact Additive Energy (`L^4` Norm) of `mB + H` -/

/-- Exact additive energy of any finite Sidon set `S`:
`E(S) = 2 * |S|^2 - |S|`, stated in `ℕ` as `E(S) + |S| = 2 * |S|^2`. -/
theorem sidon_additiveEnergy (S : Finset ℕ) (hS : IsSidon S) :
    additiveEnergy S + S.card = 2 * S.card ^ 2 := by
  classical
  unfold additiveEnergy
  set Q := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  set Q1 := (S ×ˢ S).image (fun p => (p, p))
  set Q2 := (S ×ˢ S).image (fun p => (p, (p.2, p.1)))
  have hQ_eq : Q = Q1 ∪ Q2 := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Q, Q1, Q2, mem_filter, mem_product, mem_union, mem_image]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, heq⟩
      rcases hS a ha b hb c hc d hd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      · exact Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro (⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩)
      · simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨hx, hy⟩, ⟨hx, hy⟩⟩, rfl⟩
      · simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨hx, hy⟩, ⟨hy, hx⟩⟩, add_comm x y⟩
  have hQ1_card : Q1.card = S.card ^ 2 := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => (Prod.mk.inj h).1),
      Finset.card_product, sq]
  have hQ2_card : Q2.card = S.card ^ 2 := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => (Prod.mk.inj h).1),
      Finset.card_product, sq]
  have hinter : Q1 ∩ Q2 = S.image (fun a => ((a, a), (a, a))) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Q1, Q2, mem_inter, mem_image, mem_product]
    constructor
    · rintro ⟨⟨⟨x, y⟩, ⟨hx, _⟩, h1⟩, ⟨⟨x', y'⟩, _, h2⟩⟩
      simp only [Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨⟨hxa, hyb⟩, ⟨hxc, hyd⟩⟩
      rcases h2 with ⟨⟨hax', hby'⟩, ⟨hay', hbx'⟩⟩
      have hab : b = a := by omega
      refine ⟨a, hxa ▸ hx, ?_⟩
      simp only [Prod.mk.injEq]
      exact ⟨⟨trivial, hab.symm⟩, ⟨hxa.symm.trans hxc, (hyb.trans hab).symm.trans hyd⟩⟩
    · rintro ⟨x, hx, h⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact ⟨⟨(x, x), ⟨hx, hx⟩, rfl⟩, ⟨(x, x), ⟨hx, hx⟩, rfl⟩⟩
  have hinter_card : (Q1 ∩ Q2).card = S.card := by
    rw [hinter, Finset.card_image_of_injective S (fun a b h => by
      simp only [Prod.mk.injEq] at h; exact h.1.1)]
  have hinc := Finset.card_union_add_card_inter Q1 Q2
  rw [← hQ_eq, hQ1_card, hQ2_card, hinter_card] at hinc
  omega

/-- Product set `mB + H = {m * b + h : b ∈ B, h ∈ H}`. -/
def prodSet (m : ℕ) (B H : Finset ℕ) : Finset ℕ :=
  (B ×ˢ H).image (fun p => m * p.1 + p.2)

/-- No-carry injectivity of `(b, h) ↦ m * b + h` when `∀ h ∈ H, h < m`. -/
lemma prodSet_card (m : ℕ) (B H : Finset ℕ) (hH : ∀ h ∈ H, h < m) :
    (prodSet m B H).card = B.card * H.card := by
  unfold prodSet
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_product B H
  · rintro ⟨b₁, h₁⟩ hp₁ ⟨b₂, h₂⟩ hp₂ heq
    dsimp only at heq
    have hh₁ : h₁ < m := hH h₁ (Finset.mem_product.mp hp₁).2
    have hh₂ : h₂ < m := hH h₂ (Finset.mem_product.mp hp₂).2
    have hb : b₁ = b₂ := by
      have hdiv := congrArg (· / m) heq
      have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le h₁) hh₁
      simp [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hh₁, Nat.div_eq_of_lt hh₂] at hdiv
      exact hdiv
    subst hb
    exact Prod.ext rfl (by omega)

/-- **Exact Additive Energy (`L^4` Norm) of `mB + H`:**
if `B` and `H` are finite Sidon sets and `∀ h ∈ H, 2 * h < m` (no carries in pairwise sums),
then `E(mB + H) = E(B) * E(H)`, and hence in `ℕ`
`E(mB + H) + (2*|B|^2*|H| + 2*|B|*|H|^2) = 4*|B|^2*|H|^2 + |B|*|H|`.
Dividing by `(|B| * |H|)^2` gives `(2 - 1/|B|)(2 - 1/|H|) → 4 - 2/|H|` as `|B| → ∞`. -/
theorem prodSet_additiveEnergy_mul (m : ℕ) (B H : Finset ℕ)
    (hcarry : ∀ h ∈ H, 2 * h < m) :
    additiveEnergy (prodSet m B H) = additiveEnergy B * additiveEnergy H := by
  classical
  have hlt : ∀ h ∈ H, h < m := fun h hh => by have := hcarry h hh; omega
  by_cases hne : H.Nonempty
  swap
  · simp only [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne, prodSet, additiveEnergy]
  have hmpos : 0 < m := by
    obtain ⟨h, hh⟩ := hne
    have := hlt h hh; omega
  have split_eq : ∀ {x x' y y' : ℕ}, y < m → y' < m →
      m * x + y = m * x' + y' → x = x' ∧ y = y' := by
    intro x x' y y' hy hy' h
    have hdiv := congrArg (· / m) h
    simp [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hy'] at hdiv
    refine ⟨hdiv, ?_⟩
    rw [hdiv] at h
    omega
  unfold additiveEnergy
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun (q : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) _ =>
      ((m * q.1.1.1 + q.2.1.1, m * q.1.1.2 + q.2.1.2),
       (m * q.1.2.1 + q.2.2.1, m * q.1.2.2 + q.2.2.2))) ?_ ?_ ?_
  · rintro ⟨⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩⟩ hq
    simp only [mem_product, mem_filter] at hq ⊢
    rcases hq with ⟨⟨⟨⟨hb₁, hb₂⟩, ⟨hb₃, hb₄⟩⟩, hbeq⟩, ⟨⟨⟨hh₁, hh₂⟩, ⟨hh₃, hh₄⟩⟩, hheq⟩⟩
    refine ⟨⟨⟨Finset.mem_image.mpr ⟨(b₁, h₁), Finset.mem_product.mpr ⟨hb₁, hh₁⟩, rfl⟩,
              Finset.mem_image.mpr ⟨(b₂, h₂), Finset.mem_product.mpr ⟨hb₂, hh₂⟩, rfl⟩⟩,
             ⟨Finset.mem_image.mpr ⟨(b₃, h₃), Finset.mem_product.mpr ⟨hb₃, hh₃⟩, rfl⟩,
              Finset.mem_image.mpr ⟨(b₄, h₄), Finset.mem_product.mpr ⟨hb₄, hh₄⟩, rfl⟩⟩⟩, ?_⟩
    have hm := congrArg (m * ·) hbeq
    linarith
  · rintro ⟨⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩⟩ hq₁
           ⟨⟨⟨b₁', b₂'⟩, ⟨b₃', b₄'⟩⟩, ⟨⟨h₁', h₂'⟩, ⟨h₃', h₄'⟩⟩⟩ hq₂ heq
    simp only [mem_product, mem_filter] at hq₁ hq₂
    rcases hq₁ with ⟨_, ⟨⟨⟨hh₁, hh₂⟩, ⟨hh₃, hh₄⟩⟩, _⟩⟩
    rcases hq₂ with ⟨_, ⟨⟨⟨hh₁', hh₂'⟩, ⟨hh₃', hh₄'⟩⟩, _⟩⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩
    obtain ⟨hb1, heh1⟩ := split_eq (hlt _ hh₁) (hlt _ hh₁') e1
    obtain ⟨hb2, heh2⟩ := split_eq (hlt _ hh₂) (hlt _ hh₂') e2
    obtain ⟨hb3, heh3⟩ := split_eq (hlt _ hh₃) (hlt _ hh₃') e3
    obtain ⟨hb4, heh4⟩ := split_eq (hlt _ hh₄) (hlt _ hh₄') e4
    subst hb1 hb2 hb3 hb4 heh1 heh2 heh3 heh4
    rfl
  · rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ hq
    simp only [mem_filter, mem_product] at hq
    rcases hq with ⟨⟨⟨ha₁, ha₂⟩, ⟨ha₃, ha₄⟩⟩, heq⟩
    unfold prodSet at ha₁ ha₂ ha₃ ha₄
    obtain ⟨⟨b₁, h₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨⟨b₂, h₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp ha₂
    obtain ⟨⟨b₃, h₃⟩, hp₃, rfl⟩ := Finset.mem_image.mp ha₃
    obtain ⟨⟨b₄, h₄⟩, hp₄, rfl⟩ := Finset.mem_image.mp ha₄
    obtain ⟨hb₁, hh₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hb₂, hh₂⟩ := Finset.mem_product.mp hp₂
    obtain ⟨hb₃, hh₃⟩ := Finset.mem_product.mp hp₃
    obtain ⟨hb₄, hh₄⟩ := Finset.mem_product.mp hp₄
    have hs1 : h₁ + h₂ < m := by
      have c1 := hcarry h₁ hh₁; have c2 := hcarry h₂ hh₂; omega
    have hs2 : h₃ + h₄ < m := by
      have c3 := hcarry h₃ hh₃; have c4 := hcarry h₄ hh₄; omega
    have hrearr : m * (b₁ + b₂) + (h₁ + h₂) = m * (b₃ + b₄) + (h₃ + h₄) := by linarith
    have hbeq : b₁ + b₂ = b₃ + b₄ := by
      have hdiv := congrArg (· / m) hrearr
      simp [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hs1, Nat.div_eq_of_lt hs2] at hdiv
      exact hdiv
    have hheq : h₁ + h₂ = h₃ + h₄ := by rw [hbeq] at hrearr; omega
    refine ⟨(((b₁, b₂), (b₃, b₄)), ((h₁, h₂), (h₃, h₄))), ?_, rfl⟩
    simp only [mem_product, mem_filter]
    exact ⟨⟨⟨⟨hb₁, hb₂⟩, ⟨hb₃, hb₄⟩⟩, hbeq⟩, ⟨⟨⟨hh₁, hh₂⟩, ⟨hh₃, hh₄⟩⟩, hheq⟩⟩

/-- Closed form of the `L^4` norm of `mB + H` for finite Sidon sets `B` and `H`:
`E(mB + H) = (2 * |B|^2 - |B|) * (2 * |H|^2 - |H|)`. -/
theorem prodSet_L4_sidon_closed_form (m : ℕ) (B H : Finset ℕ)
    (hB : IsSidon B) (hH : IsSidon H) (hcarry : ∀ h ∈ H, 2 * h < m) :
    additiveEnergy (prodSet m B H) =
      (2 * B.card ^ 2 - B.card) * (2 * H.card ^ 2 - H.card) := by
  rw [prodSet_additiveEnergy_mul m B H hcarry]
  have eB := sidon_additiveEnergy B hB
  have eH := sidon_additiveEnergy H hH
  have h1 : additiveEnergy B = 2 * B.card ^ 2 - B.card := by omega
  have h2 : additiveEnergy H = 2 * H.card ^ 2 - H.card := by omega
  rw [h1, h2]

end Erdos158BandsAndL4
