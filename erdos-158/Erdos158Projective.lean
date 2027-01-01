import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #158 — Projective Variance Collapse & Quadratic Pencils (Theorems 20–21)

Standalone Lean 4 (`v4.38.0-rc2`) formalization with zero `ZMod` / `NormNum` / `Positivity`
imports:

* **Theorem 20 (Projective Variance Collapse):**
  - `slice_disjointness`: heavy slices (`|W_x| ≥ 2`) are pairwise disjoint from every other slice.
  - `internal_secant_exclusivity`: every internal secant (`m_x(s) = 2`) forces `m_{x'}(s) = 0`
    for all `x' ≠ x`, hence `m(s) = 2` on the union of heavy slices.
  - `projective_variance_identity`: exact cleared-denominator projective variance identity
    `∑_s (v * m(s) - K * (q₀ + 1))² = v * K * q₀ * (v - K)`.
  - `theorem20_projective_variance_collapse` & `theorem20_singer_variance_collapse`:
    `(|W| - (M_B + max M_B (2 * (q₀ + 1))))³ ≤ 2 * M_B * q₀ * (q₀ + 1)²`.
-/

namespace Erdos158Projective

open scoped BigOperators

/-! ## Section 0: Elementary Helpers -/

private lemma two_mul_le_sq_add_sq (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 2 * a * (a + k) + k ^ 2 = a ^ 2 + (a + k) ^ 2 := by ring
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 2 * (b + k) * b + k ^ 2 = (b + k) ^ 2 + b ^ 2 := by ring
    omega

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hcross : 2 * f a * (∑ i ∈ s, f i) ≤ s.card * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
      calc 2 * f a * (∑ i ∈ s, f i)
          = ∑ i ∈ s, 2 * f a * f i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              ring
        _ ≤ ∑ i ∈ s, ((f a) ^ 2 + (f i) ^ 2) :=
              Finset.sum_le_sum (fun i _ => two_mul_le_sq_add_sq (f a) (f i))
        _ = s.card * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hL : (f a + ∑ i ∈ s, f i) ^ 2
        = (f a) ^ 2 + 2 * f a * (∑ i ∈ s, f i) + (∑ i ∈ s, f i) ^ 2 := by ring
    have hR : (s.card + 1) * ((f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2)
        = (f a) ^ 2 + (s.card * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2)
          + s.card * ∑ i ∈ s, (f i) ^ 2 := by ring
    omega

private lemma sub_eq_sub_imp_add_eq_add {G : Type*} [AddCommGroup G]
    {a b c d : G} (h : a - b = c - d) : a + d = b + c := by
  calc a + d = (a - b) + b + d := by rw [sub_add_cancel]
    _ = (c - d) + b + d := by rw [h]
    _ = (c - d) + d + b := by rw [add_right_comm]
    _ = c + b := by rw [sub_add_cancel]
    _ = b + c := by rw [add_comm]

private lemma sub_sub_sub_self_eq {G : Type*} [AddCommGroup G] (s y₁ y₂ : G) :
    (s - y₁) - (s - y₂) = y₂ - y₁ := by
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  calc s = (s - y₂) + y₂ := (sub_add_cancel s y₂).symm
    _ = (s - y₂) + ((y₂ - y₁) + y₁) := by rw [sub_add_cancel]
    _ = (s - y₂) + (y₂ - y₁) + y₁ := (add_assoc _ _ _).symm
    _ = (y₂ - y₁) + (s - y₂) + y₁ := by rw [add_comm (s - y₂)]

/-! ## Section 1: Theorem 20 (Projective Variance Collapse) -/

/-- A subset `D` of a finite abelian group `G` is a planar (Singer) difference set if every
nonzero element `d ∈ G` has a unique representation `d = x - y` with `x, y ∈ D`. -/
def IsPlanarDiffSet {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (D : Finset G) : Prop :=
  ∀ d : G, d ≠ 0 → ((D ×ˢ D).filter (fun p => p.1 - p.2 = d)).card = 1

/-- Representations of `g = (g₁, g₂)` in `(B₀ × H₀) + W`. -/
def prodSumReps {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂]
    [AddCommGroup G₁] [AddCommGroup G₂]
    (B₀ : Finset G₁) (H₀ : Finset G₂) (W : Finset (G₁ × G₂)) (g : G₁ × G₂) :
    Finset ((G₁ × G₂) × (G₁ × G₂)) :=
  ((B₀ ×ˢ H₀) ×ˢ W).filter (fun p => p.1.1 + p.2.1 = g.1 ∧ p.1.2 + p.2.2 = g.2)

/-- `(B₀ × H₀) + W` has representation multiplicity at most `2` at every group element `g`. -/
def IsProdSumB22 {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂]
    [AddCommGroup G₁] [AddCommGroup G₂]
    (B₀ : Finset G₁) (H₀ : Finset G₂) (W : Finset (G₁ × G₂)) : Prop :=
  ∀ g : G₁ × G₂, (prodSumReps B₀ H₀ W g).card ≤ 2

/-- Vertical slice `W_x = {y ∈ G₂ : (x, y) ∈ W}`. -/
def slice {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂]
    (W : Finset (G₁ × G₂)) (x : G₁) : Finset G₂ :=
  (W.filter (fun p => p.1 = x)).image Prod.snd

/-- Projective incidence multiplicity `m_S(s) = |{y ∈ S : s - y ∈ H₀}|`. -/
def incMult {G₂ : Type*} [DecidableEq G₂] [AddCommGroup G₂]
    (H₀ S : Finset G₂) (s : G₂) : ℕ :=
  (S.filter (fun y => s - y ∈ H₀)).card

/-- Heavy vertical slices (`|W_x| ≥ 2`). -/
def heavySlices {G₁ G₂ : Type*} [Fintype G₁] [DecidableEq G₁] [DecidableEq G₂]
    (W : Finset (G₁ × G₂)) : Finset G₁ :=
  Finset.univ.filter (fun x => 2 ≤ (slice W x).card)

/-- Union of all heavy vertical slices inside `G₂`. -/
def heavyUnion {G₁ G₂ : Type*} [Fintype G₁] [DecidableEq G₁] [DecidableEq G₂]
    (W : Finset (G₁ × G₂)) : Finset G₂ :=
  (heavySlices W).biUnion (slice W)

/-- Internal secants of slice `W_x`: points `s ∈ G₂` with `m_{W_x}(s) = 2`. -/
def secants {G₁ G₂ : Type*} [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂] [AddCommGroup G₂]
    (H₀ : Finset G₂) (W : Finset (G₁ × G₂)) (x : G₁) : Finset G₂ :=
  Finset.univ.filter (fun s => incMult H₀ (slice W x) s = 2)

lemma mem_slice {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂]
    {W : Finset (G₁ × G₂)} {x : G₁} {y : G₂} :
    y ∈ slice W x ↔ (x, y) ∈ W := by
  simp only [slice, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨x, y, ⟨hmem, rfl⟩, rfl⟩

lemma card_eq_sum_slice {G₁ G₂ : Type*} [Fintype G₁] [DecidableEq G₁] [DecidableEq G₂]
    (W : Finset (G₁ × G₂)) :
    W.card = ∑ x : G₁, (slice W x).card := by
  have hpart : W = Finset.univ.biUnion (fun x : G₁ => W.filter (fun p => p.1 = x)) := by
    ext p
    simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset G₁))
      (fun x : G₁ => W.filter (fun p => p.1 = x)) := by
    intro x₁ _ x₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  conv_lhs => rw [hpart]
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  symm
  refine Finset.card_image_of_injOn (fun p hp q hq heq => ?_)
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  exact Prod.ext (hp.2.trans hq.2.symm) heq

/-- Any planar difference set `H₀` of size `q₀ + 1` in `G₂` forces `|G₂| = q₀² + q₀ + 1`. -/
lemma planarDiffSet_card {G₂ : Type*} [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    (H₀ : Finset G₂) (q₀ : ℕ)
    (hH_diff : IsPlanarDiffSet H₀) (hH_card : H₀.card = q₀ + 1) :
    Fintype.card G₂ = q₀ ^ 2 + q₀ + 1 := by
  let offDiag := (H₀ ×ˢ H₀).filter (fun p => p.1 ≠ p.2)
  let diag := (H₀ ×ˢ H₀).filter (fun p => p.1 = p.2)
  have hdiag_card : diag.card = H₀.card := by
    have hdiag_eq : diag = H₀.image (fun h => (h, h)) := by
      ext p
      simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨hp1, _⟩, heq⟩
        exact ⟨p.1, hp1, Prod.ext rfl heq.symm⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨⟨hh, hh⟩, rfl⟩
    rw [hdiag_eq]
    exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
  have hsplit : diag.card + offDiag.card = (H₀ ×ˢ H₀).card := by
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card
      (s := H₀ ×ˢ H₀) (p := fun p : G₂ × G₂ => p.1 = p.2)
    simpa [diag, offDiag] using h1
  have hoff_card : offDiag.card = q₀ ^ 2 + q₀ := by
    rw [Finset.card_product, hdiag_card, hH_card] at hsplit
    have hmul : (q₀ + 1) * (q₀ + 1) = (q₀ + 1) + (q₀ ^ 2 + q₀) := by ring
    omega
  have hpart : offDiag = (Finset.univ.erase (0 : G₂)).biUnion
      (fun d => (H₀ ×ˢ H₀).filter (fun p => p.1 - p.2 = d)) := by
    ext p
    simp only [offDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hp, hne⟩
      exact ⟨p.1 - p.2, sub_ne_zero.mpr hne, hp, rfl⟩
    · rintro ⟨d, hd, hp, hsub⟩
      exact ⟨hp, sub_ne_zero.mp (hsub.symm ▸ hd)⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase (0 : G₂)))
      (fun d => (H₀ ×ˢ H₀).filter (fun p => p.1 - p.2 = d)) := by
    intro d₁ _ d₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hoff_eq : offDiag.card = (Finset.univ.erase (0 : G₂)).card := by
    rw [hpart, Finset.card_biUnion hdisj]
    calc ∑ d ∈ Finset.univ.erase (0 : G₂), ((H₀ ×ˢ H₀).filter (fun p => p.1 - p.2 = d)).card
        = ∑ _d ∈ Finset.univ.erase (0 : G₂), 1 := by
            refine Finset.sum_congr rfl (fun d hd => ?_)
            exact hH_diff d (Finset.mem_erase.mp hd).1
      _ = (Finset.univ.erase (0 : G₂)).card := by simp
  have herase : (Finset.univ.erase (0 : G₂)).card + 1 = Fintype.card G₂ := by
    rw [Finset.card_erase_add_one (Finset.mem_univ (0 : G₂)), Finset.card_univ]
  omega

/-- Every pair of distinct points `y₁ ≠ y₂` in `G₂` lies on a unique translate `s - H₀`. -/
lemma card_common_lines_eq_one {G₂ : Type*} [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    (H₀ : Finset G₂) (hH_diff : IsPlanarDiffSet H₀) {y₁ y₂ : G₂} (hy : y₁ ≠ y₂) :
    (Finset.univ.filter (fun s : G₂ => s - y₁ ∈ H₀ ∧ s - y₂ ∈ H₀)).card = 1 := by
  let L := Finset.univ.filter (fun s : G₂ => s - y₁ ∈ H₀ ∧ s - y₂ ∈ H₀)
  let R := (H₀ ×ˢ H₀).filter (fun p => p.1 - p.2 = y₂ - y₁)
  have himg : L.image (fun s => (s - y₁, s - y₂)) = R := by
    ext p
    simp only [L, R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, sub_sub_sub_self_eq s y₁ y₂⟩
    · rintro ⟨⟨hp1, hp2⟩, hsub⟩
      refine ⟨p.1 + y₁, ⟨?_, ?_⟩, ?_⟩
      · simpa using hp1
      · have hsum : p.1 + y₁ = p.2 + y₂ := sub_eq_sub_imp_add_eq_add hsub
        rw [hsum, add_sub_cancel_right]
        exact hp2
      · have hsum : p.1 + y₁ = p.2 + y₂ := sub_eq_sub_imp_add_eq_add hsub
        exact Prod.ext (add_sub_cancel_right p.1 y₁) (by rw [hsum, add_sub_cancel_right])
  have hinj : Function.Injective (fun s : G₂ => (s - y₁, s - y₂)) := by
    intro s₁ s₂ heq
    have h1 : s₁ - y₁ = s₂ - y₁ := congrArg Prod.fst heq
    calc s₁ = s₁ - y₁ + y₁ := (sub_add_cancel s₁ y₁).symm
      _ = s₂ - y₁ + y₁ := by rw [h1]
      _ = s₂ := sub_add_cancel s₂ y₁
  calc L.card = (L.image (fun s => (s - y₁, s - y₂))).card :=
          (Finset.card_image_of_injective L hinj).symm
    _ = R.card := by rw [himg]
    _ = 1 := hH_diff (y₂ - y₁) (sub_ne_zero.mpr (Ne.symm hy))

/-- First moment of projective incidence multiplicity: `∑_s m_S(s) = |S| * |H₀|`. -/
lemma sum_incMult {G₂ : Type*} [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    (H₀ S : Finset G₂) :
    ∑ s : G₂, incMult H₀ S s = S.card * H₀.card := by
  have h1 : ∀ s : G₂, incMult H₀ S s = ∑ y ∈ S, if s - y ∈ H₀ then 1 else 0 := by
    intro s
    simp [incMult, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ y ∈ S, ∑ s : G₂, (if s - y ∈ H₀ then 1 else 0)
      = ∑ y ∈ S, (Finset.univ.filter (fun s : G₂ => s - y ∈ H₀)).card := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          simp [Finset.card_filter]
    _ = ∑ _y ∈ S, H₀.card := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have himg : (Finset.univ.filter (fun s : G₂ => s - y ∈ H₀)).image (fun s => s - y)
              = H₀ := by
            ext h
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨s, hs, rfl⟩; exact hs
            · intro hh; exact ⟨h + y, by simpa using hh, add_sub_cancel_right h y⟩
          have hinj : Function.Injective (fun s : G₂ => s - y) := by
            intro s₁ s₂ heq
            calc s₁ = s₁ - y + y := (sub_add_cancel s₁ y).symm
              _ = s₂ - y + y := by rw [heq]
              _ = s₂ := sub_add_cancel s₂ y
          rw [← himg, Finset.card_image_of_injective _ hinj]
    _ = S.card * H₀.card := by simp

/-- Second moment of projective incidence multiplicity: `∑_s m_S(s)² = |S|² + |S| * q₀`. -/
lemma sum_sq_incMult {G₂ : Type*} [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    (H₀ S : Finset G₂) (q₀ : ℕ)
    (hH_diff : IsPlanarDiffSet H₀) (hH_card : H₀.card = q₀ + 1) :
    ∑ s : G₂, (incMult H₀ S s) ^ 2 = S.card ^ 2 + S.card * q₀ := by
  have hsq : ∀ s : G₂, (incMult H₀ S s) ^ 2 =
      ∑ p ∈ S ×ˢ S, if s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀ then 1 else 0 := by
    intro s
    have hprod : (incMult H₀ S s) ^ 2 =
        ((S ×ˢ S).filter (fun p => s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀)).card := by
      have hfeq : (S.filter (fun y => s - y ∈ H₀)) ×ˢ (S.filter (fun y => s - y ∈ H₀)) =
          (S ×ˢ S).filter (fun p => s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀) := by
        ext p
        simp only [Finset.mem_product, Finset.mem_filter]
        tauto
      rw [sq, incMult, ← Finset.card_product, hfeq]
    rw [hprod, Finset.card_filter]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∑ p ∈ S ×ˢ S, ∑ s : G₂, (if s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀ then 1 else 0) =
      ∑ p ∈ S ×ˢ S, (Finset.univ.filter (fun s : G₂ => s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀)).card := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp [Finset.card_filter]
  rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p : G₂ × G₂ => p.1 = p.2)]
  have hdiag_sum :
      ∑ p ∈ (S ×ˢ S).filter (fun p : G₂ × G₂ => p.1 = p.2),
        (Finset.univ.filter (fun s : G₂ => s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀)).card =
      S.card * (q₀ + 1) := by
    have hval : ∀ p ∈ (S ×ˢ S).filter (fun p : G₂ × G₂ => p.1 = p.2),
        (Finset.univ.filter (fun s : G₂ => s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀)).card = q₀ + 1 := by
      intro p hp
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      rw [← heq]
      have hf : Finset.univ.filter (fun s : G₂ => s - p.1 ∈ H₀ ∧ s - p.1 ∈ H₀) =
          Finset.univ.filter (fun s : G₂ => s - p.1 ∈ H₀) := by
        ext s; simp
      rw [hf]
      have himg : (Finset.univ.filter (fun s : G₂ => s - p.1 ∈ H₀)).image (fun s => s - p.1)
          = H₀ := by
        ext h
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs, rfl⟩; exact hs
        · intro hh; exact ⟨h + p.1, by simpa using hh, add_sub_cancel_right h p.1⟩
      have hinj : Function.Injective (fun s : G₂ => s - p.1) := by
        intro s₁ s₂ hEq
        calc s₁ = s₁ - p.1 + p.1 := (sub_add_cancel s₁ p.1).symm
          _ = s₂ - p.1 + p.1 := by rw [hEq]
          _ = s₂ := sub_add_cancel s₂ p.1
      rw [← hH_card, ← himg, Finset.card_image_of_injective _ hinj]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul]
    congr 1
    have hdiag_eq : (S ×ˢ S).filter (fun p : G₂ × G₂ => p.1 = p.2) = S.image (fun y => (y, y)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨hp1, _⟩, heq⟩; exact ⟨p.1, hp1, Prod.ext rfl heq.symm⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨hy, hy⟩, rfl⟩
    rw [hdiag_eq]
    exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
  have hoff_sum :
      ∑ p ∈ (S ×ˢ S).filter (fun p : G₂ × G₂ => ¬ p.1 = p.2),
        (Finset.univ.filter (fun s : G₂ => s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀)).card =
      ((S ×ˢ S).filter (fun p : G₂ × G₂ => ¬ p.1 = p.2)).card := by
    calc ∑ p ∈ (S ×ˢ S).filter (fun p : G₂ × G₂ => ¬ p.1 = p.2),
            (Finset.univ.filter (fun s : G₂ => s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀)).card
        = ∑ _p ∈ (S ×ˢ S).filter (fun p : G₂ × G₂ => ¬ p.1 = p.2), 1 := by
            refine Finset.sum_congr rfl (fun p hp => ?_)
            exact card_common_lines_eq_one H₀ hH_diff (Finset.mem_filter.mp hp).2
      _ = ((S ×ˢ S).filter (fun p : G₂ × G₂ => ¬ p.1 = p.2)).card := by simp
  have hdiag_card : ((S ×ˢ S).filter (fun p : G₂ × G₂ => p.1 = p.2)).card = S.card := by
    have hdiag_eq : (S ×ˢ S).filter (fun p : G₂ × G₂ => p.1 = p.2) = S.image (fun y => (y, y)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨hp1, _⟩, heq⟩; exact ⟨p.1, hp1, Prod.ext rfl heq.symm⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨hy, hy⟩, rfl⟩
    rw [hdiag_eq]
    exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
  have hpart_card := Finset.filter_card_add_filter_neg_card_eq_card
    (s := S ×ˢ S) (p := fun p : G₂ × G₂ => p.1 = p.2)
  rw [Finset.card_product, hdiag_card] at hpart_card
  rw [hdiag_sum, hoff_sum]
  have hsq_eq : S.card ^ 2 = S.card * S.card := sq S.card
  omega

/-- Exact cleared-denominator projective variance identity:
`∑_s (v * m_S(s) - |S| * (q₀ + 1))² = v * |S| * q₀ * (v - |S|)`. -/
theorem projective_variance_identity
    {G₂ : Type*} [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    (H₀ S : Finset G₂) (q₀ : ℕ)
    (hH_diff : IsPlanarDiffSet H₀) (hH_card : H₀.card = q₀ + 1) :
    ∑ s : G₂,
      ((Fintype.card G₂ : ℤ) * (incMult H₀ S s : ℤ) - (S.card : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 =
      (Fintype.card G₂ : ℤ) * (S.card : ℤ) * (q₀ : ℤ) *
        ((Fintype.card G₂ : ℤ) - (S.card : ℤ)) := by
  have hv_nat : Fintype.card G₂ = q₀ ^ 2 + q₀ + 1 := planarDiffSet_card H₀ q₀ hH_diff hH_card
  have hv : (Fintype.card G₂ : ℤ) = (q₀ : ℤ) ^ 2 + (q₀ : ℤ) + 1 := by exact_mod_cast hv_nat
  have hm1_nat : ∑ s : G₂, incMult H₀ S s = S.card * (q₀ + 1) := by
    rw [sum_incMult, hH_card]
  have hm1 : ∑ s : G₂, (incMult H₀ S s : ℤ) = (S.card : ℤ) * ((q₀ : ℤ) + 1) := by
    exact_mod_cast hm1_nat
  have hm2_nat : ∑ s : G₂, (incMult H₀ S s) ^ 2 = S.card ^ 2 + S.card * q₀ :=
    sum_sq_incMult H₀ S q₀ hH_diff hH_card
  have hm2 : ∑ s : G₂, (incMult H₀ S s : ℤ) ^ 2 =
      (S.card : ℤ) ^ 2 + (S.card : ℤ) * (q₀ : ℤ) := by
    exact_mod_cast hm2_nat
  have hexp : ∀ s : G₂,
      ((Fintype.card G₂ : ℤ) * (incMult H₀ S s : ℤ) - (S.card : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 =
      (Fintype.card G₂ : ℤ) ^ 2 * (incMult H₀ S s : ℤ) ^ 2 -
      2 * (Fintype.card G₂ : ℤ) * (S.card : ℤ) * ((q₀ : ℤ) + 1) * (incMult H₀ S s : ℤ) +
      ((S.card : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 := fun _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm1, hm2, hv]
  ring

/-- Single-slice multiplicity cap: `m_{W_x}(s) ≤ 2` whenever `B₀` is nonempty. -/
lemma sliceMult_le_two
    {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂]
    [AddCommGroup G₁] [AddCommGroup G₂]
    {B₀ : Finset G₁} {H₀ : Finset G₂} {W : Finset (G₁ × G₂)}
    (hB_ne : B₀.Nonempty) (hW : IsProdSumB22 B₀ H₀ W) (x : G₁) (s : G₂) :
    incMult H₀ (slice W x) s ≤ 2 := by
  obtain ⟨b, hb⟩ := hB_ne
  let F := (slice W x).filter (fun y => s - y ∈ H₀)
  let f : G₂ → (G₁ × G₂) × (G₁ × G₂) := fun y => ((b, s - y), (x, y))
  have hsub : F.image f ⊆ prodSumReps B₀ H₀ W (b + x, s) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    have hy' := Finset.mem_filter.mp hy
    simp only [prodSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hb, hy'.2⟩, mem_slice.mp hy'.1⟩, rfl, sub_add_cancel s y⟩
  have hinj : Function.Injective f := by
    intro y₁ y₂ heq
    exact congrArg (fun p => p.2.2) heq
  calc incMult H₀ (slice W x) s = (F.image f).card :=
          (Finset.card_image_of_injective F hinj).symm
    _ ≤ (prodSumReps B₀ H₀ W (b + x, s)).card := Finset.card_le_card hsub
    _ ≤ 2 := hW (b + x, s)

/-- Cross-slice multiplicity cap: whenever `B₀ - B₀ = G₁` and `x₁ ≠ x₂`,
`m_{W_{x₁}}(s) + m_{W_{x₂}}(s) ≤ 2` for every `s ∈ G₂`. -/
lemma sliceMult_add_le_two
    {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂]
    [AddCommGroup G₁] [AddCommGroup G₂]
    {B₀ : Finset G₁} {H₀ : Finset G₂} {W : Finset (G₁ × G₂)}
    (hB_diff : ∀ d : G₁, d ≠ 0 → ∃ b₁ ∈ B₀, ∃ b₂ ∈ B₀, b₁ - b₂ = d)
    (hW : IsProdSumB22 B₀ H₀ W) {x₁ x₂ : G₁} (hx : x₁ ≠ x₂) (s : G₂) :
    incMult H₀ (slice W x₁) s + incMult H₀ (slice W x₂) s ≤ 2 := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hsub_b⟩ := hB_diff (x₂ - x₁) (sub_ne_zero.mpr (Ne.symm hx))
  have hsum_g1 : b₁ + x₁ = b₂ + x₂ := sub_eq_sub_imp_add_eq_add hsub_b
  let F₁ := (slice W x₁).filter (fun y => s - y ∈ H₀)
  let F₂ := (slice W x₂).filter (fun y => s - y ∈ H₀)
  let f₁ : G₂ → (G₁ × G₂) × (G₁ × G₂) := fun y => ((b₁, s - y), (x₁, y))
  let f₂ : G₂ → (G₁ × G₂) × (G₁ × G₂) := fun y => ((b₂, s - y), (x₂, y))
  have hsub₁ : F₁.image f₁ ⊆ prodSumReps B₀ H₀ W (b₁ + x₁, s) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    have hy' := Finset.mem_filter.mp hy
    simp only [prodSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hb₁, hy'.2⟩, mem_slice.mp hy'.1⟩, rfl, sub_add_cancel s y⟩
  have hsub₂ : F₂.image f₂ ⊆ prodSumReps B₀ H₀ W (b₁ + x₁, s) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    have hy' := Finset.mem_filter.mp hy
    simp only [prodSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hb₂, hy'.2⟩, mem_slice.mp hy'.1⟩, hsum_g1.symm, sub_add_cancel s y⟩
  have hdisj : Disjoint (F₁.image f₁) (F₂.image f₂) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨y₂, _, heq⟩
    exact hx (congrArg (fun q => q.2.1) heq).symm
  have hinj₁ : Function.Injective f₁ := fun _ _ h => congrArg (fun q => q.2.2) h
  have hinj₂ : Function.Injective f₂ := fun _ _ h => congrArg (fun q => q.2.2) h
  calc incMult H₀ (slice W x₁) s + incMult H₀ (slice W x₂) s
      = (F₁.image f₁).card + (F₂.image f₂).card := by
          rw [Finset.card_image_of_injective F₁ hinj₁, Finset.card_image_of_injective F₂ hinj₂]
    _ = (F₁.image f₁ ∪ F₂.image f₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (prodSumReps B₀ H₀ W (b₁ + x₁, s)).card :=
          Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
    _ ≤ 2 := hW (b₁ + x₁, s)

/-- **Step 1 (Slice Disjointness):** Any slice `W_{x₁}` of size `≥ 2` is disjoint from every
other slice `W_{x₂}` (`x₁ ≠ x₂`). -/
theorem slice_disjointness
    {G₁ G₂ : Type*} [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂]
    [AddCommGroup G₁] [AddCommGroup G₂]
    {B₀ : Finset G₁} {H₀ : Finset G₂} {W : Finset (G₁ × G₂)}
    (hB_diff : ∀ d : G₁, d ≠ 0 → ∃ b₁ ∈ B₀, ∃ b₂ ∈ B₀, b₁ - b₂ = d)
    (hH_diff : IsPlanarDiffSet H₀)
    (hW : IsProdSumB22 B₀ H₀ W)
    {x₁ x₂ : G₁} (hx : x₁ ≠ x₂) (hcard : 2 ≤ (slice W x₁).card) :
    Disjoint (slice W x₁) (slice W x₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have herase_pos : 0 < ((slice W x₁).erase y).card := by
    have h1 := Finset.card_erase_add_one hy₁
    omega
  obtain ⟨y', hy'⟩ := Finset.card_pos.mp herase_pos
  have hy'_ne : y' ≠ y := (Finset.mem_erase.mp hy').1
  have hy'_mem : y' ∈ slice W x₁ := (Finset.mem_erase.mp hy').2
  have hL : (Finset.univ.filter (fun s : G₂ => s - y ∈ H₀ ∧ s - y' ∈ H₀)).card = 1 :=
    card_common_lines_eq_one H₀ hH_diff (Ne.symm hy'_ne)
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
    (fun s : G₂ => s - y ∈ H₀ ∧ s - y' ∈ H₀)).card)
  have hs' := (Finset.mem_filter.mp hs).2
  have hm₁ : 2 ≤ incMult H₀ (slice W x₁) s := by
    have hsub : ({y, y'} : Finset G₂) ⊆ (slice W x₁).filter (fun z => s - z ∈ H₀) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hy₁, hs'.1⟩
      · exact Finset.mem_filter.mpr ⟨hy'_mem, hs'.2⟩
    have hpair : ({y, y'} : Finset G₂).card = 2 := Finset.card_pair (Ne.symm hy'_ne)
    rw [← hpair]
    exact Finset.card_le_card hsub
  have hm₂ : 1 ≤ incMult H₀ (slice W x₂) s :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy₂, hs'.1⟩⟩
  have hsum := sliceMult_add_le_two hB_diff hW hx s
  omega

/-- **Step 2 (Internal-Secant Exclusivity):** If `s` is an internal secant of heavy slice `x`
(`m_{W_x}(s) = 2`), then `m_{W_{x'}}(s) = 0` for all `x' ≠ x`, and hence `m_{S}(s) = 2` on
the union `S` of all heavy slices. -/
theorem internal_secant_exclusivity
    {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂]
    [AddCommGroup G₁] [AddCommGroup G₂]
    {B₀ : Finset G₁} {H₀ : Finset G₂} {W : Finset (G₁ × G₂)}
    (hB_diff : ∀ d : G₁, d ≠ 0 → ∃ b₁ ∈ B₀, ∃ b₂ ∈ B₀, b₁ - b₂ = d)
    (hH_diff : IsPlanarDiffSet H₀)
    (hW : IsProdSumB22 B₀ H₀ W)
    {x : G₁} (hx : x ∈ heavySlices W) {s : G₂} (hs : s ∈ secants H₀ W x) :
    (∀ x' : G₁, x' ≠ x → incMult H₀ (slice W x') s = 0) ∧
    incMult H₀ (heavyUnion W) s = 2 := by
  have hmx : incMult H₀ (slice W x) s = 2 := (Finset.mem_filter.mp hs).2
  have hzero : ∀ x' : G₁, x' ≠ x → incMult H₀ (slice W x') s = 0 := by
    intro x' hx'
    have hsum := sliceMult_add_le_two hB_diff hW (Ne.symm hx') s
    omega
  refine ⟨hzero, ?_⟩
  have hdisj : Set.PairwiseDisjoint (↑(heavySlices W))
      (fun x' => (slice W x').filter (fun y => s - y ∈ H₀)) := by
    intro x₁ hx₁ x₂ hx₂ hne
    have hcard₁ : 2 ≤ (slice W x₁).card := (Finset.mem_filter.mp hx₁).2
    exact Finset.disjoint_of_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (slice_disjointness hB_diff hH_diff hW hne hcard₁)
  have hfilt : (heavyUnion W).filter (fun y => s - y ∈ H₀) =
      (heavySlices W).biUnion (fun x' => (slice W x').filter (fun y => s - y ∈ H₀)) := by
    ext y
    simp only [heavyUnion, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨x', hx', hy⟩, hsy⟩; exact ⟨x', hx', hy, hsy⟩
    · rintro ⟨x', hx', hy, hsy⟩; exact ⟨⟨x', hx', hy⟩, hsy⟩
  rw [incMult, hfilt, Finset.card_biUnion hdisj]
  calc ∑ x' ∈ heavySlices W, incMult H₀ (slice W x') s
      = incMult H₀ (slice W x) s :=
          Finset.sum_eq_single x (fun x' _ hne => hzero x' hne) (fun hnot => absurd hx hnot)
    _ = 2 := hmx

/-- Exact secant identity for a single slice: `|W_x| + 2 * |I_x| = |W_x|²`. -/
lemma slice_card_add_two_mul_secants
    {G₁ G₂ : Type*} [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂]
    [AddCommGroup G₁] [AddCommGroup G₂]
    {B₀ : Finset G₁} {H₀ : Finset G₂} {W : Finset (G₁ × G₂)} (q₀ : ℕ)
    (hB_ne : B₀.Nonempty) (hH_diff : IsPlanarDiffSet H₀) (hH_card : H₀.card = q₀ + 1)
    (hW : IsProdSumB22 B₀ H₀ W) (x : G₁) :
    (slice W x).card + 2 * (secants H₀ W x).card = (slice W x).card ^ 2 := by
  have hpt : ∀ s : G₂,
      incMult H₀ (slice W x) s + (if incMult H₀ (slice W x) s = 2 then 2 else 0) =
      (incMult H₀ (slice W x) s) ^ 2 := by
    intro s
    have hle := sliceMult_le_two hB_ne hW x s
    rcases (by omega : incMult H₀ (slice W x) s = 0 ∨ incMult H₀ (slice W x) s = 1 ∨
        incMult H₀ (slice W x) s = 2) with h | h | h <;> simp [h]
  have hsum : (∑ s : G₂, incMult H₀ (slice W x) s) +
      (∑ s : G₂, if incMult H₀ (slice W x) s = 2 then 2 else 0) =
      ∑ s : G₂, (incMult H₀ (slice W x) s) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun s _ => hpt s)
  have hsec : (∑ s : G₂, if incMult H₀ (slice W x) s = 2 then 2 else 0) =
      2 * (secants H₀ W x).card := by
    rw [secants, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm]
  rw [sum_incMult, hH_card, sum_sq_incMult H₀ (slice W x) q₀ hH_diff hH_card, hsec] at hsum
  have hexp : (slice W x).card * (q₀ + 1) = (slice W x).card * q₀ + (slice W x).card := by ring
  omega

/-- **Theorem 20 (Projective Variance Collapse):**
For any finite abelian groups `G₁, G₂` (`M_B = |G₁|`), nonempty `B₀ ⊆ G₁` with `B₀ - B₀ = G₁`,
planar difference set `H₀ ⊆ G₂` of size `q₀ + 1`, and `W ⊆ G₁ × G₂` with
`max_g r_{(B₀ × H₀) + W}(g) ≤ 2`,
`(|W| - (M_B + max M_B (2 * (q₀ + 1))))³ ≤ 2 * M_B * q₀ * (q₀ + 1)²`. -/
theorem theorem20_projective_variance_collapse
    {G₁ G₂ : Type*} [Fintype G₁] [DecidableEq G₁] [AddCommGroup G₁]
    [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    (B₀ : Finset G₁) (H₀ : Finset G₂) (W : Finset (G₁ × G₂)) (q₀ : ℕ)
    (hB_ne : B₀.Nonempty)
    (hB_diff : ∀ d : G₁, d ≠ 0 → ∃ b₁ ∈ B₀, ∃ b₂ ∈ B₀, b₁ - b₂ = d)
    (hH_diff : IsPlanarDiffSet H₀)
    (hH_card : H₀.card = q₀ + 1)
    (hW : IsProdSumB22 B₀ H₀ W) :
    (W.card - (Fintype.card G₁ + max (Fintype.card G₁) (2 * (q₀ + 1)))) ^ 3
      ≤ 2 * Fintype.card G₁ * q₀ * (q₀ + 1) ^ 2 := by
  set M_B := Fintype.card G₁
  set v := Fintype.card G₂
  set R := max M_B (2 * (q₀ + 1))
  set T := heavySlices W
  set S := heavyUnion W
  set K := S.card
  set I := T.biUnion (secants H₀ W)
  -- Step 1: heavy slices are pairwise disjoint, so K = ∑_{x ∈ T} |W_x| and |W| ≤ M_B + K.
  have hT_disj : Set.PairwiseDisjoint (↑T) (slice W) := by
    intro x₁ hx₁ x₂ hx₂ hne
    exact slice_disjointness hB_diff hH_diff hW hne (Finset.mem_filter.mp hx₁).2
  have hK_eq : K = ∑ x ∈ T, (slice W x).card := Finset.card_biUnion hT_disj
  have hW_le : W.card ≤ M_B + K := by
    rw [card_eq_sum_slice W, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : G₁ => 2 ≤ (slice W x).card)]
    have hlight : ∑ x ∈ Finset.univ.filter (fun x : G₁ => ¬ 2 ≤ (slice W x).card),
        (slice W x).card ≤ M_B := by
      calc ∑ x ∈ Finset.univ.filter (fun x : G₁ => ¬ 2 ≤ (slice W x).card), (slice W x).card
          ≤ ∑ _x ∈ Finset.univ.filter (fun x : G₁ => ¬ 2 ≤ (slice W x).card), 1 := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have hlt : ¬ 2 ≤ (slice W x).card := (Finset.mem_filter.mp hx).2
              omega
        _ = (Finset.univ.filter (fun x : G₁ => ¬ 2 ≤ (slice W x).card)).card := by simp
        _ ≤ M_B := Finset.card_le_univ _
    have hheavy : ∑ x ∈ Finset.univ.filter (fun x : G₁ => 2 ≤ (slice W x).card),
        (slice W x).card = K := hK_eq.symm
    omega
  -- If |W| ≤ M_B + R, the left-hand side is 0.
  by_cases htriv : W.card ≤ M_B + R
  · have hsub0 : W.card - (M_B + R) = 0 := Nat.sub_eq_zero_of_le htriv
    rw [hsub0]
    simp
  -- Otherwise K > R; set Δ := K - R.
  have hR_lt_K : R < K := by omega
  set Δ := K - R
  have hK_split : K = R + Δ := by omega
  have hW_sub_le : W.card - (M_B + R) ≤ Δ := by omega
  -- Step 2: Internal secant sets are pairwise disjoint, giving K + 2|I| = ∑_{x ∈ T} |W_x|².
  have hI_disj : Set.PairwiseDisjoint (↑T) (secants H₀ W) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    have h0 := (internal_secant_exclusivity hB_diff hH_diff hW hx₁ hs₁).1 x₂ (Ne.symm hne)
    have h2 : incMult H₀ (slice W x₂) s = 2 := (Finset.mem_filter.mp hs₂).2
    omega
  have hI_eq : I.card = ∑ x ∈ T, (secants H₀ W x).card := Finset.card_biUnion hI_disj
  have hsum_sec : K + 2 * I.card = ∑ x ∈ T, (slice W x).card ^ 2 := by
    rw [hK_eq, hI_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ =>
      slice_card_add_two_mul_secants q₀ hB_ne hH_diff hH_card hW x)
  have hCS : K ^ 2 ≤ M_B * (K + 2 * I.card) := by
    calc K ^ 2 = (∑ x ∈ T, (slice W x).card) ^ 2 := by rw [hK_eq]
      _ ≤ T.card * ∑ x ∈ T, (slice W x).card ^ 2 := sq_sum_le_card_mul_sum_sq T (fun x => (slice W x).card)
      _ ≤ M_B * ∑ x ∈ T, (slice W x).card ^ 2 := Nat.mul_le_mul_right _ (Finset.card_le_univ T)
      _ = M_B * (K + 2 * I.card) := by rw [hsum_sec]
  have hMB_le_R : M_B ≤ R := le_max_left _ _
  have hKΔ : K * Δ ≤ 2 * M_B * I.card := by
    have h1 : M_B * K + K * Δ ≤ K ^ 2 := by
      have h2 : M_B * K ≤ R * K := Nat.mul_le_mul_right K hMB_le_R
      have h3 : K ^ 2 = R * K + K * Δ := by rw [hK_split]; ring
      omega
    have h4 : M_B * (K + 2 * I.card) = M_B * K + 2 * M_B * I.card := by ring
    omega
  -- Step 3: Exact projective variance on S restricted to I (where m_S(s) = 2).
  have hv_eq : v = q₀ ^ 2 + q₀ + 1 := planarDiffSet_card H₀ q₀ hH_diff hH_card
  have hv_le : v ≤ (q₀ + 1) ^ 2 := by
    have hsq : (q₀ + 1) ^ 2 = q₀ ^ 2 + 2 * q₀ + 1 := by ring
    omega
  have h2q_le_R : 2 * (q₀ + 1) ≤ R := le_max_right _ _
  have hmean_gap : 2 * v + Δ * (q₀ + 1) ≤ K * (q₀ + 1) := by
    have h1 : 2 * v ≤ 2 * (q₀ + 1) ^ 2 := Nat.mul_le_mul_left 2 hv_le
    have h2 : 2 * (q₀ + 1) * (q₀ + 1) ≤ R * (q₀ + 1) := Nat.mul_le_mul_right (q₀ + 1) h2q_le_R
    have h3 : 2 * (q₀ + 1) ^ 2 = 2 * (q₀ + 1) * (q₀ + 1) := by ring
    have h4 : K * (q₀ + 1) = R * (q₀ + 1) + Δ * (q₀ + 1) := by rw [hK_split]; ring
    omega
  have hvar := projective_variance_identity H₀ S q₀ hH_diff hH_card
  have hI_var_int :
      (I.card : ℤ) * ((v : ℤ) * 2 - (K : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 ≤
      (v : ℤ) * (K : ℤ) * (q₀ : ℤ) * ((v : ℤ) - (K : ℤ)) := by
    rw [← hvar]
    have hI_sum :
        (I.card : ℤ) * ((v : ℤ) * 2 - (K : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 =
        ∑ s ∈ I, ((v : ℤ) * (incMult H₀ S s : ℤ) - (K : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rcases Finset.mem_biUnion.mp hs with ⟨x, hx, hsx⟩
      have hm2 := (internal_secant_exclusivity hB_diff hH_diff hW hx hsx).2
      rw [hm2]
      norm_cast
    rw [hI_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun _ _ _ => sq_nonneg _)
  have hgap_int :
      (((Δ * (q₀ + 1) : ℕ) : ℤ)) ^ 2 ≤ ((v : ℤ) * 2 - (K : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 := by
    have h0 : (0 : ℤ) ≤ ((Δ * (q₀ + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
    have hle : ((Δ * (q₀ + 1) : ℕ) : ℤ) ≤ (K : ℤ) * ((q₀ : ℤ) + 1) - (v : ℤ) * 2 := by
      have hcast : (2 * v + Δ * (q₀ + 1) : ℤ) ≤ (K * (q₀ + 1) : ℤ) := by exact_mod_cast hmean_gap
      have hcast2 : ((Δ * (q₀ + 1) : ℕ) : ℤ) = (Δ : ℤ) * ((q₀ : ℤ) + 1) := by push_cast; rfl
      omega
    have hmul : ((Δ * (q₀ + 1) : ℕ) : ℤ) * ((Δ * (q₀ + 1) : ℕ) : ℤ) ≤
        ((K : ℤ) * ((q₀ : ℤ) + 1) - (v : ℤ) * 2) * ((K : ℤ) * ((q₀ : ℤ) + 1) - (v : ℤ) * 2) :=
      mul_le_mul hle hle h0 (le_trans h0 hle)
    have hsym : ((K : ℤ) * ((q₀ : ℤ) + 1) - (v : ℤ) * 2) *
        ((K : ℤ) * ((q₀ : ℤ) + 1) - (v : ℤ) * 2) =
        ((v : ℤ) * 2 - (K : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 := by ring
    rw [sq, ← hsym]
    exact hmul
  have hrhs_int :
      (v : ℤ) * (K : ℤ) * (q₀ : ℤ) * ((v : ℤ) - (K : ℤ)) ≤
      (v : ℤ) * (K : ℤ) * (q₀ : ℤ) * (v : ℤ) := by
    have hnonneg : (0 : ℤ) ≤ (v : ℤ) * (K : ℤ) * (q₀ : ℤ) := by
      exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (Int.natCast_nonneg _)
    have hle : (v : ℤ) - (K : ℤ) ≤ (v : ℤ) := by omega
    exact mul_le_mul_of_nonneg_left hle hnonneg
  have hI_nat : I.card * (Δ * (q₀ + 1)) ^ 2 ≤ v * K * q₀ * v := by
    have hcomb : (I.card : ℤ) * (((Δ * (q₀ + 1) : ℕ) : ℤ)) ^ 2 ≤
        (v : ℤ) * (K : ℤ) * (q₀ : ℤ) * (v : ℤ) :=
      le_trans (mul_le_mul_of_nonneg_left hgap_int (Int.natCast_nonneg _))
        (le_trans hI_var_int hrhs_int)
    exact_mod_cast hcomb
  -- Step 4: Combine Cauchy-Schwarz lower bound on |I| with projective variance upper bound.
  have hv2_le : v * v ≤ (q₀ + 1) ^ 2 * (q₀ + 1) ^ 2 := Nat.mul_le_mul hv_le hv_le
  have hstep1 : K * Δ * (Δ * (q₀ + 1)) ^ 2 ≤ 2 * M_B * I.card * (Δ * (q₀ + 1)) ^ 2 :=
    Nat.mul_le_mul_right _ hKΔ
  have hstep2 : 2 * M_B * I.card * (Δ * (q₀ + 1)) ^ 2 ≤ 2 * M_B * (v * K * q₀ * v) := by
    rw [mul_assoc (2 * M_B)]
    exact Nat.mul_le_mul_left _ hI_nat
  have hstep3 : 2 * M_B * (v * K * q₀ * v) ≤
      (K * (q₀ + 1) ^ 2) * (2 * M_B * q₀ * (q₀ + 1) ^ 2) := by
    calc 2 * M_B * (v * K * q₀ * v)
        = (2 * M_B * K * q₀) * (v * v) := by ring
      _ ≤ (2 * M_B * K * q₀) * ((q₀ + 1) ^ 2 * (q₀ + 1) ^ 2) := Nat.mul_le_mul_left _ hv2_le
      _ = (K * (q₀ + 1) ^ 2) * (2 * M_B * q₀ * (q₀ + 1) ^ 2) := by ring
  have hstep4 : (K * (q₀ + 1) ^ 2) * Δ ^ 3 ≤
      (K * (q₀ + 1) ^ 2) * (2 * M_B * q₀ * (q₀ + 1) ^ 2) := by
    calc (K * (q₀ + 1) ^ 2) * Δ ^ 3
        = K * Δ * (Δ * (q₀ + 1)) ^ 2 := by ring
      _ ≤ 2 * M_B * I.card * (Δ * (q₀ + 1)) ^ 2 := hstep1
      _ ≤ 2 * M_B * (v * K * q₀ * v) := hstep2
      _ ≤ (K * (q₀ + 1) ^ 2) * (2 * M_B * q₀ * (q₀ + 1) ^ 2) := hstep3
  have hK_pos : 0 < K := by omega
  have hpos : 0 < K * (q₀ + 1) ^ 2 := Nat.mul_pos hK_pos (Nat.pow_pos (Nat.succ_pos q₀))
  have hΔ3 : Δ ^ 3 ≤ 2 * M_B * q₀ * (q₀ + 1) ^ 2 := Nat.le_of_mul_le_mul_left hstep4 hpos
  exact le_trans (Nat.pow_le_pow_left hW_sub_le 3) hΔ3

/-- Singer specialization of Theorem 20: both `B₀ ⊆ G₁` (`|B₀| = p₀ + 1`) and `H₀ ⊆ G₂`
(`|H₀| = q₀ + 1`) are planar difference sets. -/
theorem theorem20_singer_variance_collapse
    {G₁ G₂ : Type*} [Fintype G₁] [DecidableEq G₁] [AddCommGroup G₁]
    [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    (B₀ : Finset G₁) (H₀ : Finset G₂) (W : Finset (G₁ × G₂)) (p₀ q₀ : ℕ)
    (hB_diff : IsPlanarDiffSet B₀) (hB_card : B₀.card = p₀ + 1)
    (hH_diff : IsPlanarDiffSet H₀) (hH_card : H₀.card = q₀ + 1)
    (hW : IsProdSumB22 B₀ H₀ W) :
    (W.card - (Fintype.card G₁ + max (Fintype.card G₁) (2 * (q₀ + 1)))) ^ 3
      ≤ 2 * Fintype.card G₁ * q₀ * (q₀ + 1) ^ 2 := by
  have hB_ne : B₀.Nonempty := Finset.card_pos.mp (by omega)
  have hB_cov : ∀ d : G₁, d ≠ 0 → ∃ b₁ ∈ B₀, ∃ b₂ ∈ B₀, b₁ - b₂ = d := by
    intro d hd
    have hpos : 0 < ((B₀ ×ˢ B₀).filter (fun p => p.1 - p.2 = d)).card := by
      rw [hB_diff d hd]; omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2⟩
  exact theorem20_projective_variance_collapse B₀ H₀ W q₀ hB_ne hB_cov hH_diff hH_card hW

end Erdos158Projective
