import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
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
* **Theorem 21 (Erdős–Turán Quadratic Pencil & 3×2 Legendre-Parity Lock):**
  - `quadWindow_card`, `quadWindow_isSidon`, `quadWindow_translate_overlap_le_two`,
    `quadWindow_crossB22`: `(p - 1) / 2` pairwise non-translate Sidon windows of size `p`
    with `max_s r_{H_i + H_j}(s) ≤ 2`.
  - `quadPencilLift_card`, `quadPencilLift_isB22`: non-product, zero-translate Diffuse
    Piece B finite witness `A = ⋃_{c=1}^{(p-1)/2} (m * u c + H_c)`.
  - `theorem21_two_by_two_escape`, `theorem21_two_by_two_witness_p7`: exact 2×2
    Legendre-coupled block-fiber escape (`IsB22 W₁ ∧ IsB22 W₂ ∧ CrossB22 W₁ W₂`).
  - `theorem21_three_by_two_legendre_parity_lock`: impossibility of 3×2 modular coupling
    for every odd prime `p` via `{+1, -1}` quadratic-residue parity pigeonhole.
* **Theorem 23 (Exact Self-Sealing Theorem for Singer Products):**
  - `planar_not_mem_nondiagTriple_iff`: `r ∉ (H + H)^{nd} - H ↔ 2H = H + r`.
  - `planar_nondiagTriple_compl_card_le_one` & `planar_nondiagTriple_eq_univ_of_not_two_mult`:
    at most `1` residue is uncovered, and `0` when `2` is not a multiplier of `H`.
  - `theorem23_group_self_sealing` & `theorem23_nat_prod_self_sealing`: exact self-sealing
    blocking for `B × H` in `G₁ × G₂` and `mB + H` in `ℕ`.
-/

namespace Erdos158Projective

open scoped BigOperators

/-! ## Section 0: Elementary Helpers -/

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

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
          = ∑ i ∈ s, 2 * f a * f i := by rw [Finset.mul_sum]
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
    _ = (s - y₂) + ((y₂ - y₁) + y₁) := by rw [sub_add_cancel y₂ y₁]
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
    show Disjoint _ _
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
        exact ⟨p.1, hp1, Prod.ext rfl heq⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨⟨hh, hh⟩, rfl⟩
    rw [hdiag_eq]
    exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
  have hsplit : diag.card + offDiag.card = (H₀ ×ˢ H₀).card :=
    card_filter_add_card_filter_not (H₀ ×ˢ H₀) (fun p : G₂ × G₂ => p.1 = p.2)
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
    show Disjoint _ _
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

/-- Number of lines `s - H₀` passing through a fixed point `y` equals `|H₀|`. -/
private lemma card_lines_through {G₂ : Type*} [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    (H₀ : Finset G₂) (y : G₂) :
    (Finset.univ.filter (fun s : G₂ => s - y ∈ H₀)).card = H₀.card := by
  have himg : (Finset.univ.filter (fun s : G₂ => s - y ∈ H₀)).image (fun s => s - y) = H₀ := by
    ext h
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact hs
    · intro hh; exact ⟨h + y, by simpa using hh, add_sub_cancel_right h y⟩
  have hinj : Function.Injective (fun s : G₂ => s - y) := by
    intro s₁ s₂ heq
    dsimp only at heq
    calc s₁ = s₁ - y + y := (sub_add_cancel s₁ y).symm
      _ = s₂ - y + y := by rw [heq]
      _ = s₂ := sub_add_cancel s₂ y
  calc (Finset.univ.filter (fun s : G₂ => s - y ∈ H₀)).card
      = ((Finset.univ.filter (fun s : G₂ => s - y ∈ H₀)).image (fun s => s - y)).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ = H₀.card := by rw [himg]

/-- First moment of projective incidence multiplicity: `∑_s m_S(s) = |S| * |H₀|`. -/
lemma sum_incMult {G₂ : Type*} [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    (H₀ S : Finset G₂) :
    ∑ s : G₂, incMult H₀ S s = S.card * H₀.card := by
  have h1 : ∀ s : G₂, incMult H₀ S s = ∑ y ∈ S, if s - y ∈ H₀ then 1 else 0 := by
    intro s
    rw [incMult, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ y ∈ S, ∑ s : G₂, (if s - y ∈ H₀ then 1 else 0)
      = ∑ y ∈ S, (Finset.univ.filter (fun s : G₂ => s - y ∈ H₀)).card := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          exact (Finset.card_filter (fun s : G₂ => s - y ∈ H₀) Finset.univ).symm
    _ = ∑ _y ∈ S, H₀.card :=
          Finset.sum_congr rfl (fun y _ => card_lines_through H₀ y)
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
    exact (Finset.card_filter (fun s : G₂ => s - p.1 ∈ H₀ ∧ s - p.2 ∈ H₀) Finset.univ).symm
  rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p : G₂ × G₂ => p.1 = p.2)]
  have hdiag_card : ((S ×ˢ S).filter (fun p : G₂ × G₂ => p.1 = p.2)).card = S.card := by
    have hdiag_eq : (S ×ˢ S).filter (fun p : G₂ × G₂ => p.1 = p.2) = S.image (fun y => (y, y)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨hp1, _⟩, heq⟩; exact ⟨p.1, hp1, Prod.ext rfl heq⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨hy, hy⟩, rfl⟩
    rw [hdiag_eq]
    exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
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
      rw [hf, card_lines_through H₀ p.1, hH_card]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, hdiag_card]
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
  have hpart_card := card_filter_add_card_filter_not (S ×ˢ S) (fun p : G₂ × G₂ => p.1 = p.2)
  rw [Finset.card_product, hdiag_card] at hpart_card
  rw [hdiag_sum, hoff_sum]
  have hmul_eq : S.card * (q₀ + 1) = S.card * q₀ + S.card := by ring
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
  calc incMult H₀ (slice W x) s = F.card := rfl
    _ = (F.image f).card := (Finset.card_image_of_injective F hinj).symm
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
      = F₁.card + F₂.card := rfl
    _ = (F₁.image f₁).card + (F₂.image f₂).card := by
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
    have hcard₁ : 2 ≤ (slice W x₁).card := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
    exact (slice_disjointness hB_diff hH_diff hW hne hcard₁).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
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
    exact slice_disjointness hB_diff hH_diff hW hne
      (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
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
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    have h0 := (internal_secant_exclusivity hB_diff hH_diff hW
      (Finset.mem_coe.mp hx₁) hs₁).1 x₂ (Ne.symm hne)
    have h2 : incMult H₀ (slice W x₂) s = 2 := (Finset.mem_filter.mp hs₂).2
    omega
  have hI_eq : I.card = ∑ x ∈ T, (secants H₀ W x).card := Finset.card_biUnion hI_disj
  have hsum_sec : K + 2 * I.card = ∑ x ∈ T, (slice W x).card ^ 2 := by
    rw [hK_eq, hI_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ =>
      slice_card_add_two_mul_secants q₀ hB_ne hH_diff hH_card hW x)
  have hCS : K ^ 2 ≤ M_B * (K + 2 * I.card) := by
    calc K ^ 2 = (∑ x ∈ T, (slice W x).card) ^ 2 := by rw [hK_eq]
      _ ≤ T.card * ∑ x ∈ T, (slice W x).card ^ 2 :=
            sq_sum_le_card_mul_sum_sq T (fun x => (slice W x).card)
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
      rw [hm2, Nat.cast_ofNat]
    rw [hI_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun _ _ _ => sq_nonneg _)
  have hgap_int :
      ((Δ : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 ≤ ((v : ℤ) * 2 - (K : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 := by
    have h0 : (0 : ℤ) ≤ (Δ : ℤ) * ((q₀ : ℤ) + 1) :=
      mul_nonneg (Int.natCast_nonneg _) (by omega)
    have hcast : 2 * (v : ℤ) + (Δ : ℤ) * ((q₀ : ℤ) + 1) ≤ (K : ℤ) * ((q₀ : ℤ) + 1) := by
      exact_mod_cast hmean_gap
    have hle : (Δ : ℤ) * ((q₀ : ℤ) + 1) ≤ (K : ℤ) * ((q₀ : ℤ) + 1) - (v : ℤ) * 2 := by omega
    have hmul : ((Δ : ℤ) * ((q₀ : ℤ) + 1)) * ((Δ : ℤ) * ((q₀ : ℤ) + 1)) ≤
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
    have hnonneg : (0 : ℤ) ≤ (v : ℤ) * (K : ℤ) * (q₀ : ℤ) :=
      mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (Int.natCast_nonneg _)
    have hle : (v : ℤ) - (K : ℤ) ≤ (v : ℤ) := by omega
    exact mul_le_mul_of_nonneg_left hle hnonneg
  have hI_nat : I.card * (Δ * (q₀ + 1)) ^ 2 ≤ v * K * q₀ * v := by
    have hcomb : (I.card : ℤ) * ((Δ : ℤ) * ((q₀ : ℤ) + 1)) ^ 2 ≤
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

/-! ## Section 2: Theorem 21 (Erdős–Turán Quadratic Pencil & 3×2 Legendre-Parity Lock) -/

/-- Unordered pairs `(a, b) ∈ A × A` with `a ≤ b` and `a + b = s`. -/
def unorderedSumReps (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s)

/-- `A ⊆ ℕ` is `B₂[2]` if every sum has at most `2` unordered representations. -/
def IsB22 (A : Finset ℕ) : Prop :=
  ∀ s : ℕ, (unorderedSumReps A s).card ≤ 2

/-- `A ⊆ ℕ` is Sidon (`B₂[1]`) if every sum has at most `1` unordered representation. -/
def IsSidon (A : Finset ℕ) : Prop :=
  ∀ s : ℕ, (unorderedSumReps A s).card ≤ 1

/-- Ordered cross-sum representations `(a, b) ∈ A × B` with `a + b = s`. -/
def crossSumReps (A B : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter (fun p => p.1 + p.2 = s)

/-- Cross-sum `A + B` has at most `2` ordered representations at every sum `s`. -/
def CrossB22 (A B : Finset ℕ) : Prop :=
  ∀ s : ℕ, (crossSumReps A B s).card ≤ 2

/-- Translated finset `M + S`. -/
def shiftSet (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun x => M + x)

/-! ### 2.1: Elementary Modular Arithmetic & Quadratic Residues (Zero `ZMod`) -/

private lemma nat_eq_zero_of_dvd_of_lt {p n : ℕ} (hn : n < p) (hd : p ∣ n) : n = 0 := by
  rcases hd with ⟨q, hq⟩
  cases q with
  | zero => simpa using hq
  | succ k =>
    have hge : p ≤ p * (k + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
    omega

private lemma int_prime_dvd_mul {p : ℕ} (hp : Nat.Prime p) {a b : ℤ}
    (h : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have h1 : p ∣ (a * b).natAbs := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul] at h1
  rcases hp.dvd_mul.mp h1 with ha | hb
  · exact Or.inl (Int.natCast_dvd.mpr ha)
  · exact Or.inr (Int.natCast_dvd.mpr hb)

private lemma int_prime_not_dvd_two {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ¬ ((p : ℤ) ∣ (2 : ℤ)) := by
  intro h
  have hnat : p ∣ 2 := by exact_mod_cast h
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hnat
  have h2 := hp.two_le
  omega

private lemma eq_of_dvd_sub_lt {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (p : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a = b := by
  have hnat : p ∣ ((a : ℤ) - (b : ℤ)).natAbs := Int.natCast_dvd.mp h
  have hlt : ((a : ℤ) - (b : ℤ)).natAbs < p := by omega
  have hz : ((a : ℤ) - (b : ℤ)).natAbs = 0 := nat_eq_zero_of_dvd_of_lt hlt hnat
  omega

private lemma mul_add_eq_mul_add_iff {M a b r₁ r₂ : ℕ}
    (h1 : r₁ < M) (h2 : r₂ < M) (heq : M * a + r₁ = M * b + r₂) :
    a = b ∧ r₁ = r₂ := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq' | hgt
    · have hle : M * (a + 1) ≤ M * b := Nat.mul_le_mul_left M hlt
      have hmul : M * (a + 1) = M * a + M := by ring
      omega
    · exact heq'
    · have hle : M * (b + 1) ≤ M * a := Nat.mul_le_mul_left M hgt
      have hmul : M * (b + 1) = M * b + M := by ring
      omega
  subst hab
  exact ⟨rfl, by omega⟩

/-- Canonical representative of `x : ℤ` in `{0, ..., p - 1}` (for `p > 0`). -/
def modNat (p : ℕ) (x : ℤ) : ℕ :=
  match x with
  | Int.ofNat n => n % p
  | Int.negSucc n => p - 1 - n % p

private lemma modNat_lt {p : ℕ} (hp : 0 < p) (x : ℤ) : modNat p x < p := by
  cases x with
  | ofNat n => exact Nat.mod_lt n hp
  | negSucc n =>
    have h := Nat.mod_lt n hp
    dsimp only [modNat]
    omega

private lemma dvd_sub_modNat {p : ℕ} (hp : 0 < p) (x : ℤ) :
    (p : ℤ) ∣ x - (modNat p x : ℤ) := by
  cases x with
  | ofNat n =>
    refine ⟨((n / p : ℕ) : ℤ), ?_⟩
    have h := Nat.div_add_mod n p
    have hcast : (p : ℤ) * ((n / p : ℕ) : ℤ) + ((n % p : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h
    change (n : ℤ) - ((n % p : ℕ) : ℤ) = (p : ℤ) * ((n / p : ℕ) : ℤ)
    omega
  | negSucc n =>
    refine ⟨-(((n / p : ℕ) : ℤ) + 1), ?_⟩
    have h := Nat.div_add_mod n p
    have hlt := Nat.mod_lt n hp
    have hcast : (p : ℤ) * ((n / p : ℕ) : ℤ) + ((n % p : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h
    have hsub : ((p - 1 - n % p : ℕ) : ℤ) = (p : ℤ) - 1 - ((n % p : ℕ) : ℤ) := by omega
    have hneg : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) := Int.negSucc_eq n
    have hring : (p : ℤ) * -(((n / p : ℕ) : ℤ) + 1) =
        -((p : ℤ) * ((n / p : ℕ) : ℤ)) - (p : ℤ) := by ring
    dsimp only [modNat]
    rw [hsub, hneg, hring]
    omega

private lemma dvd_modNat_sub {p : ℕ} (hp : 0 < p) (x : ℤ) :
    (p : ℤ) ∣ (modNat p x : ℤ) - x := by
  rcases dvd_sub_modNat hp x with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  have h : (modNat p x : ℤ) - x = -(x - (modNat p x : ℤ)) := by ring
  rw [h, hq]
  ring

private lemma exists_mod_inv {p : ℕ} (hp : Nat.Prime p) {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) :
    ∃ u : ℕ, u < p ∧ (p : ℤ) ∣ a * (u : ℤ) - 1 := by
  let f : ℕ → ℕ := fun k => modNat p (a * (k : ℤ))
  have hsub : (Finset.range p).image f ⊆ Finset.range p := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (modNat_lt hp.pos _)
  have hinj : Set.InjOn f ↑(Finset.range p) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := dvd_sub_modNat hp.pos (a * (k₁ : ℤ))
    have h2 := dvd_sub_modNat hp.pos (a * (k₂ : ℤ))
    have hd : (p : ℤ) ∣ a * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      have hsub' : a * ((k₁ : ℤ) - (k₂ : ℤ)) =
          (a * (k₁ : ℤ) - (f k₁ : ℤ)) - (a * (k₂ : ℤ) - (f k₂ : ℤ)) := by
        rw [heq]; ring
      rw [hsub']
      exact dvd_sub h1 h2
    rcases int_prime_dvd_mul hp hd with hpa | hpk
    · exact absurd hpa ha
    · exact eq_of_dvd_sub_lt (Finset.mem_range.mp (Finset.mem_coe.mp hk₁))
        (Finset.mem_range.mp (Finset.mem_coe.mp hk₂)) hpk
  have hcard : ((Finset.range p).image f).card = (Finset.range p).card :=
    Finset.card_image_of_injOn hinj
  have himg_eq : (Finset.range p).image f = Finset.range p :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have h1mem : 1 ∈ (Finset.range p).image f := by
    rw [himg_eq, Finset.mem_range]
    exact hp.two_le
  rcases Finset.mem_image.mp h1mem with ⟨u, hu, hfu⟩
  refine ⟨u, Finset.mem_range.mp hu, ?_⟩
  have h := dvd_sub_modNat hp.pos (a * (u : ℤ))
  simpa [f, hfu] using h

/-- `x` is a nonzero quadratic residue modulo `p`. -/
def IsQR (p : ℕ) (x : ℤ) : Prop :=
  ¬ ((p : ℤ) ∣ x) ∧ ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 - x

private lemma isQR_congr {p : ℕ} {x y : ℤ} (h : (p : ℤ) ∣ x - y) :
    IsQR p x ↔ IsQR p y := by
  constructor
  · rintro ⟨hx, t, ht⟩
    refine ⟨?_, t, ?_⟩
    · intro hy
      have heq : x = (x - y) + y := by ring
      rw [heq] at hx
      exact hx (dvd_add h hy)
    · have heq : t ^ 2 - y = (t ^ 2 - x) + (x - y) := by ring
      rw [heq]
      exact dvd_add ht h
  · rintro ⟨hy, t, ht⟩
    refine ⟨?_, t, ?_⟩
    · intro hx
      have heq : y = x - (x - y) := by ring
      rw [heq] at hy
      exact hy (dvd_sub hx h)
    · have heq : t ^ 2 - x = (t ^ 2 - y) - (x - y) := by ring
      rw [heq]
      exact dvd_sub ht h

private lemma isQR_mul {p : ℕ} (hp : Nat.Prime p) {x y : ℤ}
    (hx : IsQR p x) (hy : IsQR p y) : IsQR p (x * y) := by
  rcases hx with ⟨hxn, tx, htx⟩
  rcases hy with ⟨hyn, ty, hty⟩
  refine ⟨fun h => (int_prime_dvd_mul hp h).elim hxn hyn, tx * ty, ?_⟩
  have heq : (tx * ty) ^ 2 - x * y = (tx ^ 2 - x) * ty ^ 2 + x * (ty ^ 2 - y) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left htx _) (dvd_mul_of_dvd_right hty _)

private lemma isQR_sq {p : ℕ} (hp : Nat.Prime p) {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    IsQR p (u ^ 2) := by
  refine ⟨fun h => ?_, u, by simp⟩
  rw [sq] at h
  exact (int_prime_dvd_mul hp h).elim hu hu

private lemma isQR_of_mul_sq {p : ℕ} (hp : Nat.Prime p) {x u : ℤ}
    (hu : ¬ ((p : ℤ) ∣ u)) (h : IsQR p (x * u ^ 2)) : IsQR p x := by
  obtain ⟨w, _, hw⟩ := exists_mod_inv hp hu
  rcases h with ⟨hnd, t, ht⟩
  refine ⟨fun hx => hnd (dvd_mul_of_dvd_left hx _), t * (w : ℤ), ?_⟩
  have heq : (t * (w : ℤ)) ^ 2 - x =
      (w : ℤ) ^ 2 * (t ^ 2 - x * u ^ 2) + x * (u * (w : ℤ) + 1) * (u * (w : ℤ) - 1) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right hw _)

private lemma isQR_mul_qnr_not_isQR {p : ℕ} (hp : Nat.Prime p) {x y : ℤ}
    (hx : IsQR p x) (hyq : ¬ IsQR p y) : ¬ IsQR p (x * y) := by
  intro hxy
  rcases hx with ⟨hxn, t, ht⟩
  have ht_nd : ¬ ((p : ℤ) ∣ t) := by
    intro hpt
    have hpt2 : (p : ℤ) ∣ t ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hpt t
    have heq : x = t ^ 2 - (t ^ 2 - x) := by ring
    rw [heq] at hxn
    exact hxn (dvd_sub hpt2 ht)
  have hcongr : (p : ℤ) ∣ x * y - y * t ^ 2 := by
    have heq : x * y - y * t ^ 2 = -(y * (t ^ 2 - x)) := by ring
    rw [heq]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right ht _)
  have hyt2 : IsQR p (y * t ^ 2) := (isQR_congr hcongr).mp hxy
  exact hyq (isQR_of_mul_sq hp ht_nd hyt2)

/-- For an odd prime `p`, the product of two quadratic non-residues is a quadratic residue. -/
private lemma qnr_mul_qnr_isQR {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {x y : ℤ}
    (hxn : ¬ ((p : ℤ) ∣ x)) (hxq : ¬ IsQR p x)
    (hyn : ¬ ((p : ℤ) ∣ y)) (hyq : ¬ IsQR p y) : IsQR p (x * y) := by
  classical
  let U : Finset ℕ := Finset.Ico 1 p
  let QRSet : Finset ℕ := U.filter (fun (r : ℕ) => IsQR p (r : ℤ))
  let QNRSet : Finset ℕ := U.filter (fun (r : ℕ) => ¬ IsQR p (r : ℤ))
  let F : ℕ → Finset ℕ := fun r => U.filter (fun k => modNat p ((k : ℤ) ^ 2) = r)
  have hU_part : U = QRSet.biUnion F := by
    ext k
    simp only [Finset.mem_biUnion, QRSet, F, Finset.mem_filter]
    constructor
    · intro hk
      have hk1 : 1 ≤ k ∧ k < p := Finset.mem_Ico.mp hk
      have hk_nd : ¬ ((p : ℤ) ∣ (k : ℤ)) := by
        intro hd
        have hnat : p ∣ k := by exact_mod_cast hd
        have hz := nat_eq_zero_of_dvd_of_lt hk1.2 hnat
        omega
      let r := modNat p ((k : ℤ) ^ 2)
      have hr_lt : r < p := modNat_lt hp.pos _
      have hr_congr : (p : ℤ) ∣ (k : ℤ) ^ 2 - (r : ℤ) := dvd_sub_modNat hp.pos _
      have hr_qr : IsQR p (r : ℤ) := (isQR_congr hr_congr).mp (isQR_sq hp hk_nd)
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0] at hr_qr
        exact hr_qr.1 (by simp)
      exact ⟨r, ⟨Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩, hr_qr⟩, hk, rfl⟩
    · rintro ⟨_, _, hk, _⟩
      exact hk
  have hF_disj : Set.PairwiseDisjoint (↑QRSet) F := by
    intro r₁ _ r₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [F, Finset.mem_filter] at hk₁ hk₂
    exact hne (hk₁.2.symm.trans hk₂.2)
  have hF_card : ∀ r ∈ QRSet, (F r).card = 2 := by
    intro r hr
    have hr_mem : r ∈ U := (Finset.mem_filter.mp hr).1
    have hr_qr : IsQR p (r : ℤ) := (Finset.mem_filter.mp hr).2
    have hr_bounds := Finset.mem_Ico.mp hr_mem
    rcases hr_qr with ⟨hr_nd, t, ht⟩
    let k₁ := modNat p t
    have hk₁_lt : k₁ < p := modNat_lt hp.pos t
    have hk₁_sub : (p : ℤ) ∣ t - (k₁ : ℤ) := dvd_sub_modNat hp.pos t
    have hk₁_sq : (p : ℤ) ∣ (k₁ : ℤ) ^ 2 - (r : ℤ) := by
      have heq : (k₁ : ℤ) ^ 2 - (r : ℤ) =
          (t ^ 2 - (r : ℤ)) - (t + (k₁ : ℤ)) * (t - (k₁ : ℤ)) := by ring
      rw [heq]
      exact dvd_sub ht (dvd_mul_of_dvd_right hk₁_sub _)
    have hk₁_pos : 1 ≤ k₁ := by
      by_contra h0
      have hk0 : k₁ = 0 := by omega
      rw [hk0] at hk₁_sq
      have hpr : (p : ℤ) ∣ (r : ℤ) := by
        have heq : (r : ℤ) = -((0 : ℤ) ^ 2 - (r : ℤ)) := by ring
        rw [heq]; exact dvd_neg.mpr hk₁_sq
      exact hr_nd hpr
    let k₂ := p - k₁
    have hk₂_pos : 1 ≤ k₂ := by omega
    have hk₂_lt : k₂ < p := by omega
    have hk_ne : k₁ ≠ k₂ := by
      intro heq
      have h2k : 2 * k₁ = p := by omega
      have hd2 : (p : ℤ) ∣ (2 : ℤ) * (k₁ : ℤ) := ⟨1, by omega⟩
      rcases int_prime_dvd_mul hp hd2 with h2 | hk1d
      · exact int_prime_not_dvd_two hp hp2 h2
      · have hnat : p ∣ k₁ := by exact_mod_cast hk1d
        have hz := nat_eq_zero_of_dvd_of_lt hk₁_lt hnat
        omega
    have hF_eq : F r = ({k₁, k₂} : Finset ℕ) := by
      ext k
      simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hkU, hmod⟩
        have hk_bounds := Finset.mem_Ico.mp hkU
        have hksq : (p : ℤ) ∣ (k : ℤ) ^ 2 - (r : ℤ) := by
          have h := dvd_sub_modNat hp.pos ((k : ℤ) ^ 2)
          simpa [hmod] using h
        have hdiff : (p : ℤ) ∣ ((k : ℤ) - (k₁ : ℤ)) * ((k : ℤ) + (k₁ : ℤ)) := by
          have heq : ((k : ℤ) - (k₁ : ℤ)) * ((k : ℤ) + (k₁ : ℤ)) =
              ((k : ℤ) ^ 2 - (r : ℤ)) - ((k₁ : ℤ) ^ 2 - (r : ℤ)) := by ring
          rw [heq]
          exact dvd_sub hksq hk₁_sq
        rcases int_prime_dvd_mul hp hdiff with hsub | hadd
        · exact Or.inl (eq_of_dvd_sub_lt hk_bounds.2 hk₁_lt hsub)
        · have hnat : p ∣ k + k₁ := by exact_mod_cast hadd
          rcases hnat with ⟨q, hq⟩
          have hq1 : q = 1 := by
            rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | hge
            · omega
            · rfl
            · have hmul : 2 * p ≤ p * q := by
                calc 2 * p = p * 2 := by ring
                  _ ≤ p * q := Nat.mul_le_mul_left p hge
              omega
          rw [hq1, mul_one] at hq
          right; dsimp only [k₂]; omega
      · rintro (rfl | rfl)
        · refine ⟨Finset.mem_Ico.mpr ⟨hk₁_pos, hk₁_lt⟩, ?_⟩
          have h1 := dvd_sub_modNat hp.pos ((k₁ : ℤ) ^ 2)
          have hd : (p : ℤ) ∣ (modNat p ((k₁ : ℤ) ^ 2) : ℤ) - (r : ℤ) := by
            have heq : (modNat p ((k₁ : ℤ) ^ 2) : ℤ) - (r : ℤ) =
                ((k₁ : ℤ) ^ 2 - (r : ℤ)) - ((k₁ : ℤ) ^ 2 - (modNat p ((k₁ : ℤ) ^ 2) : ℤ)) := by ring
            rw [heq]; exact dvd_sub hk₁_sq h1
          exact eq_of_dvd_sub_lt (modNat_lt hp.pos _) hr_bounds.2 hd
        · refine ⟨Finset.mem_Ico.mpr ⟨hk₂_pos, hk₂_lt⟩, ?_⟩
          have hk₂_cast : (k₂ : ℤ) = (p : ℤ) - (k₁ : ℤ) := by omega
          have hk₂_sq : (p : ℤ) ∣ (k₂ : ℤ) ^ 2 - (r : ℤ) := by
            have heq : (k₂ : ℤ) ^ 2 - (r : ℤ) =
                ((k₁ : ℤ) ^ 2 - (r : ℤ)) + (p : ℤ) * ((p : ℤ) - 2 * (k₁ : ℤ)) := by
              rw [hk₂_cast]; ring
            rw [heq]
            exact dvd_add hk₁_sq (dvd_mul_right _ _)
          have h1 := dvd_sub_modNat hp.pos ((k₂ : ℤ) ^ 2)
          have hd : (p : ℤ) ∣ (modNat p ((k₂ : ℤ) ^ 2) : ℤ) - (r : ℤ) := by
            have heq : (modNat p ((k₂ : ℤ) ^ 2) : ℤ) - (r : ℤ) =
                ((k₂ : ℤ) ^ 2 - (r : ℤ)) - ((k₂ : ℤ) ^ 2 - (modNat p ((k₂ : ℤ) ^ 2) : ℤ)) := by ring
            rw [heq]; exact dvd_sub hk₂_sq h1
          exact eq_of_dvd_sub_lt (modNat_lt hp.pos _) hr_bounds.2 hd
    rw [hF_eq, Finset.card_pair hk_ne]
  have hU_card : U.card = 2 * QRSet.card := by
    conv_lhs => rw [hU_part]
    rw [Finset.card_biUnion hF_disj, Finset.sum_congr rfl hF_card, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hsplit : QRSet.card + QNRSet.card = U.card :=
    card_filter_add_card_filter_not U (fun (r : ℕ) => IsQR p (r : ℤ))
  have hQR_eq_QNR : QRSet.card = QNRSet.card := by omega
  let g : ℕ → ℕ := fun r => modNat p (x * (r : ℤ))
  have hg_inj : Set.InjOn g ↑U := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := dvd_sub_modNat hp.pos (x * (r₁ : ℤ))
    have h2 := dvd_sub_modNat hp.pos (x * (r₂ : ℤ))
    have hd : (p : ℤ) ∣ x * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      have hsub : x * ((r₁ : ℤ) - (r₂ : ℤ)) =
          (x * (r₁ : ℤ) - (g r₁ : ℤ)) - (x * (r₂ : ℤ) - (g r₂ : ℤ)) := by rw [heq]; ring
      rw [hsub]; exact dvd_sub h1 h2
    rcases int_prime_dvd_mul hp hd with hpx | hpr
    · exact absurd hpx hxn
    · exact eq_of_dvd_sub_lt (Finset.mem_Ico.mp (Finset.mem_coe.mp hr₁)).2
        (Finset.mem_Ico.mp (Finset.mem_coe.mp hr₂)).2 hpr
  have hg_mem_U : ∀ r ∈ U, g r ∈ U := by
    intro r hr
    have hr_b := Finset.mem_Ico.mp hr
    have hr_nd : ¬ ((p : ℤ) ∣ (r : ℤ)) := by
      intro hd
      have hnat : p ∣ r := by exact_mod_cast hd
      have hz := nat_eq_zero_of_dvd_of_lt hr_b.2 hnat
      omega
    have hxr_nd : ¬ ((p : ℤ) ∣ x * (r : ℤ)) := fun h =>
      (int_prime_dvd_mul hp h).elim hxn hr_nd
    have hlt := modNat_lt hp.pos (x * (r : ℤ))
    have hpos : 1 ≤ g r := by
      by_contra h0
      have hgr0 : g r = 0 := by omega
      have h := dvd_sub_modNat hp.pos (x * (r : ℤ))
      rw [show modNat p (x * (r : ℤ)) = 0 from hgr0] at h
      exact hxr_nd (by simpa using h)
    exact Finset.mem_Ico.mpr ⟨hpos, hlt⟩
  have hg_qr_sub : QRSet.image g ⊆ QNRSet := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    have hrU := (Finset.mem_filter.mp hr).1
    have hrQR := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨hg_mem_U r hrU, ?_⟩
    have hcongr : (p : ℤ) ∣ (r : ℤ) * x - (g r : ℤ) := by
      have h := dvd_sub_modNat hp.pos (x * (r : ℤ))
      simpa [mul_comm] using h
    intro hqr
    have hrx : IsQR p ((r : ℤ) * x) := (isQR_congr hcongr).mpr hqr
    exact isQR_mul_qnr_not_isQR hp hrQR hxq hrx
  have hg_qr_eq : QRSet.image g = QNRSet := by
    have hcard : (QRSet.image g).card = QRSet.card :=
      Finset.card_image_of_injOn (fun a ha b hb => hg_inj (Finset.mem_filter.mp ha).1
        (Finset.mem_filter.mp hb).1)
    exact Finset.eq_of_subset_of_card_le hg_qr_sub (by omega)
  let ry := modNat p y
  have hry_lt : ry < p := modNat_lt hp.pos y
  have hry_congr : (p : ℤ) ∣ y - (ry : ℤ) := dvd_sub_modNat hp.pos y
  have hry_pos : 1 ≤ ry := by
    by_contra h0
    have h0' : ry = 0 := by omega
    rw [h0'] at hry_congr
    exact hyn (by simpa using hry_congr)
  have hry_U : ry ∈ U := Finset.mem_Ico.mpr ⟨hry_pos, hry_lt⟩
  have hry_qnr : ry ∈ QNRSet :=
    Finset.mem_filter.mpr ⟨hry_U, fun h => hyq ((isQR_congr hry_congr).mpr h)⟩
  by_contra hnot
  have hxy_congr : (p : ℤ) ∣ x * y - (g ry : ℤ) := by
    have h1 := dvd_sub_modNat hp.pos (x * (ry : ℤ))
    have heq : x * y - (g ry : ℤ) = x * (y - (ry : ℤ)) + (x * (ry : ℤ) - (g ry : ℤ)) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right hry_congr _) h1
  have hgry_qnr : g ry ∈ QNRSet :=
    Finset.mem_filter.mpr ⟨hg_mem_U ry hry_U, fun h => hnot ((isQR_congr hxy_congr).mpr h)⟩
  rw [← hg_qr_eq] at hgry_qnr
  rcases Finset.mem_image.mp hgry_qnr with ⟨r', hr', hgr'⟩
  have hr'_eq : r' = ry := hg_inj (Finset.mem_filter.mp hr').1 hry_U hgr'
  rw [hr'_eq] at hr'
  exact (Finset.mem_filter.mp hry_qnr).2 (Finset.mem_filter.mp hr').2

/-! ### 2.2: Exact Root Count of Modular Quadratic Pencils -/

/-- Modular quadratic-pencil solutions `k ∈ {0, ..., p - 1}` to
`u * k² + v * (S - k)² ≡ R (mod p)`. -/
def modQuadReps (p : ℕ) (u v S R : ℤ) : Finset ℕ :=
  (Finset.range p).filter (fun k => (p : ℤ) ∣ u * (k : ℤ) ^ 2 + v * (S - (k : ℤ)) ^ 2 - R)

private lemma sum_modQuadReps_eq (p : ℕ) (hp : 0 < p) (u v S : ℤ) :
    ∑ R ∈ Finset.range p, (modQuadReps p u v S (R : ℤ)).card = p := by
  have hpart : Finset.range p =
      (Finset.range p).biUnion (fun (R : ℕ) => modQuadReps p u v S (R : ℤ)) := by
    ext k
    simp only [Finset.mem_biUnion, modQuadReps, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hk
      let R := modNat p (u * (k : ℤ) ^ 2 + v * (S - (k : ℤ)) ^ 2)
      exact ⟨R, modNat_lt hp _, hk, dvd_sub_modNat hp _⟩
    · rintro ⟨_, _, hk, _⟩
      exact hk
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range p))
      (fun (R : ℕ) => modQuadReps p u v S (R : ℤ)) := by
    intro R₁ hR₁ R₂ hR₂ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    have hd : (p : ℤ) ∣ (R₁ : ℤ) - (R₂ : ℤ) := by
      have heq : (R₁ : ℤ) - (R₂ : ℤ) =
          (u * (k : ℤ) ^ 2 + v * (S - (k : ℤ)) ^ 2 - (R₂ : ℤ)) -
          (u * (k : ℤ) ^ 2 + v * (S - (k : ℤ)) ^ 2 - (R₁ : ℤ)) := by ring
      rw [heq]; exact dvd_sub h2 h1
    exact hne (eq_of_dvd_sub_lt (Finset.mem_range.mp (Finset.mem_coe.mp hR₁))
      (Finset.mem_range.mp (Finset.mem_coe.mp hR₂)) hd)
  calc ∑ R ∈ Finset.range p, (modQuadReps p u v S (R : ℤ)).card
      = ((Finset.range p).biUnion (fun (R : ℕ) => modQuadReps p u v S (R : ℤ))).card :=
          (Finset.card_biUnion hdisj).symm
    _ = (Finset.range p).card := by rw [← hpart]
    _ = p := Finset.card_range p

private lemma modQuadReps_mem_iff_disc {p : ℕ} (hp : Nat.Prime p) {u v S R : ℤ}
    (huv : ¬ ((p : ℤ) ∣ u + v)) {k : ℕ} (hk : k < p) :
    k ∈ modQuadReps p u v S R ↔
      (p : ℤ) ∣ ((u + v) * (k : ℤ) - v * S) ^ 2 - ((u + v) * R - u * v * S ^ 2) := by
  have hid : ((u + v) * (k : ℤ) - v * S) ^ 2 - ((u + v) * R - u * v * S ^ 2) =
      (u + v) * (u * (k : ℤ) ^ 2 + v * (S - (k : ℤ)) ^ 2 - R) := by ring
  simp only [modQuadReps, Finset.mem_filter, Finset.mem_range, hk, true_and]
  rw [hid]
  constructor
  · intro h; exact dvd_mul_of_dvd_right h _
  · intro h; exact (int_prime_dvd_mul hp h).elim (fun h' => absurd h' huv) id

/-- Exact root-count trichotomy for `modQuadReps p u v S R` in terms of
`Δ = (u + v) * R - u * v * S²`. -/
lemma modQuadReps_card_zero {p : ℕ} (hp : Nat.Prime p) {u v S R : ℤ}
    (huv : ¬ ((p : ℤ) ∣ u + v))
    (hnd : ¬ ((p : ℤ) ∣ (u + v) * R - u * v * S ^ 2))
    (hnqr : ¬ IsQR p ((u + v) * R - u * v * S ^ 2)) :
    (modQuadReps p u v S R).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  have hk_lt : k < p := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have hd := (modQuadReps_mem_iff_disc hp huv hk_lt).mp hk
  exact hnqr ⟨hnd, (u + v) * (k : ℤ) - v * S, hd⟩

lemma modQuadReps_card_one {p : ℕ} (hp : Nat.Prime p) {u v S R : ℤ}
    (huv : ¬ ((p : ℤ) ∣ u + v))
    (hzero : (p : ℤ) ∣ (u + v) * R - u * v * S ^ 2) :
    (modQuadReps p u v S R).card = 1 := by
  obtain ⟨w, _, hw⟩ := exists_mod_inv hp huv
  let k₀ := modNat p ((w : ℤ) * v * S)
  have hk₀_lt : k₀ < p := modNat_lt hp.pos _
  have hlin₀ : (p : ℤ) ∣ (u + v) * (k₀ : ℤ) - v * S := by
    have h1 := dvd_modNat_sub hp.pos ((w : ℤ) * v * S)
    have heq : (u + v) * (k₀ : ℤ) - v * S =
        (u + v) * ((k₀ : ℤ) - (w : ℤ) * v * S) + v * S * ((u + v) * (w : ℤ) - 1) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hw _)
  have hset : modQuadReps p u v S R = {k₀} := by
    ext k
    simp only [Finset.mem_singleton]
    constructor
    · intro hk
      have hk_lt : k < p := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hd := (modQuadReps_mem_iff_disc hp huv hk_lt).mp hk
      have hsq : (p : ℤ) ∣ ((u + v) * (k : ℤ) - v * S) ^ 2 := by
        have heq : ((u + v) * (k : ℤ) - v * S) ^ 2 =
            (((u + v) * (k : ℤ) - v * S) ^ 2 - ((u + v) * R - u * v * S ^ 2)) +
            ((u + v) * R - u * v * S ^ 2) := by ring
        rw [heq]; exact dvd_add hd hzero
      rw [sq] at hsq
      have hlin : (p : ℤ) ∣ (u + v) * (k : ℤ) - v * S :=
        (int_prime_dvd_mul hp hsq).elim id id
      have hdiff : (p : ℤ) ∣ (u + v) * ((k : ℤ) - (k₀ : ℤ)) := by
        have heq : (u + v) * ((k : ℤ) - (k₀ : ℤ)) =
            ((u + v) * (k : ℤ) - v * S) - ((u + v) * (k₀ : ℤ) - v * S) := by ring
        rw [heq]; exact dvd_sub hlin hlin₀
      rcases int_prime_dvd_mul hp hdiff with h1 | h2
      · exact absurd h1 huv
      · exact eq_of_dvd_sub_lt hk_lt hk₀_lt h2
    · rintro rfl
      rw [modQuadReps_mem_iff_disc hp huv hk₀_lt]
      have hsq : (p : ℤ) ∣ ((u + v) * (k₀ : ℤ) - v * S) ^ 2 := by
        rw [sq]; exact dvd_mul_of_dvd_left hlin₀ _
      exact dvd_sub hsq hzero
  rw [hset, Finset.card_singleton]

lemma modQuadReps_card_two {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {u v S R : ℤ}
    (huv : ¬ ((p : ℤ) ∣ u + v))
    (hqr : IsQR p ((u + v) * R - u * v * S ^ 2)) :
    (modQuadReps p u v S R).card = 2 := by
  obtain ⟨w, _, hw⟩ := exists_mod_inv hp huv
  rcases hqr with ⟨hnd, t, ht⟩
  have ht_nd : ¬ ((p : ℤ) ∣ t) := by
    intro hpt
    have hpt2 : (p : ℤ) ∣ t ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hpt t
    have heq : (u + v) * R - u * v * S ^ 2 =
        t ^ 2 - (t ^ 2 - ((u + v) * R - u * v * S ^ 2)) := by ring
    rw [heq] at hnd
    exact hnd (dvd_sub hpt2 ht)
  let k₁ := modNat p ((w : ℤ) * (v * S + t))
  let k₂ := modNat p ((w : ℤ) * (v * S - t))
  have hk₁_lt : k₁ < p := modNat_lt hp.pos _
  have hk₂_lt : k₂ < p := modNat_lt hp.pos _
  have hlin₁ : (p : ℤ) ∣ (u + v) * (k₁ : ℤ) - v * S - t := by
    have h1 := dvd_modNat_sub hp.pos ((w : ℤ) * (v * S + t))
    have heq : (u + v) * (k₁ : ℤ) - v * S - t =
        (u + v) * ((k₁ : ℤ) - (w : ℤ) * (v * S + t)) +
        (v * S + t) * ((u + v) * (w : ℤ) - 1) := by ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hw _)
  have hlin₂ : (p : ℤ) ∣ (u + v) * (k₂ : ℤ) - v * S + t := by
    have h2 := dvd_modNat_sub hp.pos ((w : ℤ) * (v * S - t))
    have heq : (u + v) * (k₂ : ℤ) - v * S + t =
        (u + v) * ((k₂ : ℤ) - (w : ℤ) * (v * S - t)) +
        (v * S - t) * ((u + v) * (w : ℤ) - 1) := by ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right hw _)
  have hk_ne : k₁ ≠ k₂ := by
    intro heq
    have h2t : (p : ℤ) ∣ (2 : ℤ) * t := by
      have hid : (2 : ℤ) * t =
          ((u + v) * (k₂ : ℤ) - v * S + t) - ((u + v) * (k₁ : ℤ) - v * S - t) := by
        rw [heq]; ring
      rw [hid]; exact dvd_sub hlin₂ hlin₁
    exact (int_prime_dvd_mul hp h2t).elim (int_prime_not_dvd_two hp hp2) ht_nd
  have hset : modQuadReps p u v S R = {k₁, k₂} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      have hk_lt : k < p := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hd := (modQuadReps_mem_iff_disc hp huv hk_lt).mp hk
      have hprod : (p : ℤ) ∣
          (((u + v) * (k : ℤ) - v * S) - t) * (((u + v) * (k : ℤ) - v * S) + t) := by
        have hid : (((u + v) * (k : ℤ) - v * S) - t) * (((u + v) * (k : ℤ) - v * S) + t) =
            (((u + v) * (k : ℤ) - v * S) ^ 2 - ((u + v) * R - u * v * S ^ 2)) -
            (t ^ 2 - ((u + v) * R - u * v * S ^ 2)) := by ring
        rw [hid]; exact dvd_sub hd ht
      rcases int_prime_dvd_mul hp hprod with hminus | hplus
      · left
        have hdiff : (p : ℤ) ∣ (u + v) * ((k : ℤ) - (k₁ : ℤ)) := by
          have hid : (u + v) * ((k : ℤ) - (k₁ : ℤ)) =
              (((u + v) * (k : ℤ) - v * S) - t) - ((u + v) * (k₁ : ℤ) - v * S - t) := by ring
          rw [hid]; exact dvd_sub hminus hlin₁
        exact (int_prime_dvd_mul hp hdiff).elim (fun h => absurd h huv)
          (eq_of_dvd_sub_lt hk_lt hk₁_lt)
      · right
        have hdiff : (p : ℤ) ∣ (u + v) * ((k : ℤ) - (k₂ : ℤ)) := by
          have hid : (u + v) * ((k : ℤ) - (k₂ : ℤ)) =
              (((u + v) * (k : ℤ) - v * S) + t) - ((u + v) * (k₂ : ℤ) - v * S + t) := by ring
          rw [hid]; exact dvd_sub hplus hlin₂
        exact (int_prime_dvd_mul hp hdiff).elim (fun h => absurd h huv)
          (eq_of_dvd_sub_lt hk_lt hk₂_lt)
    · rintro (rfl | rfl)
      · rw [modQuadReps_mem_iff_disc hp huv hk₁_lt]
        have hid : ((u + v) * (k₁ : ℤ) - v * S) ^ 2 - ((u + v) * R - u * v * S ^ 2) =
            (((u + v) * (k₁ : ℤ) - v * S) + t) * ((u + v) * (k₁ : ℤ) - v * S - t) +
            (t ^ 2 - ((u + v) * R - u * v * S ^ 2)) := by ring
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hlin₁ _) ht
      · rw [modQuadReps_mem_iff_disc hp huv hk₂_lt]
        have hid : ((u + v) * (k₂ : ℤ) - v * S) ^ 2 - ((u + v) * R - u * v * S ^ 2) =
            (((u + v) * (k₂ : ℤ) - v * S) - t) * ((u + v) * (k₂ : ℤ) - v * S + t) +
            (t ^ 2 - ((u + v) * R - u * v * S ^ 2)) := by ring
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hlin₂ _) ht
  rw [hset, Finset.card_pair hk_ne]

lemma modQuadReps_card_le_two {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {u v S R : ℤ}
    (huv : ¬ ((p : ℤ) ∣ u + v)) :
    (modQuadReps p u v S R).card ≤ 2 := by
  by_cases h0 : (p : ℤ) ∣ (u + v) * R - u * v * S ^ 2
  · rw [modQuadReps_card_one hp huv h0]; omega
  · by_cases hq : IsQR p ((u + v) * R - u * v * S ^ 2)
    · rw [modQuadReps_card_two hp hp2 huv hq]
    · rw [modQuadReps_card_zero hp huv h0 hq]; omega

/-! ### 2.3: Theorem 21A (Erdős–Turán Quadratic Pencil & Diffuse Piece B Lift) -/

/-- Element `3 * p * k + (c * k²) % p` of the `c`-th Erdős–Turán quadratic window. -/
def quadElem (p c k : ℕ) : ℕ :=
  3 * p * k + (c * k ^ 2) % p

/-- The `c`-th quadratic window `H_c = {3pk + (ck² mod p) : 0 ≤ k < p}`. -/
def quadWindow (p c : ℕ) : Finset ℕ :=
  (Finset.range p).image (quadElem p c)

/-- Non-product, zero-translate Diffuse Piece B lift `⋃_{c=1}^{(p-1)/2} (m * u(c) + H_c)`. -/
def quadPencilLift (p m : ℕ) (u : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((p - 1) / 2)).biUnion (fun c => shiftSet (m * u c) (quadWindow p c))

lemma quadElem_lt {p c k : ℕ} (hp : 0 < p) (hk : k < p) :
    quadElem p c k < 3 * p ^ 2 := by
  have hmod : (c * k ^ 2) % p < p := Nat.mod_lt _ hp
  have hle : 3 * p * (k + 1) ≤ 3 * p * p := Nat.mul_le_mul_left (3 * p) hk
  have h1 : 3 * p * (k + 1) = 3 * p * k + 3 * p := by ring
  have h2 : 3 * p ^ 2 = 3 * p * p := by ring
  unfold quadElem
  omega

lemma quadWindow_lt {p c x : ℕ} (hp : 0 < p) (hx : x ∈ quadWindow p c) :
    x < 3 * p ^ 2 := by
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  exact quadElem_lt hp (Finset.mem_range.mp hk)

lemma quadElem_div {p c k : ℕ} (hp : 0 < p) :
    quadElem p c k / (3 * p) = k := by
  unfold quadElem
  have hmod : (c * k ^ 2) % p < 3 * p := lt_of_lt_of_le (Nat.mod_lt _ hp) (by omega)
  have hmul : 3 * p * k + (c * k ^ 2) % p = (c * k ^ 2) % p + (3 * p) * k := by ring
  rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 3 * p), Nat.div_eq_of_lt hmod, zero_add]

lemma quadWindow_card {p : ℕ} (hp : 0 < p) (c : ℕ) :
    (quadWindow p c).card = p := by
  unfold quadWindow
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ _ k₂ _ heq
  have hd := congrArg (fun n => n / (3 * p)) heq
  simpa [quadElem_div hp] using hd

private lemma quadElem_add_unpack {p c₁ c₂ k₁ k₂ s : ℕ} (hp : 0 < p)
    (heq : quadElem p c₁ k₁ + quadElem p c₂ k₂ = s) :
    k₁ + k₂ = s / (3 * p) ∧
    (p : ℤ) ∣ (c₁ : ℤ) * (k₁ : ℤ) ^ 2 + (c₂ : ℤ) * (k₂ : ℤ) ^ 2 - ((s % (3 * p) : ℕ) : ℤ) := by
  have hmod₁ : (c₁ * k₁ ^ 2) % p < p := Nat.mod_lt _ hp
  have hmod₂ : (c₂ * k₂ ^ 2) % p < p := Nat.mod_lt _ hp
  have hr_lt : (c₁ * k₁ ^ 2) % p + (c₂ * k₂ ^ 2) % p < 3 * p := by omega
  have hs_lt : s % (3 * p) < 3 * p := Nat.mod_lt s (by omega)
  have hsum : 3 * p * (k₁ + k₂) + ((c₁ * k₁ ^ 2) % p + (c₂ * k₂ ^ 2) % p) =
      3 * p * (s / (3 * p)) + s % (3 * p) := by
    have hdiv := Nat.div_add_mod s (3 * p)
    have hlhs : quadElem p c₁ k₁ + quadElem p c₂ k₂ =
        3 * p * (k₁ + k₂) + ((c₁ * k₁ ^ 2) % p + (c₂ * k₂ ^ 2) % p) := by
      unfold quadElem; ring
    omega
  obtain ⟨hk_eq, hr_eq⟩ := mul_add_eq_mul_add_iff hr_lt hs_lt hsum
  refine ⟨hk_eq, ?_⟩
  have hd₁ : (p : ℤ) ∣ (c₁ : ℤ) * (k₁ : ℤ) ^ 2 - (((c₁ * k₁ ^ 2) % p : ℕ) : ℤ) := by
    refine ⟨((c₁ * k₁ ^ 2) / p : ℕ), ?_⟩
    have h := Nat.div_add_mod (c₁ * k₁ ^ 2) p
    have hcast : (p : ℤ) * ((c₁ * k₁ ^ 2) / p : ℕ) + (((c₁ * k₁ ^ 2) % p : ℕ) : ℤ) =
        (c₁ : ℤ) * (k₁ : ℤ) ^ 2 := by exact_mod_cast h
    omega
  have hd₂ : (p : ℤ) ∣ (c₂ : ℤ) * (k₂ : ℤ) ^ 2 - (((c₂ * k₂ ^ 2) % p : ℕ) : ℤ) := by
    refine ⟨((c₂ * k₂ ^ 2) / p : ℕ), ?_⟩
    have h := Nat.div_add_mod (c₂ * k₂ ^ 2) p
    have hcast : (p : ℤ) * ((c₂ * k₂ ^ 2) / p : ℕ) + (((c₂ * k₂ ^ 2) % p : ℕ) : ℤ) =
        (c₂ : ℤ) * (k₂ : ℤ) ^ 2 := by exact_mod_cast h
    omega
  have hrcast : (((c₁ * k₁ ^ 2) % p : ℕ) : ℤ) + (((c₂ * k₂ ^ 2) % p : ℕ) : ℤ) =
      ((s % (3 * p) : ℕ) : ℤ) := by exact_mod_cast hr_eq
  have hid : (c₁ : ℤ) * (k₁ : ℤ) ^ 2 + (c₂ : ℤ) * (k₂ : ℤ) ^ 2 - ((s % (3 * p) : ℕ) : ℤ) =
      ((c₁ : ℤ) * (k₁ : ℤ) ^ 2 - (((c₁ * k₁ ^ 2) % p : ℕ) : ℤ)) +
      ((c₂ : ℤ) * (k₂ : ℤ) ^ 2 - (((c₂ * k₂ ^ 2) % p : ℕ) : ℤ)) := by omega
  rw [hid]
  exact dvd_add hd₁ hd₂

lemma crossSumReps_quadWindow_le_modQuadReps {p c₁ c₂ : ℕ} (hp : 0 < p) (s : ℕ) :
    (crossSumReps (quadWindow p c₁) (quadWindow p c₂) s).card ≤
      (modQuadReps p (c₁ : ℤ) (c₂ : ℤ) ((s / (3 * p) : ℕ) : ℤ) ((s % (3 * p) : ℕ) : ℤ)).card := by
  let proj : ℕ × ℕ → ℕ := fun q => q.1 / (3 * p)
  have hsub : (crossSumReps (quadWindow p c₁) (quadWindow p c₂) s).image proj ⊆
      modQuadReps p (c₁ : ℤ) (c₂ : ℤ) ((s / (3 * p) : ℕ) : ℤ) ((s % (3 * p) : ℕ) : ℤ) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨x, y⟩, hxy, rfl⟩
    simp only [crossSumReps, Finset.mem_filter, Finset.mem_product] at hxy
    rcases Finset.mem_image.mp hxy.1.1 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hxy.1.2 with ⟨k₂, hk₂, rfl⟩
    have hdiv : proj (quadElem p c₁ k₁, quadElem p c₂ k₂) = k₁ := quadElem_div hp
    rw [hdiv]
    obtain ⟨hsum, hd⟩ := quadElem_add_unpack hp hxy.2
    refine Finset.mem_filter.mpr ⟨hk₁, ?_⟩
    have hk₂_eq : ((s / (3 * p) : ℕ) : ℤ) - (k₁ : ℤ) = (k₂ : ℤ) := by omega
    rw [hk₂_eq]
    exact hd
  have hinj : Set.InjOn proj ↑(crossSumReps (quadWindow p c₁) (quadWindow p c₂) s) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, crossSumReps, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
    rcases Finset.mem_image.mp hq₁.1.1 with ⟨k₁, _, hx₁⟩
    rcases Finset.mem_image.mp hq₂.1.1 with ⟨k₂, _, hx₂⟩
    have hk_eq : k₁ = k₂ := by
      have h1 : proj q₁ = k₁ := by dsimp only [proj]; rw [← hx₁]; exact quadElem_div hp
      have h2 : proj q₂ = k₂ := by dsimp only [proj]; rw [← hx₂]; exact quadElem_div hp
      omega
    have hfst : q₁.1 = q₂.1 := by rw [← hx₁, ← hx₂, hk_eq]
    have hsnd : q₁.2 = q₂.2 := by omega
    exact Prod.ext hfst hsnd
  calc (crossSumReps (quadWindow p c₁) (quadWindow p c₂) s).card
      = ((crossSumReps (quadWindow p c₁) (quadWindow p c₂) s).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (modQuadReps p (c₁ : ℤ) (c₂ : ℤ) ((s / (3 * p) : ℕ) : ℤ) ((s % (3 * p) : ℕ) : ℤ)).card :=
          Finset.card_le_card hsub

/-- Every quadratic window `H_c` (`1 ≤ c < p`) is a Sidon set. -/
theorem quadWindow_isSidon {p c : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hc1 : 1 ≤ c) (hcp : c < p) :
    IsSidon (quadWindow p c) := by
  intro s
  refine Finset.card_le_one.mpr (fun q₁ hq₁ q₂ hq₂ => ?_)
  simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
  rcases Finset.mem_image.mp hq₁.1.1 with ⟨k₁, hk₁, hx₁⟩
  rcases Finset.mem_image.mp hq₁.1.2 with ⟨k₂, hk₂, hy₁⟩
  rcases Finset.mem_image.mp hq₂.1.1 with ⟨k₃, hk₃, hx₂⟩
  rcases Finset.mem_image.mp hq₂.1.2 with ⟨k₄, hk₄, hy₂⟩
  have hsum1 : quadElem p c k₁ + quadElem p c k₂ = s := by rw [hx₁, hy₁]; exact hq₁.2.2
  have hsum2 : quadElem p c k₃ + quadElem p c k₄ = s := by rw [hx₂, hy₂]; exact hq₂.2.2
  obtain ⟨hS1, hd1⟩ := quadElem_add_unpack hp.pos hsum1
  obtain ⟨hS2, hd2⟩ := quadElem_add_unpack hp.pos hsum2
  have hS : k₁ + k₂ = k₃ + k₄ := hS1.trans hS2.symm
  have hc_nd : ¬ ((p : ℤ) ∣ (c : ℤ)) := by
    intro hd
    have hnat : p ∣ c := by exact_mod_cast hd
    have hz := nat_eq_zero_of_dvd_of_lt hcp hnat
    omega
  have hdiff : (p : ℤ) ∣ (c : ℤ) * ((2 : ℤ) * ((k₁ : ℤ) - (k₃ : ℤ)) * ((k₁ : ℤ) - (k₄ : ℤ))) := by
    have hk2_eq : (k₂ : ℤ) = (k₃ : ℤ) + (k₄ : ℤ) - (k₁ : ℤ) := by omega
    have hid : (c : ℤ) * ((2 : ℤ) * ((k₁ : ℤ) - (k₃ : ℤ)) * ((k₁ : ℤ) - (k₄ : ℤ))) =
        ((c : ℤ) * (k₁ : ℤ) ^ 2 + (c : ℤ) * (k₂ : ℤ) ^ 2 - ((s % (3 * p) : ℕ) : ℤ)) -
        ((c : ℤ) * (k₃ : ℤ) ^ 2 + (c : ℤ) * (k₄ : ℤ) ^ 2 - ((s % (3 * p) : ℕ) : ℤ)) := by
      rw [hk2_eq]; ring
    rw [hid]; exact dvd_sub hd1 hd2
  have h2prod : (p : ℤ) ∣ (2 : ℤ) * (((k₁ : ℤ) - (k₃ : ℤ)) * ((k₁ : ℤ) - (k₄ : ℤ))) := by
    rcases int_prime_dvd_mul hp hdiff with h1 | h2
    · exact absurd h1 hc_nd
    · simpa [mul_assoc] using h2
  have hprod : (p : ℤ) ∣ ((k₁ : ℤ) - (k₃ : ℤ)) * ((k₁ : ℤ) - (k₄ : ℤ)) :=
    (int_prime_dvd_mul hp h2prod).elim (fun h => absurd h (int_prime_not_dvd_two hp hp2)) id
  rcases int_prime_dvd_mul hp hprod with h13 | h14
  · have hk13 : k₁ = k₃ := eq_of_dvd_sub_lt (Finset.mem_range.mp hk₁) (Finset.mem_range.mp hk₃) h13
    have hk24 : k₂ = k₄ := by omega
    exact Prod.ext (by rw [← hx₁, ← hx₂, hk13]) (by rw [← hy₁, ← hy₂, hk24])
  · have hk14 : k₁ = k₄ := eq_of_dvd_sub_lt (Finset.mem_range.mp hk₁) (Finset.mem_range.mp hk₄) h14
    have hk23 : k₂ = k₃ := by omega
    have hq12 : q₁.1 = q₂.2 := by rw [← hx₁, ← hy₂, hk14]
    have hq21 : q₁.2 = q₂.1 := by rw [← hy₁, ← hx₂, hk23]
    exact Prod.ext (by omega) (by omega)

/-- Pairwise non-translate overlap: for `1 ≤ i, j < p` with `i ≠ j` and every shift `t : ℤ`,
`|H_i ∩ (H_j + t)| ≤ 2`. -/
theorem quadWindow_translate_overlap_le_two {p i j : ℕ} (hp : Nat.Prime p)
    (_hi1 : 1 ≤ i) (hip : i < p) (_hj1 : 1 ≤ j) (hjp : j < p) (hij : i ≠ j) (t : ℤ) :
    ((quadWindow p i).filter (fun (x : ℕ) => ∃ y ∈ quadWindow p j, (x : ℤ) = (y : ℤ) + t)).card ≤ 2 := by
  let S : Finset ℕ := (quadWindow p i).filter
    (fun (x : ℕ) => ∃ y ∈ quadWindow p j, (x : ℤ) = (y : ℤ) + t)
  change S.card ≤ 2
  by_contra hgt
  have h3 : 3 ≤ S.card := by omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hcard1 : 2 ≤ (S.erase x₁).card := by
    have h := Finset.card_erase_add_one hx₁; omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x₁).card)
  have hx₂_ne : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂).1
  have hx₂_mem : x₂ ∈ S := (Finset.mem_erase.mp hx₂).2
  have hcard2 : 1 ≤ ((S.erase x₁).erase x₂).card := by
    have h := Finset.card_erase_add_one hx₂; omega
  obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase x₁).erase x₂).card)
  have hx₃_ne₂ : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃).1
  have hx₃_ne₁ : x₃ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1
  have hx₃_mem : x₃ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).2
  have hunpack : ∀ x ∈ S, ∃ k < p, ∃ l < p,
      x = quadElem p i k ∧ (quadElem p i k : ℤ) = (quadElem p j l : ℤ) + t := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxi, y, hyj, hxt⟩
    rcases Finset.mem_image.mp hxi with ⟨k, hk, rfl⟩
    rcases Finset.mem_image.mp hyj with ⟨l, hl, rfl⟩
    exact ⟨k, Finset.mem_range.mp hk, l, Finset.mem_range.mp hl, rfl, hxt⟩
  obtain ⟨k₁, hk₁, l₁, hl₁, hx₁_eq, ht₁⟩ := hunpack x₁ hx₁
  obtain ⟨k₂, hk₂, l₂, hl₂, hx₂_eq, ht₂⟩ := hunpack x₂ hx₂_mem
  obtain ⟨k₃, hk₃, l₃, hl₃, hx₃_eq, ht₃⟩ := hunpack x₃ hx₃_mem
  have hk₁₂ : k₁ ≠ k₂ := fun h => hx₂_ne (by rw [hx₁_eq, hx₂_eq, h])
  have hk₁₃ : k₁ ≠ k₃ := fun h => hx₃_ne₁ (by rw [hx₁_eq, hx₃_eq, h])
  have hk₂₃ : k₂ ≠ k₃ := fun h => hx₃_ne₂ (by rw [hx₂_eq, hx₃_eq, h])
  have hcast_elem : ∀ (c k : ℕ),
      (quadElem p c k : ℤ) = 3 * (p : ℤ) * (k : ℤ) + (((c * k ^ 2) % p : ℕ) : ℤ) := by
    intro c k
    unfold quadElem
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hrel : ∀ {ka la kb lb : ℕ},
      (quadElem p i ka : ℤ) = (quadElem p j la : ℤ) + t →
      (quadElem p i kb : ℤ) = (quadElem p j lb : ℤ) + t →
      (ka : ℤ) - (la : ℤ) = (kb : ℤ) - (lb : ℤ) ∧
      (p : ℤ) ∣ ((i : ℤ) - (j : ℤ)) * ((ka : ℤ) ^ 2 - (kb : ℤ) ^ 2) +
        2 * (j : ℤ) * ((ka : ℤ) - (la : ℤ)) * ((ka : ℤ) - (kb : ℤ)) := by
    intro ka la kb lb hta htb
    have hp_pos : 0 < p := hp.pos
    have hmod_a1 : (i * ka ^ 2) % p < p := Nat.mod_lt _ hp.pos
    have hmod_a2 : (j * la ^ 2) % p < p := Nat.mod_lt _ hp.pos
    have hmod_b1 : (i * kb ^ 2) % p < p := Nat.mod_lt _ hp.pos
    have hmod_b2 : (j * lb ^ 2) % p < p := Nat.mod_lt _ hp.pos
    have heq_t : (quadElem p i ka : ℤ) - (quadElem p j la : ℤ) =
        (quadElem p i kb : ℤ) - (quadElem p j lb : ℤ) := by omega
    rw [hcast_elem, hcast_elem, hcast_elem, hcast_elem] at heq_t
    let D : ℤ := ((ka : ℤ) - (la : ℤ)) - ((kb : ℤ) - (lb : ℤ))
    have h3pD : 3 * (p : ℤ) * D =
        ((((i * kb ^ 2) % p : ℕ) : ℤ) - (((j * lb ^ 2) % p : ℕ) : ℤ)) -
        ((((i * ka ^ 2) % p : ℕ) : ℤ) - (((j * la ^ 2) % p : ℕ) : ℤ)) := by
      have hlin : 3 * (p : ℤ) * D =
          (3 * (p : ℤ) * (ka : ℤ) - 3 * (p : ℤ) * (la : ℤ)) -
          (3 * (p : ℤ) * (kb : ℤ) - 3 * (p : ℤ) * (lb : ℤ)) := by
        dsimp only [D]; ring
      omega
    have hD0 : D = 0 := by
      by_contra hne
      have hge : 1 ≤ D.natAbs := by omega
      have hmul : 3 * p ≤ 3 * p * D.natAbs := Nat.le_mul_of_pos_right (3 * p) hge
      have habs : (3 * (p : ℤ) * D).natAbs = 3 * p * D.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]; simp
      have hbound : (3 * (p : ℤ) * D).natAbs < 3 * p := by omega
      omega
    have hδ : (ka : ℤ) - (la : ℤ) = (kb : ℤ) - (lb : ℤ) := by dsimp only [D] at hD0; omega
    have hrem : ((((i * ka ^ 2) % p : ℕ) : ℤ) - (((j * la ^ 2) % p : ℕ) : ℤ)) =
        ((((i * kb ^ 2) % p : ℕ) : ℤ) - (((j * lb ^ 2) % p : ℕ) : ℤ)) := by
      rw [hD0, mul_zero] at h3pD; omega
    have hd_mod : ∀ (c k : ℕ), (p : ℤ) ∣ (c : ℤ) * (k : ℤ) ^ 2 - (((c * k ^ 2) % p : ℕ) : ℤ) := by
      intro c k
      refine ⟨((c * k ^ 2) / p : ℕ), ?_⟩
      have h := Nat.div_add_mod (c * k ^ 2) p
      have hcast : (p : ℤ) * ((c * k ^ 2) / p : ℕ) + (((c * k ^ 2) % p : ℕ) : ℤ) =
          (c : ℤ) * (k : ℤ) ^ 2 := by exact_mod_cast h
      omega
    have hd_comb : (p : ℤ) ∣ ((i : ℤ) * (ka : ℤ) ^ 2 - (j : ℤ) * (la : ℤ) ^ 2) -
        ((i : ℤ) * (kb : ℤ) ^ 2 - (j : ℤ) * (lb : ℤ) ^ 2) := by
      have hid : ((i : ℤ) * (ka : ℤ) ^ 2 - (j : ℤ) * (la : ℤ) ^ 2) -
          ((i : ℤ) * (kb : ℤ) ^ 2 - (j : ℤ) * (lb : ℤ) ^ 2) =
          ((i : ℤ) * (ka : ℤ) ^ 2 - (((i * ka ^ 2) % p : ℕ) : ℤ)) -
          ((j : ℤ) * (la : ℤ) ^ 2 - (((j * la ^ 2) % p : ℕ) : ℤ)) -
          (((i : ℤ) * (kb : ℤ) ^ 2 - (((i * kb ^ 2) % p : ℕ) : ℤ)) -
          ((j : ℤ) * (lb : ℤ) ^ 2 - (((j * lb ^ 2) % p : ℕ) : ℤ))) := by omega
      rw [hid]
      exact dvd_sub (dvd_sub (hd_mod i ka) (hd_mod j la)) (dvd_sub (hd_mod i kb) (hd_mod j lb))
    refine ⟨hδ, ?_⟩
    have hla : (la : ℤ) = (ka : ℤ) - ((ka : ℤ) - (la : ℤ)) := by ring
    have hlb : (lb : ℤ) = (kb : ℤ) - ((ka : ℤ) - (la : ℤ)) := by omega
    have hid2 : ((i : ℤ) - (j : ℤ)) * ((ka : ℤ) ^ 2 - (kb : ℤ) ^ 2) +
        2 * (j : ℤ) * ((ka : ℤ) - (la : ℤ)) * ((ka : ℤ) - (kb : ℤ)) =
        ((i : ℤ) * (ka : ℤ) ^ 2 - (j : ℤ) * (la : ℤ) ^ 2) -
        ((i : ℤ) * (kb : ℤ) ^ 2 - (j : ℤ) * (lb : ℤ) ^ 2) := by
      rw [hla, hlb]; ring
    rw [hid2]
    exact hd_comb
  obtain ⟨hδ13, hq13⟩ := hrel ht₁ ht₃
  obtain ⟨hδ23, hq23⟩ := hrel ht₂ ht₃
  have hfac13 : (p : ℤ) ∣ ((k₁ : ℤ) - (k₃ : ℤ)) *
      (((i : ℤ) - (j : ℤ)) * ((k₁ : ℤ) + (k₃ : ℤ)) + 2 * (j : ℤ) * ((k₃ : ℤ) - (l₃ : ℤ))) := by
    have hid : ((k₁ : ℤ) - (k₃ : ℤ)) *
        (((i : ℤ) - (j : ℤ)) * ((k₁ : ℤ) + (k₃ : ℤ)) + 2 * (j : ℤ) * ((k₃ : ℤ) - (l₃ : ℤ))) =
        ((i : ℤ) - (j : ℤ)) * ((k₁ : ℤ) ^ 2 - (k₃ : ℤ) ^ 2) +
        2 * (j : ℤ) * ((k₁ : ℤ) - (l₁ : ℤ)) * ((k₁ : ℤ) - (k₃ : ℤ)) := by
      rw [hδ13]; ring
    rw [hid]; exact hq13
  have hfac23 : (p : ℤ) ∣ ((k₂ : ℤ) - (k₃ : ℤ)) *
      (((i : ℤ) - (j : ℤ)) * ((k₂ : ℤ) + (k₃ : ℤ)) + 2 * (j : ℤ) * ((k₃ : ℤ) - (l₃ : ℤ))) := by
    have hid : ((k₂ : ℤ) - (k₃ : ℤ)) *
        (((i : ℤ) - (j : ℤ)) * ((k₂ : ℤ) + (k₃ : ℤ)) + 2 * (j : ℤ) * ((k₃ : ℤ) - (l₃ : ℤ))) =
        ((i : ℤ) - (j : ℤ)) * ((k₂ : ℤ) ^ 2 - (k₃ : ℤ) ^ 2) +
        2 * (j : ℤ) * ((k₂ : ℤ) - (l₂ : ℤ)) * ((k₂ : ℤ) - (k₃ : ℤ)) := by
      rw [hδ23]; ring
    rw [hid]; exact hq23
  have hlin13 : (p : ℤ) ∣
      ((i : ℤ) - (j : ℤ)) * ((k₁ : ℤ) + (k₃ : ℤ)) + 2 * (j : ℤ) * ((k₃ : ℤ) - (l₃ : ℤ)) :=
    (int_prime_dvd_mul hp hfac13).elim (fun h => absurd (eq_of_dvd_sub_lt hk₁ hk₃ h) hk₁₃) id
  have hlin23 : (p : ℤ) ∣
      ((i : ℤ) - (j : ℤ)) * ((k₂ : ℤ) + (k₃ : ℤ)) + 2 * (j : ℤ) * ((k₃ : ℤ) - (l₃ : ℤ)) :=
    (int_prime_dvd_mul hp hfac23).elim (fun h => absurd (eq_of_dvd_sub_lt hk₂ hk₃ h) hk₂₃) id
  have hfinal : (p : ℤ) ∣ ((i : ℤ) - (j : ℤ)) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
    have hid : ((i : ℤ) - (j : ℤ)) * ((k₁ : ℤ) - (k₂ : ℤ)) =
        (((i : ℤ) - (j : ℤ)) * ((k₁ : ℤ) + (k₃ : ℤ)) + 2 * (j : ℤ) * ((k₃ : ℤ) - (l₃ : ℤ))) -
        (((i : ℤ) - (j : ℤ)) * ((k₂ : ℤ) + (k₃ : ℤ)) + 2 * (j : ℤ) * ((k₃ : ℤ) - (l₃ : ℤ))) := by
      ring
    rw [hid]; exact dvd_sub hlin13 hlin23
  rcases int_prime_dvd_mul hp hfinal with hijd | hk12d
  · exact hij (eq_of_dvd_sub_lt hip hjp hijd)
  · exact hk₁₂ (eq_of_dvd_sub_lt hk₁ hk₂ hk12d)

/-- Cross-sum `H_i + H_j` has multiplicity at most `2` whenever `¬ p ∣ (i + j)`. -/
theorem quadWindow_crossB22_of_not_dvd {p i j : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hij : ¬ ((p : ℤ) ∣ (i : ℤ) + (j : ℤ))) :
    CrossB22 (quadWindow p i) (quadWindow p j) := by
  intro s
  exact le_trans (crossSumReps_quadWindow_le_modQuadReps hp.pos s)
    (modQuadReps_card_le_two hp hp2 hij)

/-- For all `1 ≤ i, j ≤ (p - 1) / 2`, `max_s r_{H_i + H_j}(s) ≤ 2`. -/
theorem quadWindow_crossB22 {p i j : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hi1 : 1 ≤ i) (hi2 : i ≤ (p - 1) / 2) (hj1 : 1 ≤ j) (hj2 : j ≤ (p - 1) / 2) :
    CrossB22 (quadWindow p i) (quadWindow p j) := by
  refine quadWindow_crossB22_of_not_dvd hp hp2 ?_
  intro hd
  have hnat : p ∣ i + j := by exact_mod_cast hd
  have hlt : i + j < p := by omega
  have hz := nat_eq_zero_of_dvd_of_lt hlt hnat
  omega

/-- Exact size of the Diffuse Piece B quadratic-pencil lift: `|A| = ((p - 1) / 2) * p`. -/
theorem quadPencilLift_card {p m : ℕ} {u : ℕ → ℕ}
    (hp : 0 < p) (hm : 3 * p ^ 2 ≤ m)
    (hu_inj : Set.InjOn u ↑(Finset.Icc 1 ((p - 1) / 2))) :
    (quadPencilLift p m u).card = ((p - 1) / 2) * p := by
  unfold quadPencilLift
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 ((p - 1) / 2)))
      (fun c => shiftSet (m * u c) (quadWindow p c)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨h₁, hh₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨h₂, hh₂, heq⟩
    have hlt₁ : h₁ < m := lt_of_lt_of_le (quadWindow_lt hp hh₁) hm
    have hlt₂ : h₂ < m := lt_of_lt_of_le (quadWindow_lt hp hh₂) hm
    have hu_eq : u c₁ = u c₂ := (mul_add_eq_mul_add_iff hlt₁ hlt₂ heq.symm).1
    exact hne (hu_inj hc₁ hc₂ hu_eq)
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ c ∈ Finset.Icc 1 ((p - 1) / 2), (shiftSet (m * u c) (quadWindow p c)).card = p := by
    intro c _
    rw [shiftSet, Finset.card_image_of_injective _ (fun a b h => by omega), quadWindow_card hp c]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- **Theorem 21A (Diffuse Piece B Lift):** For odd prime `p`, Sidon macro-set
`U = u([1, (p-1)/2])` with `u` injective on `[1, (p-1)/2]`, and `m ≥ 6 * p²`,
`A = ⋃_{c=1}^{(p-1)/2} (m * u c + H_c)` is a valid `B₂[2]` set. -/
theorem quadPencilLift_isB22 {p m : ℕ} {u : ℕ → ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hm : 6 * p ^ 2 ≤ m)
    (hu_inj : Set.InjOn u ↑(Finset.Icc 1 ((p - 1) / 2)))
    (hu_sidon : IsSidon ((Finset.Icc 1 ((p - 1) / 2)).image u)) :
    IsB22 (quadPencilLift p m u) := by
  intro s
  by_cases hemp : (unorderedSumReps (quadPencilLift p m u) s).Nonempty
  · obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hemp
    simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hab₀
    rcases Finset.mem_biUnion.mp hab₀.1.1 with ⟨c₁, hc₁, ha₀⟩
    rcases Finset.mem_biUnion.mp hab₀.1.2 with ⟨c₂, hc₂, hb₀⟩
    rcases Finset.mem_image.mp ha₀ with ⟨h₁₀, hh₁₀, rfl⟩
    rcases Finset.mem_image.mp hb₀ with ⟨h₂₀, hh₂₀, rfl⟩
    have hh₀_lt : h₁₀ + h₂₀ < m := by
      have h1 := quadWindow_lt hp.pos hh₁₀
      have h2 := quadWindow_lt hp.pos hh₂₀
      omega
    have huc_le : u c₁ ≤ u c₂ := by
      by_contra hgt
      have hlt : u c₂ + 1 ≤ u c₁ := by omega
      have hmul : m * (u c₂ + 1) ≤ m * u c₁ := Nat.mul_le_mul_left m hlt
      have h1 : m * (u c₂ + 1) = m * u c₂ + m := by ring
      have h2 := quadWindow_lt hp.pos hh₂₀
      omega
    have hsame_blocks : ∀ q ∈ unorderedSumReps (quadPencilLift p m u) s,
        ∃ h₁ ∈ quadWindow p c₁, ∃ h₂ ∈ quadWindow p c₂,
          q.1 = m * u c₁ + h₁ ∧ q.2 = m * u c₂ + h₂ ∧ h₁ + h₂ = h₁₀ + h₂₀ := by
      intro q hq
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hq
      rcases Finset.mem_biUnion.mp hq.1.1 with ⟨d₁, hd₁, hq1⟩
      rcases Finset.mem_biUnion.mp hq.1.2 with ⟨d₂, hd₂, hq2⟩
      rcases Finset.mem_image.mp hq1 with ⟨h₁, hh₁, hqx⟩
      rcases Finset.mem_image.mp hq2 with ⟨h₂, hh₂, hqy⟩
      have hh_lt : h₁ + h₂ < m := by
        have h1 := quadWindow_lt hp.pos hh₁
        have h2 := quadWindow_lt hp.pos hh₂
        omega
      have heq_sum : m * (u d₁ + u d₂) + (h₁ + h₂) = m * (u c₁ + u c₂) + (h₁₀ + h₂₀) := by
        have hl : m * (u d₁ + u d₂) + (h₁ + h₂) = (m * u d₁ + h₁) + (m * u d₂ + h₂) := by ring
        have hr : m * (u c₁ + u c₂) + (h₁₀ + h₂₀) = (m * u c₁ + h₁₀) + (m * u c₂ + h₂₀) := by ring
        omega
      obtain ⟨hu_sum, hh_sum⟩ := mul_add_eq_mul_add_iff hh_lt hh₀_lt heq_sum
      have hud_le : u d₁ ≤ u d₂ := by
        by_contra hgt
        have hlt : u d₂ + 1 ≤ u d₁ := by omega
        have hmul : m * (u d₂ + 1) ≤ m * u d₁ := Nat.mul_le_mul_left m hlt
        have h1 : m * (u d₂ + 1) = m * u d₂ + m := by ring
        have h2 := quadWindow_lt hp.pos hh₂
        omega
      have hpair_eq : (u d₁, u d₂) = (u c₁, u c₂) := by
        have hsid := hu_sidon (u c₁ + u c₂)
        refine (Finset.card_le_one.mp hsid) (u d₁, u d₂) ?_ (u c₁, u c₂) ?_
        · simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          exact ⟨⟨⟨d₁, hd₁, rfl⟩, ⟨d₂, hd₂, rfl⟩⟩, hud_le, hu_sum⟩
        · simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          exact ⟨⟨⟨c₁, hc₁, rfl⟩, ⟨c₂, hc₂, rfl⟩⟩, huc_le, trivial⟩
      have hd1_eq : d₁ = c₁ :=
        hu_inj (Finset.mem_coe.mpr hd₁) (Finset.mem_coe.mpr hc₁) (congrArg Prod.fst hpair_eq)
      have hd2_eq : d₂ = c₂ :=
        hu_inj (Finset.mem_coe.mpr hd₂) (Finset.mem_coe.mpr hc₂) (congrArg Prod.snd hpair_eq)
      subst hd1_eq; subst hd2_eq
      exact ⟨h₁, hh₁, h₂, hh₂, hqx.symm, hqy.symm, hh_sum⟩
    let unshift : ℕ × ℕ → ℕ × ℕ := fun q => (q.1 - m * u c₁, q.2 - m * u c₂)
    have hsub : (unorderedSumReps (quadPencilLift p m u) s).image unshift ⊆
        crossSumReps (quadWindow p c₁) (quadWindow p c₂) (h₁₀ + h₂₀) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
      obtain ⟨h₁, hh₁, h₂, hh₂, hq1, hq2, hsum⟩ := hsame_blocks q hq
      have h1 : q.1 - m * u c₁ = h₁ := by omega
      have h2 : q.2 - m * u c₂ = h₂ := by omega
      simp only [unshift, h1, h2, crossSumReps, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hh₁, hh₂⟩, hsum⟩
    have hinj : Set.InjOn unshift ↑(unorderedSumReps (quadPencilLift p m u) s) := by
      intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨h₁, _, h₂, _, hq11, hq12, _⟩ := hsame_blocks q₁ (Finset.mem_coe.mp hq₁)
      obtain ⟨h₃, _, h₄, _, hq21, hq22, _⟩ := hsame_blocks q₂ (Finset.mem_coe.mp hq₂)
      have hfst : q₁.1 - m * u c₁ = q₂.1 - m * u c₁ := congrArg Prod.fst heq
      have hsnd : q₁.2 - m * u c₂ = q₂.2 - m * u c₂ := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    have hc1b := Finset.mem_Icc.mp hc₁
    have hc2b := Finset.mem_Icc.mp hc₂
    calc (unorderedSumReps (quadPencilLift p m u) s).card
        = ((unorderedSumReps (quadPencilLift p m u) s).image unshift).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (crossSumReps (quadWindow p c₁) (quadWindow p c₂) (h₁₀ + h₂₀)).card :=
            Finset.card_le_card hsub
      _ ≤ 2 := quadWindow_crossB22 hp hp2 hc1b.1 hc1b.2 hc2b.1 hc2b.2 (h₁₀ + h₂₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
    simp

/-! ### 2.4: Theorem 21B (2×2 Legendre-Coupled Escape & 3×2 Legendre-Parity Lock) -/

/-- Two-block quadratic pencil `W(a, b) = H_a ∪ (M + H_b)`. -/
def twoBlockPencil (p M a b : ℕ) : Finset ℕ :=
  quadWindow p a ∪ shiftSet M (quadWindow p b)

/-- Modular 2×2 coupling count `N(a₁, b₂; S, R) + N(b₁, a₂; S, R)`. -/
def modCouplingCount (p : ℕ) (a₁ b₁ a₂ b₂ S R : ℤ) : ℕ :=
  (modQuadReps p a₁ b₂ S R).card + (modQuadReps p b₁ a₂ S R).card

/-- Modular coupling condition: `N(a₁, b₂; S, R) + N(b₁, a₂; S, R) ≤ 2` for all `S, R`. -/
def IsModCoupledB22 (p : ℕ) (a₁ b₁ a₂ b₂ : ℤ) : Prop :=
  ∀ S R : ℤ, modCouplingCount p a₁ b₁ a₂ b₂ S R ≤ 2

/-- Vertex Lock + QNR Coupling implies exact modular 2×2 coupling (`≤ 2`). -/
theorem modCoupling_of_vertex_lock_qnr {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {a₁ b₁ a₂ b₂ : ℤ}
    (h12 : ¬ ((p : ℤ) ∣ a₁ + b₂)) (h21 : ¬ ((p : ℤ) ∣ b₁ + a₂))
    (hlock : (p : ℤ) ∣ a₁ * b₂ * (b₁ + a₂) - b₁ * a₂ * (a₁ + b₂))
    (hqnr : ¬ IsQR p ((a₁ + b₂) * (b₁ + a₂))) :
    IsModCoupledB22 p a₁ b₁ a₂ b₂ := by
  intro S R
  let Δ₁ := (a₁ + b₂) * R - a₁ * b₂ * S ^ 2
  let Δ₂ := (b₁ + a₂) * R - b₁ * a₂ * S ^ 2
  have hrel : (p : ℤ) ∣ (a₁ + b₂) ^ 2 * Δ₂ - (a₁ + b₂) * (b₁ + a₂) * Δ₁ := by
    have hid : (a₁ + b₂) ^ 2 * Δ₂ - (a₁ + b₂) * (b₁ + a₂) * Δ₁ =
        (a₁ + b₂) * S ^ 2 * (a₁ * b₂ * (b₁ + a₂) - b₁ * a₂ * (a₁ + b₂)) := by
      dsimp only [Δ₁, Δ₂]; ring
    rw [hid]; exact dvd_mul_of_dvd_right hlock _
  have hprod_nd : ¬ ((p : ℤ) ∣ (a₁ + b₂) * (b₁ + a₂)) := fun h =>
    (int_prime_dvd_mul hp h).elim h12 h21
  have hsq_nd : ¬ ((p : ℤ) ∣ (a₁ + b₂) ^ 2) := by
    rw [sq]; exact fun h => (int_prime_dvd_mul hp h).elim h12 h12
  unfold modCouplingCount
  by_cases h0 : (p : ℤ) ∣ Δ₁
  · have h0' : (p : ℤ) ∣ Δ₂ := by
      have hd : (p : ℤ) ∣ (a₁ + b₂) ^ 2 * Δ₂ := by
        have heq : (a₁ + b₂) ^ 2 * Δ₂ =
            ((a₁ + b₂) ^ 2 * Δ₂ - (a₁ + b₂) * (b₁ + a₂) * Δ₁) +
            (a₁ + b₂) * (b₁ + a₂) * Δ₁ := by ring
        rw [heq]; exact dvd_add hrel (dvd_mul_of_dvd_right h0 _)
      exact (int_prime_dvd_mul hp hd).elim (fun h => absurd h hsq_nd) id
    rw [modQuadReps_card_one hp h12 h0, modQuadReps_card_one hp h21 h0']
  · by_cases hq1 : IsQR p Δ₁
    · have hnd2 : ¬ ((p : ℤ) ∣ Δ₂) := by
        intro hd2
        have hd : (p : ℤ) ∣ (a₁ + b₂) * (b₁ + a₂) * Δ₁ := by
          have heq : (a₁ + b₂) * (b₁ + a₂) * Δ₁ =
              (a₁ + b₂) ^ 2 * Δ₂ - ((a₁ + b₂) ^ 2 * Δ₂ - (a₁ + b₂) * (b₁ + a₂) * Δ₁) := by ring
          rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd2 _) hrel
        exact (int_prime_dvd_mul hp hd).elim hprod_nd h0
      have hnqr2 : ¬ IsQR p Δ₂ := by
        intro hq2
        have hLHS : IsQR p ((a₁ + b₂) ^ 2 * Δ₂) := isQR_mul hp (isQR_sq hp h12) hq2
        have hRHS : IsQR p ((a₁ + b₂) * (b₁ + a₂) * Δ₁) := (isQR_congr hrel).mp hLHS
        have hRHS' : IsQR p (Δ₁ * ((a₁ + b₂) * (b₁ + a₂))) := by
          simpa [mul_comm] using hRHS
        exact isQR_mul_qnr_not_isQR hp hq1 hqnr hRHS'
      rw [modQuadReps_card_two hp hp2 h12 hq1, modQuadReps_card_zero hp h21 hnd2 hnqr2]
    · have h2le := modQuadReps_card_le_two hp hp2 h21 (S := S) (R := R)
      rw [modQuadReps_card_zero hp h12 h0 hq1]
      omega

/-- A single 2-block pencil `W(a, b) = H_a ∪ (M + H_b)` (`M ≥ 6p²`) is `B₂[2]`
whenever `1 ≤ a, b < p` and `¬ p ∣ (a + b)`. -/
theorem twoBlockPencil_isB22 {p M a b : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hM : 6 * p ^ 2 ≤ M) (ha1 : 1 ≤ a) (hap : a < p) (hb1 : 1 ≤ b) (hbp : b < p)
    (hab : ¬ ((p : ℤ) ∣ (a : ℤ) + (b : ℤ))) :
    IsB22 (twoBlockPencil p M a b) := by
  intro s
  let W := twoBlockPencil p M a b
  have hlt_a : ∀ x ∈ quadWindow p a, x < 3 * p ^ 2 := fun x hx => quadWindow_lt hp.pos hx
  have hlt_b : ∀ x ∈ quadWindow p b, x < 3 * p ^ 2 := fun x hx => quadWindow_lt hp.pos hx
  by_cases hs1 : s < M
  · have hsub : unorderedSumReps W s ⊆ unorderedSumReps (quadWindow p a) s := by
      intro q hq
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hq ⊢
      have h1 : q.1 ∈ quadWindow p a := by
        rcases Finset.mem_union.mp hq.1.1 with ha | hb
        · exact ha
        · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
      have h2 : q.2 ∈ quadWindow p a := by
        rcases Finset.mem_union.mp hq.1.2 with ha | hb
        · exact ha
        · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
      exact ⟨⟨h1, h2⟩, hq.2⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans (quadWindow_isSidon hp hp2 ha1 hap s) (by omega))
  · by_cases hs2 : s < 2 * M
    · let f : ℕ × ℕ → ℕ × ℕ := fun q => (q.1, q.2 - M)
      have hsub : (unorderedSumReps W s).image f ⊆ crossSumReps (quadWindow p a) (quadWindow p b) (s - M) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
        simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hq
        have h1 : q.1 ∈ quadWindow p a := by
          rcases Finset.mem_union.mp hq.1.1 with ha | hb
          · exact ha
          · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
        have h2 : q.2 ∈ shiftSet M (quadWindow p b) := by
          rcases Finset.mem_union.mp hq.1.2 with ha | hb
          · have hlt1 := hlt_a q.1 h1
            have hlt2 := hlt_a q.2 ha
            omega
          · exact hb
        rcases Finset.mem_image.mp h2 with ⟨y, hy, hq2⟩
        have hsubM : q.2 - M = y := by omega
        simp only [f, hsubM, crossSumReps, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨h1, hy⟩, by omega⟩
      have hinj : Set.InjOn f ↑(unorderedSumReps W s) := by
        intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_coe, unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
        have h1M : M ≤ q₁.2 := by
          rcases Finset.mem_union.mp hq₁.1.2 with ha | hb
          · rcases Finset.mem_union.mp hq₁.1.1 with ha1' | hb1'
            · have := hlt_a q₁.1 ha1'; have := hlt_a q₁.2 ha; omega
            · rcases Finset.mem_image.mp hb1' with ⟨y, _, hy⟩; omega
          · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
        have h2M : M ≤ q₂.2 := by
          rcases Finset.mem_union.mp hq₂.1.2 with ha | hb
          · rcases Finset.mem_union.mp hq₂.1.1 with ha1' | hb1'
            · have := hlt_a q₂.1 ha1'; have := hlt_a q₂.2 ha; omega
            · rcases Finset.mem_image.mp hb1' with ⟨y, _, hy⟩; omega
          · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
        have hf1 : q₁.1 = q₂.1 := by simpa [f] using congrArg Prod.fst heq
        have hf2 : q₁.2 - M = q₂.2 - M := by simpa [f] using congrArg Prod.snd heq
        exact Prod.ext hf1 (by omega)
      calc (unorderedSumReps W s).card
          = ((unorderedSumReps W s).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (crossSumReps (quadWindow p a) (quadWindow p b) (s - M)).card := Finset.card_le_card hsub
        _ ≤ 2 := quadWindow_crossB22_of_not_dvd hp hp2 hab (s - M)
    · let f : ℕ × ℕ → ℕ × ℕ := fun q => (q.1 - M, q.2 - M)
      have hboth : ∀ q ∈ unorderedSumReps W s,
          q.1 ∈ shiftSet M (quadWindow p b) ∧ q.2 ∈ shiftSet M (quadWindow p b) := by
        intro q hq
        simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hq
        have hbound : ∀ x ∈ W, x < M + 3 * p ^ 2 := by
          intro x hx
          rcases Finset.mem_union.mp hx with ha | hb
          · have := hlt_a x ha; omega
          · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
            have := hlt_b y hy; omega
        have h1 : q.1 ∈ shiftSet M (quadWindow p b) := by
          rcases Finset.mem_union.mp hq.1.1 with ha | hb
          · have := hlt_a q.1 ha; have := hbound q.2 hq.1.2; omega
          · exact hb
        have h2 : q.2 ∈ shiftSet M (quadWindow p b) := by
          rcases Finset.mem_union.mp hq.1.2 with ha | hb
          · have := hlt_a q.2 ha; have := hbound q.1 hq.1.1; omega
          · exact hb
        exact ⟨h1, h2⟩
      have hsub : (unorderedSumReps W s).image f ⊆ unorderedSumReps (quadWindow p b) (s - 2 * M) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
        obtain ⟨hb1', hb2'⟩ := hboth q hq
        simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hq ⊢
        rcases Finset.mem_image.mp hb1' with ⟨y₁, hy₁, hq1⟩
        rcases Finset.mem_image.mp hb2' with ⟨y₂, hy₂, hq2⟩
        have hf1 : q.1 - M = y₁ := by omega
        have hf2 : q.2 - M = y₂ := by omega
        simp only [f, hf1, hf2]
        exact ⟨⟨hy₁, hy₂⟩, by omega, by omega⟩
      have hinj : Set.InjOn f ↑(unorderedSumReps W s) := by
        intro q₁ hq₁ q₂ hq₂ heq
        obtain ⟨h11, h12⟩ := hboth q₁ (Finset.mem_coe.mp hq₁)
        obtain ⟨h21, h22⟩ := hboth q₂ (Finset.mem_coe.mp hq₂)
        rcases Finset.mem_image.mp h11 with ⟨y11, _, hy11⟩
        rcases Finset.mem_image.mp h12 with ⟨y12, _, hy12⟩
        rcases Finset.mem_image.mp h21 with ⟨y21, _, hy21⟩
        rcases Finset.mem_image.mp h22 with ⟨y22, _, hy22⟩
        have hf1 : q₁.1 - M = q₂.1 - M := congrArg Prod.fst heq
        have hf2 : q₁.2 - M = q₂.2 - M := congrArg Prod.snd heq
        exact Prod.ext (by omega) (by omega)
      calc (unorderedSumReps W s).card
          = ((unorderedSumReps W s).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (unorderedSumReps (quadWindow p b) (s - 2 * M)).card := Finset.card_le_card hsub
        _ ≤ 1 := quadWindow_isSidon hp hp2 hb1 hbp (s - 2 * M)
        _ ≤ 2 := by omega

/-- **Theorem 21B (2×2 Legendre-Coupled Escape):** Two 2-block quadratic pencils
`W₁ = H_{a₁} ∪ (M + H_{b₁})` and `W₂ = H_{a₂} ∪ (M + H_{b₂})` satisfying Vertex Lock
and QNR Coupling achieve `IsB22 W₁ ∧ IsB22 W₂ ∧ CrossB22 W₁ W₂`. -/
theorem theorem21_two_by_two_escape {p M a₁ b₁ a₂ b₂ : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hM : 6 * p ^ 2 ≤ M)
    (ha₁1 : 1 ≤ a₁) (ha₁p : a₁ < p) (hb₁1 : 1 ≤ b₁) (hb₁p : b₁ < p)
    (ha₂1 : 1 ≤ a₂) (ha₂p : a₂ < p) (hb₂1 : 1 ≤ b₂) (hb₂p : b₂ < p)
    (h1 : ¬ ((p : ℤ) ∣ (a₁ : ℤ) + (b₁ : ℤ)))
    (h2 : ¬ ((p : ℤ) ∣ (a₂ : ℤ) + (b₂ : ℤ)))
    (haa : ¬ ((p : ℤ) ∣ (a₁ : ℤ) + (a₂ : ℤ)))
    (hbb : ¬ ((p : ℤ) ∣ (b₁ : ℤ) + (b₂ : ℤ)))
    (h12 : ¬ ((p : ℤ) ∣ (a₁ : ℤ) + (b₂ : ℤ)))
    (h21 : ¬ ((p : ℤ) ∣ (b₁ : ℤ) + (a₂ : ℤ)))
    (hlock : (p : ℤ) ∣ (a₁ : ℤ) * (b₂ : ℤ) * ((b₁ : ℤ) + (a₂ : ℤ)) -
      (b₁ : ℤ) * (a₂ : ℤ) * ((a₁ : ℤ) + (b₂ : ℤ)))
    (hqnr : ¬ IsQR p (((a₁ : ℤ) + (b₂ : ℤ)) * ((b₁ : ℤ) + (a₂ : ℤ)))) :
    IsB22 (twoBlockPencil p M a₁ b₁) ∧
    IsB22 (twoBlockPencil p M a₂ b₂) ∧
    CrossB22 (twoBlockPencil p M a₁ b₁) (twoBlockPencil p M a₂ b₂) := by
  refine ⟨twoBlockPencil_isB22 hp hp2 hM ha₁1 ha₁p hb₁1 hb₁p h1,
    twoBlockPencil_isB22 hp hp2 hM ha₂1 ha₂p hb₂1 hb₂p h2, ?_⟩
  intro s
  let W₁ := twoBlockPencil p M a₁ b₁
  let W₂ := twoBlockPencil p M a₂ b₂
  have hlt : ∀ {c x : ℕ}, x ∈ quadWindow p c → x < 3 * p ^ 2 := fun hx => quadWindow_lt hp.pos hx
  have hbound : ∀ {a b x : ℕ}, x ∈ twoBlockPencil p M a b → x < M + 3 * p ^ 2 := by
    intro a b x hx
    rcases Finset.mem_union.mp hx with ha | hb
    · have := hlt ha; omega
    · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      have := hlt hy; omega
  by_cases hs1 : s < M
  · have hsub : crossSumReps W₁ W₂ s ⊆ crossSumReps (quadWindow p a₁) (quadWindow p a₂) s := by
      intro q hq
      simp only [crossSumReps, Finset.mem_filter, Finset.mem_product] at hq ⊢
      have hq1 : q.1 ∈ quadWindow p a₁ := by
        rcases Finset.mem_union.mp hq.1.1 with ha | hb
        · exact ha
        · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
      have hq2 : q.2 ∈ quadWindow p a₂ := by
        rcases Finset.mem_union.mp hq.1.2 with ha | hb
        · exact ha
        · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
      exact ⟨⟨hq1, hq2⟩, hq.2⟩
    exact le_trans (Finset.card_le_card hsub) (quadWindow_crossB22_of_not_dvd hp hp2 haa s)
  · by_cases hs2 : s < 2 * M
    · let A := (crossSumReps W₁ W₂ s).filter (fun q => q.1 < M)
      let B := (crossSumReps W₁ W₂ s).filter (fun q => ¬ q.1 < M)
      have hsplit : A.card + B.card = (crossSumReps W₁ W₂ s).card :=
        card_filter_add_card_filter_not (crossSumReps W₁ W₂ s) (fun q => q.1 < M)
      let fA : ℕ × ℕ → ℕ × ℕ := fun q => (q.1, q.2 - M)
      have hsubA : A.image fA ⊆ crossSumReps (quadWindow p a₁) (quadWindow p b₂) (s - M) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
        have hq' := Finset.mem_filter.mp hq
        simp only [crossSumReps, Finset.mem_filter, Finset.mem_product] at hq' ⊢
        have hq1 : q.1 ∈ quadWindow p a₁ := by
          rcases Finset.mem_union.mp hq'.1.1.1 with ha | hb
          · exact ha
          · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
        have hq2 : q.2 ∈ shiftSet M (quadWindow p b₂) := by
          rcases Finset.mem_union.mp hq'.1.1.2 with ha | hb
          · have := hlt hq1; have := hlt ha; omega
          · exact hb
        rcases Finset.mem_image.mp hq2 with ⟨y, hy, hqy⟩
        have hsubM : q.2 - M = y := by omega
        simp only [fA, hsubM]
        exact ⟨⟨hq1, hy⟩, by omega⟩
      have hinjA : Set.InjOn fA ↑A := by
        intro q₁ hq₁ q₂ hq₂ heq
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)
        simp only [crossSumReps, Finset.mem_filter, Finset.mem_product] at h1 h2
        have hm1 : M ≤ q₁.2 := by
          rcases Finset.mem_union.mp h1.1.1.2 with ha | hb
          · rcases Finset.mem_union.mp h1.1.1.1 with ha' | hb'
            · have := hlt ha'; have := hlt ha; omega
            · rcases Finset.mem_image.mp hb' with ⟨y, _, hy⟩; omega
          · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
        have hm2 : M ≤ q₂.2 := by
          rcases Finset.mem_union.mp h2.1.1.2 with ha | hb
          · rcases Finset.mem_union.mp h2.1.1.1 with ha' | hb'
            · have := hlt ha'; have := hlt ha; omega
            · rcases Finset.mem_image.mp hb' with ⟨y, _, hy⟩; omega
          · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
        exact Prod.ext (by simpa [fA] using congrArg Prod.fst heq) (by
          have := congrArg Prod.snd heq; dsimp only [fA] at this; omega)
      let fB : ℕ × ℕ → ℕ × ℕ := fun q => (q.1 - M, q.2)
      have hsubB : B.image fB ⊆ crossSumReps (quadWindow p b₁) (quadWindow p a₂) (s - M) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
        have hq' := Finset.mem_filter.mp hq
        simp only [crossSumReps, Finset.mem_filter, Finset.mem_product] at hq' ⊢
        have hq1 : q.1 ∈ shiftSet M (quadWindow p b₁) := by
          rcases Finset.mem_union.mp hq'.1.1.1 with ha | hb
          · have := hlt ha; omega
          · exact hb
        have hq2 : q.2 ∈ quadWindow p a₂ := by
          rcases Finset.mem_union.mp hq'.1.1.2 with ha | hb
          · exact ha
          · rcases Finset.mem_image.mp hb with ⟨y, _, hy⟩; omega
        rcases Finset.mem_image.mp hq1 with ⟨y, hy, hqy⟩
        have hsubM : q.1 - M = y := by omega
        simp only [fB, hsubM]
        exact ⟨⟨hy, hq2⟩, by omega⟩
      have hinjB : Set.InjOn fB ↑B := by
        intro q₁ hq₁ q₂ hq₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2
        exact Prod.ext (by
          have := congrArg Prod.fst heq; dsimp only [fB] at this; omega)
          (by simpa [fB] using congrArg Prod.snd heq)
      have hA_le : A.card ≤ (crossSumReps (quadWindow p a₁) (quadWindow p b₂) (s - M)).card := by
        rw [← Finset.card_image_of_injOn hinjA]; exact Finset.card_le_card hsubA
      have hB_le : B.card ≤ (crossSumReps (quadWindow p b₁) (quadWindow p a₂) (s - M)).card := by
        rw [← Finset.card_image_of_injOn hinjB]; exact Finset.card_le_card hsubB
      have hmodA := crossSumReps_quadWindow_le_modQuadReps (c₁ := a₁) (c₂ := b₂) hp.pos (s - M)
      have hmodB := crossSumReps_quadWindow_le_modQuadReps (c₁ := b₁) (c₂ := a₂) hp.pos (s - M)
      have hcoup := modCoupling_of_vertex_lock_qnr hp hp2 h12 h21 hlock hqnr
        (((s - M) / (3 * p) : ℕ) : ℤ) (((s - M) % (3 * p) : ℕ) : ℤ)
      unfold modCouplingCount at hcoup
      change (crossSumReps W₁ W₂ s).card ≤ 2
      omega
    · let f : ℕ × ℕ → ℕ × ℕ := fun q => (q.1 - M, q.2 - M)
      have hboth : ∀ q ∈ crossSumReps W₁ W₂ s,
          q.1 ∈ shiftSet M (quadWindow p b₁) ∧ q.2 ∈ shiftSet M (quadWindow p b₂) := by
        intro q hq
        simp only [crossSumReps, Finset.mem_filter, Finset.mem_product] at hq
        have h1 : q.1 ∈ shiftSet M (quadWindow p b₁) := by
          rcases Finset.mem_union.mp hq.1.1 with ha | hb
          · have := hlt ha; have := hbound hq.1.2; omega
          · exact hb
        have h2 : q.2 ∈ shiftSet M (quadWindow p b₂) := by
          rcases Finset.mem_union.mp hq.1.2 with ha | hb
          · have := hlt ha; have := hbound hq.1.1; omega
          · exact hb
        exact ⟨h1, h2⟩
      have hsub : (crossSumReps W₁ W₂ s).image f ⊆
          crossSumReps (quadWindow p b₁) (quadWindow p b₂) (s - 2 * M) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
        obtain ⟨hb1', hb2'⟩ := hboth q hq
        simp only [crossSumReps, Finset.mem_filter, Finset.mem_product] at hq ⊢
        rcases Finset.mem_image.mp hb1' with ⟨y₁, hy₁, hq1⟩
        rcases Finset.mem_image.mp hb2' with ⟨y₂, hy₂, hq2⟩
        have hf1 : q.1 - M = y₁ := by omega
        have hf2 : q.2 - M = y₂ := by omega
        simp only [f, hf1, hf2]
        exact ⟨⟨hy₁, hy₂⟩, by omega⟩
      have hinj : Set.InjOn f ↑(crossSumReps W₁ W₂ s) := by
        intro q₁ hq₁ q₂ hq₂ heq
        obtain ⟨h11, h12'⟩ := hboth q₁ (Finset.mem_coe.mp hq₁)
        obtain ⟨h21', h22⟩ := hboth q₂ (Finset.mem_coe.mp hq₂)
        rcases Finset.mem_image.mp h11 with ⟨y11, _, hy11⟩
        rcases Finset.mem_image.mp h12' with ⟨y12, _, hy12⟩
        rcases Finset.mem_image.mp h21' with ⟨y21, _, hy21⟩
        rcases Finset.mem_image.mp h22 with ⟨y22, _, hy22⟩
        have hf1 : q₁.1 - M = q₂.1 - M := congrArg Prod.fst heq
        have hf2 : q₁.2 - M = q₂.2 - M := congrArg Prod.snd heq
        exact Prod.ext (by omega) (by omega)
      calc (crossSumReps W₁ W₂ s).card
          = ((crossSumReps W₁ W₂ s).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (crossSumReps (quadWindow p b₁) (quadWindow p b₂) (s - 2 * M)).card :=
              Finset.card_le_card hsub
        _ ≤ 2 := quadWindow_crossB22_of_not_dvd hp hp2 hbb (s - 2 * M)

/-- Explicit verified 2×2 Legendre-coupled escape witness at `p = 7`:
`(a₁, b₁) = (4, 1)`, `(a₂, b₂) = (5, 4)` for every `M ≥ 294`. -/
theorem theorem21_two_by_two_witness_p7 {M : ℕ} (hM : 294 ≤ M) :
    IsB22 (twoBlockPencil 7 M 4 1) ∧
    IsB22 (twoBlockPencil 7 M 5 4) ∧
    CrossB22 (twoBlockPencil 7 M 4 1) (twoBlockPencil 7 M 5 4) := by
  have hp7 : Nat.Prime 7 := by
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hm hd => ?_⟩
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hd with ⟨q, hq⟩; omega
    · rfl
    all_goals
      rcases hd with ⟨q, hq⟩
      omega
  have hqnr : ¬ IsQR 7 (((4 : ℤ) + (4 : ℤ)) * ((1 : ℤ) + (5 : ℤ))) := by
    rintro ⟨_, t, ht⟩
    let r := modNat 7 t
    have hr_lt : r < 7 := modNat_lt (by omega) t
    have htr : (7 : ℤ) ∣ t - (r : ℤ) := dvd_sub_modNat (p := 7) (by omega) t
    have hr_sq : (7 : ℤ) ∣ (r : ℤ) ^ 2 - 48 := by
      have hid : (r : ℤ) ^ 2 - 48 =
          (t ^ 2 - ((4 : ℤ) + 4) * (1 + 5)) - (t + (r : ℤ)) * (t - (r : ℤ)) := by ring
      rw [hid]
      exact dvd_sub ht (dvd_mul_of_dvd_right htr _)
    rcases hr_sq with ⟨q, hq⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
      hr0 | hr0 | hr0 | hr0 | hr0 | hr0 | hr0 <;> (rw [hr0] at hq; omega)
  refine theorem21_two_by_two_escape hp7 (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by rintro ⟨q, hq⟩; omega) (by rintro ⟨q, hq⟩; omega)
    (by rintro ⟨q, hq⟩; omega) (by rintro ⟨q, hq⟩; omega)
    (by rintro ⟨q, hq⟩; omega) (by rintro ⟨q, hq⟩; omega)
    ⟨8, by omega⟩ hqnr

/-- Exact Legendre-parity flip forced by modular 2×2 coupling:
`IsModCoupledB22 p a₁ b₁ a₂ b₂ → (IsQR p (a₁ * b₁) ↔ ¬ IsQR p (a₂ * b₂))`. -/
lemma modCoupled_legendre_flip {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : ¬ ((p : ℤ) ∣ a₁)) (hb₁ : ¬ ((p : ℤ) ∣ b₁))
    (_ha₂ : ¬ ((p : ℤ) ∣ a₂)) (hb₂ : ¬ ((p : ℤ) ∣ b₂))
    (h12 : ¬ ((p : ℤ) ∣ a₁ + b₂)) (h21 : ¬ ((p : ℤ) ∣ b₁ + a₂))
    (hcoup : IsModCoupledB22 p a₁ b₁ a₂ b₂) :
    IsQR p (a₁ * b₁) ↔ ¬ IsQR p (a₂ * b₂) := by
  have hexact : ∀ S : ℤ, ∀ R : ℕ, R < p → modCouplingCount p a₁ b₁ a₂ b₂ S (R : ℤ) = 2 := by
    intro S R hR
    have hsum : ∑ r ∈ Finset.range p, modCouplingCount p a₁ b₁ a₂ b₂ S (r : ℤ) = 2 * p := by
      unfold modCouplingCount
      rw [Finset.sum_add_distrib, sum_modQuadReps_eq p hp.pos, sum_modQuadReps_eq p hp.pos]
      ring
    have hle : ∀ r ∈ Finset.range p, modCouplingCount p a₁ b₁ a₂ b₂ S (r : ℤ) ≤ 2 :=
      fun r _ => hcoup S (r : ℤ)
    by_contra hne
    have hlt : modCouplingCount p a₁ b₁ a₂ b₂ S (R : ℤ) < 2 :=
      lt_of_le_of_ne (hcoup S (R : ℤ)) hne
    have hsum_lt : ∑ r ∈ Finset.range p, modCouplingCount p a₁ b₁ a₂ b₂ S (r : ℤ) <
        ∑ _r ∈ Finset.range p, 2 :=
      Finset.sum_lt_sum hle ⟨R, Finset.mem_range.mpr hR, hlt⟩
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
    omega
  obtain ⟨w, _, hw⟩ := exists_mod_inv hp h12
  let R₀ := modNat p ((w : ℤ) * (a₁ * b₂))
  have hR₀_lt : R₀ < p := modNat_lt hp.pos _
  have hΔ1_zero : (p : ℤ) ∣ (a₁ + b₂) * (R₀ : ℤ) - a₁ * b₂ * (1 : ℤ) ^ 2 := by
    have h1 := dvd_modNat_sub hp.pos ((w : ℤ) * (a₁ * b₂))
    have hid : (a₁ + b₂) * (R₀ : ℤ) - a₁ * b₂ * (1 : ℤ) ^ 2 =
        (a₁ + b₂) * ((R₀ : ℤ) - (w : ℤ) * (a₁ * b₂)) +
        a₁ * b₂ * ((a₁ + b₂) * (w : ℤ) - 1) := by ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hw _)
  have hc1_one : (modQuadReps p a₁ b₂ 1 (R₀ : ℤ)).card = 1 :=
    modQuadReps_card_one hp h12 hΔ1_zero
  have hc2_one : (modQuadReps p b₁ a₂ 1 (R₀ : ℤ)).card = 1 := by
    have heq := hexact 1 R₀ hR₀_lt
    unfold modCouplingCount at heq
    omega
  have hΔ2_zero : (p : ℤ) ∣ (b₁ + a₂) * (R₀ : ℤ) - b₁ * a₂ * (1 : ℤ) ^ 2 := by
    by_contra hnd
    by_cases hq : IsQR p ((b₁ + a₂) * (R₀ : ℤ) - b₁ * a₂ * (1 : ℤ) ^ 2)
    · have := modQuadReps_card_two hp hp2 h21 hq; omega
    · have := modQuadReps_card_zero hp h21 hnd hq; omega
  have hlock : (p : ℤ) ∣ a₁ * b₂ * (b₁ + a₂) - b₁ * a₂ * (a₁ + b₂) := by
    have hid : a₁ * b₂ * (b₁ + a₂) - b₁ * a₂ * (a₁ + b₂) =
        (a₁ + b₂) * ((b₁ + a₂) * (R₀ : ℤ) - b₁ * a₂ * (1 : ℤ) ^ 2) -
        (b₁ + a₂) * ((a₁ + b₂) * (R₀ : ℤ) - a₁ * b₂ * (1 : ℤ) ^ 2) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hΔ2_zero _) (dvd_mul_of_dvd_right hΔ1_zero _)
  let R₁ := modNat p (a₁ + b₂)
  have hR₁_lt : R₁ < p := modNat_lt hp.pos _
  have hR₁_congr : (p : ℤ) ∣ (R₁ : ℤ) - (a₁ + b₂) := dvd_modNat_sub hp.pos (a₁ + b₂)
  have hΔ1_qr : IsQR p ((a₁ + b₂) * (R₁ : ℤ) - a₁ * b₂ * (0 : ℤ) ^ 2) := by
    have hcongr : (p : ℤ) ∣ (a₁ + b₂) ^ 2 - ((a₁ + b₂) * (R₁ : ℤ) - a₁ * b₂ * (0 : ℤ) ^ 2) := by
      have hid : (a₁ + b₂) ^ 2 - ((a₁ + b₂) * (R₁ : ℤ) - a₁ * b₂ * (0 : ℤ) ^ 2) =
          -((a₁ + b₂) * ((R₁ : ℤ) - (a₁ + b₂))) := by ring
      rw [hid]; exact dvd_neg.mpr (dvd_mul_of_dvd_right hR₁_congr _)
    exact (isQR_congr hcongr).mp (isQR_sq hp h12)
  have hc1_two : (modQuadReps p a₁ b₂ 0 (R₁ : ℤ)).card = 2 :=
    modQuadReps_card_two hp hp2 h12 hΔ1_qr
  have hc2_zero : (modQuadReps p b₁ a₂ 0 (R₁ : ℤ)).card = 0 := by
    have heq := hexact 0 R₁ hR₁_lt
    unfold modCouplingCount at heq
    omega
  have hqnr : ¬ IsQR p ((a₁ + b₂) * (b₁ + a₂)) := by
    intro hqr
    have hcongr : (p : ℤ) ∣ (a₁ + b₂) * (b₁ + a₂) -
        ((b₁ + a₂) * (R₁ : ℤ) - b₁ * a₂ * (0 : ℤ) ^ 2) := by
      have hid : (a₁ + b₂) * (b₁ + a₂) - ((b₁ + a₂) * (R₁ : ℤ) - b₁ * a₂ * (0 : ℤ) ^ 2) =
          -((b₁ + a₂) * ((R₁ : ℤ) - (a₁ + b₂))) := by ring
      rw [hid]; exact dvd_neg.mpr (dvd_mul_of_dvd_right hR₁_congr _)
    have hΔ2_qr : IsQR p ((b₁ + a₂) * (R₁ : ℤ) - b₁ * a₂ * (0 : ℤ) ^ 2) :=
      (isQR_congr hcongr).mp hqr
    have := modQuadReps_card_two hp hp2 h21 hΔ2_qr
    omega
  have hpar : (p : ℤ) ∣ (a₁ * b₁ * b₂ ^ 2) * ((a₁ + b₂) * (b₁ + a₂)) -
      (a₂ * b₂) * (b₁ * (a₁ + b₂)) ^ 2 := by
    have hid : (a₁ * b₁ * b₂ ^ 2) * ((a₁ + b₂) * (b₁ + a₂)) -
        (a₂ * b₂) * (b₁ * (a₁ + b₂)) ^ 2 =
        b₁ * b₂ * (a₁ + b₂) * (a₁ * b₂ * (b₁ + a₂) - b₁ * a₂ * (a₁ + b₂)) := by ring
    rw [hid]; exact dvd_mul_of_dvd_right hlock _
  have hprod_nd : ¬ ((p : ℤ) ∣ (a₁ + b₂) * (b₁ + a₂)) := fun h =>
    (int_prime_dvd_mul hp h).elim h12 h21
  have hv_nd : ¬ ((p : ℤ) ∣ b₁ * (a₁ + b₂)) := fun h =>
    (int_prime_dvd_mul hp h).elim hb₁ h12
  have hp1_nd : ¬ ((p : ℤ) ∣ a₁ * b₁) := fun h =>
    (int_prime_dvd_mul hp h).elim ha₁ hb₁
  have hp1b_nd : ¬ ((p : ℤ) ∣ a₁ * b₁ * b₂ ^ 2) := fun h =>
    (int_prime_dvd_mul hp h).elim hp1_nd (fun h2 => by
      rw [sq] at h2; exact (int_prime_dvd_mul hp h2).elim hb₂ hb₂)
  constructor
  · intro hq1 hq2
    have hL_qnr : ¬ IsQR p ((a₁ * b₁ * b₂ ^ 2) * ((a₁ + b₂) * (b₁ + a₂))) :=
      isQR_mul_qnr_not_isQR hp (isQR_mul hp hq1 (isQR_sq hp hb₂)) hqnr
    have hR_qr : IsQR p ((a₂ * b₂) * (b₁ * (a₁ + b₂)) ^ 2) :=
      isQR_mul hp hq2 (isQR_sq hp hv_nd)
    exact hL_qnr ((isQR_congr hpar).mpr hR_qr)
  · intro hnq2
    by_contra hnq1
    have hnq1b : ¬ IsQR p (a₁ * b₁ * b₂ ^ 2) := fun h => hnq1 (isQR_of_mul_sq hp hb₂ h)
    have hL_qr : IsQR p ((a₁ * b₁ * b₂ ^ 2) * ((a₁ + b₂) * (b₁ + a₂))) :=
      qnr_mul_qnr_isQR hp hp2 hp1b_nd hnq1b hprod_nd hqnr
    have hR_qr : IsQR p ((a₂ * b₂) * (b₁ * (a₁ + b₂)) ^ 2) :=
      (isQR_congr hpar).mp hL_qr
    exact hnq2 (isQR_of_mul_sq hp hv_nd hR_qr)

/-- **Theorem 21B (3×2 Legendre-Parity Lock):** No three 2-block quadratic pencils
`(a₁, b₁), (a₂, b₂), (a₃, b₃)` over any odd prime `p` can simultaneously satisfy
pairwise modular `B₂[2]` coupling. -/
theorem theorem21_three_by_two_legendre_parity_lock {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (ha₁ : ¬ ((p : ℤ) ∣ a₁)) (hb₁ : ¬ ((p : ℤ) ∣ b₁))
    (ha₂ : ¬ ((p : ℤ) ∣ a₂)) (hb₂ : ¬ ((p : ℤ) ∣ b₂))
    (ha₃ : ¬ ((p : ℤ) ∣ a₃)) (hb₃ : ¬ ((p : ℤ) ∣ b₃))
    (h12 : ¬ ((p : ℤ) ∣ a₁ + b₂)) (h21 : ¬ ((p : ℤ) ∣ b₁ + a₂))
    (h23 : ¬ ((p : ℤ) ∣ a₂ + b₃)) (h32 : ¬ ((p : ℤ) ∣ b₂ + a₃))
    (h31 : ¬ ((p : ℤ) ∣ a₃ + b₁)) (h13 : ¬ ((p : ℤ) ∣ b₃ + a₁))
    (hc12 : IsModCoupledB22 p a₁ b₁ a₂ b₂)
    (hc23 : IsModCoupledB22 p a₂ b₂ a₃ b₃)
    (hc31 : IsModCoupledB22 p a₃ b₃ a₁ b₁) :
    False := by
  have f12 := modCoupled_legendre_flip hp hp2 ha₁ hb₁ ha₂ hb₂ h12 h21 hc12
  have f23 := modCoupled_legendre_flip hp hp2 ha₂ hb₂ ha₃ hb₃ h23 h32 hc23
  have f31 := modCoupled_legendre_flip hp hp2 ha₃ hb₃ ha₁ hb₁ h31 h13 hc31
  tauto

/-! ## Section 3: Theorem 23 (Exact Self-Sealing Theorem for Singer Products) -/

/-- Non-diagonal triple coverage `(H + H)^{nd} - H = {h₁ + h₂ - h₃ : h₁, h₂, h₃ ∈ H, h₁ ≠ h₂}`. -/
def nondiagTriple {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (H : Finset G) : Finset G :=
  Finset.univ.filter (fun r => ∃ h₁ ∈ H, ∃ h₂ ∈ H, ∃ h₃ ∈ H, h₁ ≠ h₂ ∧ h₁ + h₂ - h₃ = r)

/-- Ordered sum representations `(a, b) ∈ A × A` with `a + b = s` in an abelian group. -/
def groupOrderedSumReps {G : Type*} [DecidableEq G] [AddCommGroup G]
    (A : Finset G) (s : G) : Finset (G × G) :=
  (A ×ˢ A).filter (fun p => p.1 + p.2 = s)

/-- Group `B₂[2]` upper bound in ordered-pair form (`≤ 4` ordered pairs per sum, implied by
unordered `r_A(s) ≤ 2`). -/
def IsGroupB22 {G : Type*} [DecidableEq G] [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ s : G, (groupOrderedSumReps A s).card ≤ 4

/-- Integer product set `mB + H = {m * b + h : b ∈ B, h ∈ H}`. -/
def prodSet (m : ℕ) (B H : Finset ℕ) : Finset ℕ :=
  (B ×ˢ H).image (fun p => m * p.1 + p.2)

/-- Import-free sum-shift proof of `|G| • a = 0` in any finite abelian group `G`. -/
private lemma card_nsmul_eq_zero_of_fintype {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (a : G) :
    Fintype.card G • a = 0 := by
  have himg : (Finset.univ : Finset G).image (fun g => g + a) = Finset.univ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨y - a, sub_add_cancel y a⟩
  have hinj : Function.Injective (fun g : G => g + a) := fun _ _ h => add_right_cancel h
  have hsum : ∑ g : G, g = (∑ g : G, g) + Fintype.card G • a := by
    calc ∑ g : G, g
        = ∑ g ∈ (Finset.univ : Finset G).image (fun g => g + a), g := by rw [himg]
      _ = ∑ g : G, (g + a) := Finset.sum_image (fun _ _ _ _ h => hinj h)
      _ = (∑ g : G, g) + ∑ _g : G, a := Finset.sum_add_distrib
      _ = (∑ g : G, g) + Fintype.card G • a := by rw [Finset.sum_const, Finset.card_univ]
  have h0 : (∑ g : G, g) + 0 = (∑ g : G, g) + Fintype.card G • a := by
    rw [add_zero]; exact hsum
  exact (add_left_cancel h0).symm

private lemma mul_two_nsmul_eq_zero {G : Type*} [AddCommGroup G] {a : G} (ha : a + a = 0) :
    ∀ k : ℕ, (2 * k) • a = 0
  | 0 => by simp
  | k + 1 => by
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h, add_nsmul, add_nsmul, one_nsmul, mul_two_nsmul_eq_zero ha k, zero_add, ha]

private lemma doubling_injective_of_odd_card {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] {k : ℕ} (hodd : Fintype.card G = 2 * k + 1) :
    Function.Injective (fun g : G => g + g) := by
  intro a b h
  dsimp only at h
  have hd : (a - b) + (a - b) = 0 := by
    have h1 : ((a - b) + (a - b)) + (b + b) = a + a := by
      calc ((a - b) + (a - b)) + (b + b)
          = (a - b) + ((a - b) + (b + b)) := add_assoc _ _ _
        _ = (a - b) + (((a - b) + b) + b) := by rw [← add_assoc (a - b) b b]
        _ = (a - b) + (a + b) := by rw [sub_add_cancel]
        _ = (a - b) + (b + a) := by rw [add_comm a b]
        _ = ((a - b) + b) + a := (add_assoc _ _ _).symm
        _ = a + a := by rw [sub_add_cancel]
    have h2 : ((a - b) + (a - b)) + (b + b) = 0 + (b + b) := by rw [h1, h, zero_add]
    exact add_right_cancel h2
  have hzero : (2 * k + 1) • (a - b) = 0 := by
    rw [← hodd]; exact card_nsmul_eq_zero_of_fintype (a - b)
  rw [add_nsmul, one_nsmul, mul_two_nsmul_eq_zero hd k, zero_add] at hzero
  exact sub_eq_zero.mp hzero

private lemma planarDiffSet_odd_card {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {H : Finset G} {q₀ : ℕ} (hH_diff : IsPlanarDiffSet H) (hH_card : H.card = q₀ + 1) :
    ∃ k : ℕ, Fintype.card G = 2 * k + 1 := by
  have hv := planarDiffSet_card H q₀ hH_diff hH_card
  rcases Nat.even_or_odd q₀ with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨2 * m ^ 2 + m, ?_⟩
    rw [hv, hm]; ring
  · refine ⟨2 * m ^ 2 + 3 * m + 1, ?_⟩
    rw [hv, hm]; ring

/-- **Theorem 23A (Exact Multiplier Characterization of Uncovered Residues):**
For any planar difference set `H ⊆ G` of size `q₀ + 1` (`q₀ ≥ 1`), a residue `r ∈ G`
is missed by `(H + H)^{nd} - H` if and only if `2H = H + r` (`2` is a multiplier with shift `r`). -/
theorem planar_not_mem_nondiagTriple_iff
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {H : Finset G} {q₀ : ℕ} (hq : 1 ≤ q₀)
    (hH_diff : IsPlanarDiffSet H) (hH_card : H.card = q₀ + 1) (r : G) :
    r ∉ nondiagTriple H ↔ H.image (fun h => h + h) = H.image (fun h => h + r) := by
  obtain ⟨k, hodd⟩ := planarDiffSet_odd_card hH_diff hH_card
  have hinj2 : Function.Injective (fun g : G => g + g) := doubling_injective_of_odd_card hodd
  have hinjr : Function.Injective (fun g : G => g + r) := fun _ _ h => add_right_cancel h
  constructor
  · intro hnot
    have hr_not_H : r ∉ H := by
      intro hrH
      have hpos : 0 < (H.erase r).card := by
        have := Finset.card_erase_add_one hrH; omega
      obtain ⟨h₁, hh₁⟩ := Finset.card_pos.mp hpos
      have hh₁_ne : h₁ ≠ r := (Finset.mem_erase.mp hh₁).1
      have hh₁_mem : h₁ ∈ H := (Finset.mem_erase.mp hh₁).2
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, h₁, hh₁_mem, r, hrH, h₁, hh₁_mem,
        hh₁_ne, ?_⟩
      rw [add_comm, add_sub_cancel_right]
    have hsub : H.image (fun h => h + h) ⊆ H.image (fun h => h + r) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨h, hh, rfl⟩
      have hne : r - h ≠ 0 := sub_ne_zero.mpr (fun heq => hr_not_H (heq ▸ hh))
      have hpos : 0 < ((H ×ˢ H).filter (fun p => p.1 - p.2 = r - h)).card := by
        rw [hH_diff (r - h) hne]; omega
      obtain ⟨⟨h₁, h₃⟩, hp⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      have hh1_eq : h₁ = h := by
        by_contra hh1_ne
        apply hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, h₁, hp.1.1, h, hh, h₃, hp.1.2,
          hh1_ne, ?_⟩
        rw [sub_eq_iff_eq_add]
        have h1 : h₁ = (r - h) + h₃ := sub_eq_iff_eq_add.mp hp.2
        calc h₁ + h = ((r - h) + h₃) + h := by rw [h1]
          _ = ((r - h) + h) + h₃ := add_right_comm _ _ _
          _ = r + h₃ := by rw [sub_add_cancel]
      rw [hh1_eq] at hp
      have h2 : h + h = h₃ + r := by
        have h1 : h = (r - h) + h₃ := sub_eq_iff_eq_add.mp hp.2
        calc h + h = ((r - h) + h₃) + h := congrArg (· + h) h1
          _ = ((r - h) + h) + h₃ := add_right_comm _ _ _
          _ = r + h₃ := by rw [sub_add_cancel]
          _ = h₃ + r := add_comm _ _
      exact Finset.mem_image.mpr ⟨h₃, hp.1.2, h2.symm⟩
    have hcard_eq : (H.image (fun h => h + h)).card = (H.image (fun h => h + r)).card := by
      rw [Finset.card_image_of_injective H hinj2, Finset.card_image_of_injective H hinjr]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · intro hmult hmem
    have hr_not_H : r ∉ H := by
      intro hrH
      have hpos : 0 < (H.erase r).card := by
        have := Finset.card_erase_add_one hrH; omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have ha_ne : a ≠ r := (Finset.mem_erase.mp ha).1
      have ha_mem : a ∈ H := (Finset.mem_erase.mp ha).2
      have h2a : a + a ∈ H.image (fun h => h + r) := by
        rw [← hmult]; exact Finset.mem_image.mpr ⟨a, ha_mem, rfl⟩
      rcases Finset.mem_image.mp h2a with ⟨b, hb, hba⟩
      have hsub_ba : b - a = a - r := by
        rw [sub_eq_iff_eq_add]
        have h1 : b + r = ((a - r) + a) + r := by
          calc b + r = a + a := hba
            _ = a + ((a - r) + r) := by rw [sub_add_cancel]
            _ = (a + (a - r)) + r := (add_assoc _ _ _).symm
            _ = ((a - r) + a) + r := by rw [add_comm a (a - r)]
        exact add_right_cancel h1
      have hcard1 := hH_diff (a - r) (sub_ne_zero.mpr ha_ne)
      have heq_pair : (b, a) = (a, r) := by
        refine (Finset.card_le_one.mp (by omega : ((H ×ˢ H).filter (fun p => p.1 - p.2 = a - r)).card ≤ 1))
          (b, a) ?_ (a, r) ?_
        · simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hb, ha_mem⟩, hsub_ba⟩
        · simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha_mem, hrH⟩, trivial⟩
      exact ha_ne (congrArg Prod.snd heq_pair)
    rcases (Finset.mem_filter.mp hmem).2 with ⟨h₁, hh₁, h₂, hh₂, h₃, hh₃, hne12, hsum⟩
    have h2h2 : h₂ + h₂ ∈ H.image (fun h => h + r) := by
      rw [← hmult]; exact Finset.mem_image.mpr ⟨h₂, hh₂, rfl⟩
    rcases Finset.mem_image.mp h2h2 with ⟨h₃', hh₃', hmul_eq⟩
    have hsub1 : h₁ - h₃ = r - h₂ := by
      rw [sub_eq_iff_eq_add]
      have h1 : h₁ + h₂ = r + h₃ := sub_eq_iff_eq_add.mp hsum
      have h2 : h₁ + h₂ = ((r - h₂) + h₃) + h₂ := by
        calc h₁ + h₂ = r + h₃ := h1
          _ = ((r - h₂) + h₂) + h₃ := by rw [sub_add_cancel]
          _ = ((r - h₂) + h₃) + h₂ := add_right_comm _ _ _
      exact add_right_cancel h2
    have hsub2 : h₂ - h₃' = r - h₂ := by
      rw [sub_eq_iff_eq_add]
      have h2 : h₂ + h₂ = ((r - h₂) + h₃') + h₂ := by
        calc h₂ + h₂ = h₃' + r := hmul_eq.symm
          _ = r + h₃' := add_comm _ _
          _ = ((r - h₂) + h₂) + h₃' := by rw [sub_add_cancel]
          _ = ((r - h₂) + h₃') + h₂ := add_right_comm _ _ _
      exact add_right_cancel h2
    have hrh2 : r - h₂ ≠ 0 := sub_ne_zero.mpr (fun heq => hr_not_H (heq ▸ hh₂))
    have hcard1 := hH_diff (r - h₂) hrh2
    have heq_pair : (h₁, h₃) = (h₂, h₃') := by
      refine (Finset.card_le_one.mp (by omega : ((H ×ˢ H).filter (fun p => p.1 - p.2 = r - h₂)).card ≤ 1))
        (h₁, h₃) ?_ (h₂, h₃') ?_
      · simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hh₁, hh₃⟩, hsub1⟩
      · simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hh₂, hh₃'⟩, hsub2⟩
    exact hne12 (congrArg Prod.fst heq_pair)

/-- **Theorem 23A (At Most One Uncovered Residue):** For any planar difference set `H ⊆ G`
of size `q₀ + 1` (`q₀ ≥ 1`), at most one element of `G` lies outside `(H + H)^{nd} - H`. -/
theorem planar_nondiagTriple_compl_card_le_one
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {H : Finset G} {q₀ : ℕ} (hq : 1 ≤ q₀)
    (hH_diff : IsPlanarDiffSet H) (hH_card : H.card = q₀ + 1) :
    (Finset.univ.filter (fun r : G => r ∉ nondiagTriple H)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun r₁ hr₁ r₂ hr₂ => ?_)
  have hm₁ := (planar_not_mem_nondiagTriple_iff hq hH_diff hH_card r₁).mp (Finset.mem_filter.mp hr₁).2
  have hm₂ := (planar_not_mem_nondiagTriple_iff hq hH_diff hH_card r₂).mp (Finset.mem_filter.mp hr₂).2
  have hshift : H.image (fun h => h + r₁) = H.image (fun h => h + r₂) := hm₁.symm.trans hm₂
  by_contra hne
  obtain ⟨h₁, hh₁, h₂, hh₂, hh12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
  have hmem₁ : h₁ + r₁ ∈ H.image (fun h => h + r₂) := by
    rw [← hshift]; exact Finset.mem_image.mpr ⟨h₁, hh₁, rfl⟩
  have hmem₂ : h₂ + r₁ ∈ H.image (fun h => h + r₂) := by
    rw [← hshift]; exact Finset.mem_image.mpr ⟨h₂, hh₂, rfl⟩
  rcases Finset.mem_image.mp hmem₁ with ⟨k₁, hk₁, heq₁⟩
  rcases Finset.mem_image.mp hmem₂ with ⟨k₂, hk₂, heq₂⟩
  have hsub_of : ∀ {k h : G}, k + r₂ = h + r₁ → k - h = r₁ - r₂ := by
    intro k h heq
    rw [sub_eq_iff_eq_add]
    have h2 : k + r₂ = ((r₁ - r₂) + h) + r₂ := by
      calc k + r₂ = h + r₁ := heq
        _ = r₁ + h := add_comm _ _
        _ = ((r₁ - r₂) + r₂) + h := by rw [sub_add_cancel]
        _ = ((r₁ - r₂) + h) + r₂ := add_right_comm _ _ _
    exact add_right_cancel h2
  have hcard1 := hH_diff (r₁ - r₂) (sub_ne_zero.mpr hne)
  have hpeq : (k₁, h₁) = (k₂, h₂) := by
    refine (Finset.card_le_one.mp (by omega : ((H ×ˢ H).filter (fun p => p.1 - p.2 = r₁ - r₂)).card ≤ 1))
      (k₁, h₁) ?_ (k₂, h₂) ?_
    · simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hk₁, hh₁⟩, hsub_of heq₁⟩
    · simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hk₂, hh₂⟩, hsub_of heq₂⟩
  exact hh12 (congrArg Prod.snd hpeq)

/-- When `2` is not a multiplier of `H`, `(H + H)^{nd} - H` covers 100% of `G`. -/
theorem planar_nondiagTriple_eq_univ_of_not_two_mult
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {H : Finset G} {q₀ : ℕ} (hq : 1 ≤ q₀)
    (hH_diff : IsPlanarDiffSet H) (hH_card : H.card = q₀ + 1)
    (hno2 : ∀ r : G, H.image (fun h => h + h) ≠ H.image (fun h => h + r)) :
    nondiagTriple H = Finset.univ := by
  ext r
  simp only [Finset.mem_univ, iff_true]
  by_contra hnot
  exact hno2 r ((planar_not_mem_nondiagTriple_iff hq hH_diff hH_card r).mp hnot)

/-- **Theorem 23A (Product-Group Self-Sealing):**
If `H ⊆ G₂` is a planar difference set (`q₀ ≥ 1`) without multiplier `2`, then for any
`B ⊆ G₁`, every `(x, r) ∉ B × H` with `x ∈ (B + B)^{nd} - B` violates `IsGroupB22`
when inserted into `B × H`. -/
theorem theorem23_group_self_sealing
    {G₁ G₂ : Type*} [Fintype G₁] [DecidableEq G₁] [AddCommGroup G₁]
    [Fintype G₂] [DecidableEq G₂] [AddCommGroup G₂]
    {B : Finset G₁} {H : Finset G₂} {q₀ : ℕ} (hq : 1 ≤ q₀)
    (hH_diff : IsPlanarDiffSet H) (hH_card : H.card = q₀ + 1)
    (hno2 : ∀ r : G₂, H.image (fun h => h + h) ≠ H.image (fun h => h + r))
    {x : G₁} {r : G₂} (hx : x ∈ nondiagTriple B) (hnot : (x, r) ∉ B ×ˢ H) :
    ¬ IsGroupB22 (insert (x, r) (B ×ˢ H)) := by
  have hr : r ∈ nondiagTriple H := by
    rw [planar_nondiagTriple_eq_univ_of_not_two_mult hq hH_diff hH_card hno2]
    exact Finset.mem_univ r
  rcases (Finset.mem_filter.mp hx).2 with ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, hb12, hbx⟩
  rcases (Finset.mem_filter.mp hr).2 with ⟨h₁, hh₁, h₂, hh₂, h₃, hh₃, hh12, hhr⟩
  let A := insert (x, r) (B ×ˢ H)
  let s : G₁ × G₂ := (b₁ + b₂, h₁ + h₂)
  let p₁ : (G₁ × G₂) × (G₁ × G₂) := ((b₁, h₁), (b₂, h₂))
  let p₂ : (G₁ × G₂) × (G₁ × G₂) := ((b₂, h₂), (b₁, h₁))
  let p₃ : (G₁ × G₂) × (G₁ × G₂) := ((b₁, h₂), (b₂, h₁))
  let p₄ : (G₁ × G₂) × (G₁ × G₂) := ((b₂, h₁), (b₁, h₂))
  let p₅ : (G₁ × G₂) × (G₁ × G₂) := ((x, r), (b₃, h₃))
  let p₆ : (G₁ × G₂) × (G₁ × G₂) := ((b₃, h₃), (x, r))
  have hmemA : ∀ {b : G₁} {h : G₂}, b ∈ B → h ∈ H → (b, h) ∈ A := fun hb hh =>
    Finset.mem_insert_of_mem (Finset.mem_product.mpr ⟨hb, hh⟩)
  have hxr_ne : ∀ {b : G₁} {h : G₂}, b ∈ B → h ∈ H → (x, r) ≠ (b, h) := fun hb hh heq =>
    hnot (heq ▸ Finset.mem_product.mpr ⟨hb, hh⟩)
  have hsum_xr : (x, r) + (b₃, h₃) = s := by
    refine Prod.ext ?_ ?_
    · change x + b₃ = b₁ + b₂
      rw [← hbx, sub_add_cancel]
    · change r + h₃ = h₁ + h₂
      rw [← hhr, sub_add_cancel]
  have hsub : ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset ((G₁ × G₂) × (G₁ × G₂))) ⊆
      groupOrderedSumReps A s := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [groupOrderedSumReps, Finset.mem_filter, Finset.mem_product]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨hmemA hb₁ hh₁, hmemA hb₂ hh₂⟩, rfl⟩
    · exact ⟨⟨hmemA hb₂ hh₂, hmemA hb₁ hh₁⟩, Prod.ext (add_comm _ _) (add_comm _ _)⟩
    · exact ⟨⟨hmemA hb₁ hh₂, hmemA hb₂ hh₁⟩, Prod.ext rfl (add_comm _ _)⟩
    · exact ⟨⟨hmemA hb₂ hh₁, hmemA hb₁ hh₂⟩, Prod.ext (add_comm _ _) rfl⟩
    · exact ⟨⟨Finset.mem_insert_self _ _, hmemA hb₃ hh₃⟩, hsum_xr⟩
    · exact ⟨⟨hmemA hb₃ hh₃, Finset.mem_insert_self _ _⟩, (add_comm _ _).trans hsum_xr⟩
  have hcard6 : ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset ((G₁ × G₂) × (G₁ × G₂))).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      intro h; exact hxr_ne hb₃ hh₃ (congrArg Prod.fst h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hxr_ne hb₂ hh₁ (congrArg Prod.fst h).symm,
        fun h => hxr_ne hb₁ hh₂ (congrArg Prod.snd h).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hb12 (congrArg (fun q => q.1.1) h),
        fun h => hxr_ne hb₁ hh₂ (congrArg Prod.fst h).symm,
        fun h => hxr_ne hb₂ hh₁ (congrArg Prod.snd h).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hb12 (congrArg (fun q => q.1.1) h).symm,
        fun h => hh12 (congrArg (fun q => q.1.2) h).symm,
        fun h => hxr_ne hb₂ hh₂ (congrArg Prod.fst h).symm,
        fun h => hxr_ne hb₁ hh₁ (congrArg Prod.snd h).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hb12 (congrArg (fun q => q.1.1) h),
        fun h => hh12 (congrArg (fun q => q.1.2) h),
        fun h => hb12 (congrArg (fun q => q.1.1) h),
        fun h => hxr_ne hb₁ hh₁ (congrArg Prod.fst h).symm,
        fun h => hxr_ne hb₂ hh₂ (congrArg Prod.snd h).symm⟩
  intro hB22
  have hle := le_trans (hcard6 ▸ Finset.card_le_card hsub) (hB22 s)
  omega

/-- **Theorem 23B (Integer Product Self-Sealing):**
In `ℕ`, any `x ∉ mB + H` (`∀ h ∈ H, h < m`) satisfying
`x + (m * b₃ + h₃) = (m * b₁ + h₁) + (m * b₂ + h₂)` for `b₁ ≠ b₂ ∈ B`, `b₃ ∈ B`,
`h₁ ≠ h₂ ∈ H`, `h₃ ∈ H` violates `IsB22 (insert x (mB + H))`. -/
theorem theorem23_nat_prod_self_sealing
    {m x : ℕ} {B H : Finset ℕ} (hH_lt : ∀ h ∈ H, h < m)
    (hnot : x ∉ prodSet m B H)
    {b₁ b₂ b₃ h₁ h₂ h₃ : ℕ}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B)
    (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (hh₃ : h₃ ∈ H)
    (hb12 : b₁ ≠ b₂) (hh12 : h₁ ≠ h₂)
    (heq : x + (m * b₃ + h₃) = (m * b₁ + h₁) + (m * b₂ + h₂)) :
    ¬ IsB22 (insert x (prodSet m B H)) := by
  have haux : ∀ {u₁ u₂ v₁ v₂ : ℕ},
      u₁ ∈ B → u₂ ∈ B → v₁ ∈ H → v₂ ∈ H → u₁ < u₂ → v₁ ≠ v₂ →
      x + (m * b₃ + h₃) = (m * u₁ + v₁) + (m * u₂ + v₂) →
      ¬ IsB22 (insert x (prodSet m B H)) := by
    intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hult hvne hsum hB22
    let A0 := prodSet m B H
    let A := insert x A0
    let s := (m * u₁ + v₁) + (m * u₂ + v₂)
    have hv₁_lt : v₁ < m := hH_lt v₁ hv₁
    have hv₂_lt : v₂ < m := hH_lt v₂ hv₂
    have hmul_le : m * (u₁ + 1) ≤ m * u₂ := Nat.mul_le_mul_left m hult
    have hmul_eq : m * (u₁ + 1) = m * u₁ + m := by ring
    have hle1 : m * u₁ + v₁ ≤ m * u₂ + v₂ := by omega
    have hle2 : m * u₁ + v₂ ≤ m * u₂ + v₁ := by omega
    have hmem0 : ∀ {b h : ℕ}, b ∈ B → h ∈ H → m * b + h ∈ A0 := fun {b h} hb hh =>
      Finset.mem_image.mpr ⟨(b, h), Finset.mem_product.mpr ⟨hb, hh⟩, rfl⟩
    let q₁ : ℕ × ℕ := (m * u₁ + v₁, m * u₂ + v₂)
    let q₂ : ℕ × ℕ := (m * u₁ + v₂, m * u₂ + v₁)
    let q₃ : ℕ × ℕ := if x ≤ m * b₃ + h₃ then (x, m * b₃ + h₃) else (m * b₃ + h₃, x)
    have hq₁_mem : q₁ ∈ unorderedSumReps A s := by
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product, q₁, s]
      exact ⟨⟨Finset.mem_insert_of_mem (hmem0 hu₁ hv₁),
        Finset.mem_insert_of_mem (hmem0 hu₂ hv₂)⟩, hle1, trivial⟩
    have hq₂_mem : q₂ ∈ unorderedSumReps A s := by
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product, q₂, s]
      refine ⟨⟨Finset.mem_insert_of_mem (hmem0 hu₁ hv₂),
        Finset.mem_insert_of_mem (hmem0 hu₂ hv₁)⟩, hle2, ?_⟩
      omega
    have hq₃_mem : q₃ ∈ unorderedSumReps A s := by
      dsimp only [q₃]
      split_ifs with hle
      · simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hmem0 hb₃ hh₃)⟩, hle, hsum⟩
      · simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_insert_of_mem (hmem0 hb₃ hh₃), Finset.mem_insert_self _ _⟩, by omega,
          by omega⟩
    have h12 : q₁ ≠ q₂ := by
      intro h; have := congrArg Prod.fst h; dsimp only [q₁, q₂] at this; omega
    have h13 : q₁ ≠ q₃ := by
      intro h
      dsimp only [q₁, q₃] at h
      split_ifs at h with hle
      · have hx : m * u₁ + v₁ = x := congrArg Prod.fst h
        exact hnot (by rw [← hx]; exact hmem0 hu₁ hv₁)
      · have hx : m * u₂ + v₂ = x := congrArg Prod.snd h
        exact hnot (by rw [← hx]; exact hmem0 hu₂ hv₂)
    have h23 : q₂ ≠ q₃ := by
      intro h
      dsimp only [q₂, q₃] at h
      split_ifs at h with hle
      · have hx : m * u₁ + v₂ = x := congrArg Prod.fst h
        exact hnot (by rw [← hx]; exact hmem0 hu₁ hv₂)
      · have hx : m * u₂ + v₁ = x := congrArg Prod.snd h
        exact hnot (by rw [← hx]; exact hmem0 hu₂ hv₁)
    have hsub : ({q₁, q₂, q₃} : Finset (ℕ × ℕ)) ⊆ unorderedSumReps A s := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact hq₁_mem
      · exact hq₂_mem
      · exact hq₃_mem
    have hcard3 : ({q₁, q₂, q₃} : Finset (ℕ × ℕ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have hle := le_trans (hcard3 ▸ Finset.card_le_card hsub) (hB22 s)
    omega
  rcases lt_or_gt_of_ne hb12 with hlt | hgt
  · exact haux hb₁ hb₂ hh₁ hh₂ hlt hh12 heq
  · exact haux hb₂ hb₁ hh₂ hh₁ hgt (Ne.symm hh12) (by omega)

/-- Zero-carry specialization of Theorem 23B: `x = m * b_x + r` with
`b_x + b₃ = b₁ + b₂` and `r + h₃ = h₁ + h₂`. -/
theorem theorem23_nat_prod_self_sealing_zero_carry
    {m b_x r : ℕ} {B H : Finset ℕ} (hH_lt : ∀ h ∈ H, h < m)
    (hnot : m * b_x + r ∉ prodSet m B H)
    {b₁ b₂ b₃ h₁ h₂ h₃ : ℕ}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B)
    (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (hh₃ : h₃ ∈ H)
    (hb12 : b₁ ≠ b₂) (hh12 : h₁ ≠ h₂)
    (hb_sum : b_x + b₃ = b₁ + b₂) (hh_sum : r + h₃ = h₁ + h₂) :
    ¬ IsB22 (insert (m * b_x + r) (prodSet m B H)) := by
  refine theorem23_nat_prod_self_sealing hH_lt hnot hb₁ hb₂ hb₃ hh₁ hh₂ hh₃ hb12 hh12 ?_
  calc (m * b_x + r) + (m * b₃ + h₃)
      = m * (b_x + b₃) + (r + h₃) := by ring
    _ = m * (b₁ + b₂) + (h₁ + h₂) := by rw [hb_sum, hh_sum]
    _ = (m * b₁ + h₁) + (m * b₂ + h₂) := by ring

end Erdos158Projective
