import Defs
import Erdos158Cubes
import Erdos158Fibers
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

open Erdos158 (two_mul_le_sq_add_sq)
open Erdos158.N (unorderedSumReps crossSumReps CrossB22 fiber strictPairs posDiffs)
open Erdos158.N.Unordered (IsB22 IsSidon diffCount)

/-!
# Erdős Problem #158 — Multi-Scale & Multi-Window Locks (Theorems 16–19)

Standalone Lean 4 (`v4.38.0-rc2`) formalization of Layer-3 multi-scale coupling results:

* **Theorem 16 (Linear-Density `S₂` Lower Bound):**
  - `harmonic_l2_block_lb`: exact 4-adic Abel-summation `L²` lower bound
    `(L + 2)² * R² ≤ (3 * L + 4) * ∑_{t < 4^L} w_t²`.
  - `short_diff_mass_lb` & `linear_density_s2_lb`: unconditional linear-density bound
    `D ≤ 2 * |S₂^{(<D)}(A)|` at scale `D = X / 4^L` for dense `B₂[2]` sets.
* **Theorem 17 (Weighted Multi-Window Product Lock & Sheared Modulus Lock):**
  - `weighted_multi_window_product_lock`: `∑_{t < T, |B_t|, |H_t| ≥ 2} |W_t|² ≤ 8 * M_B * m₀`.
  - `multi_window_product_density_cap`: kills both smooth and clumpy infinite `m₀ B_t + H_t` sets.
  - `sheared_modulus_lock`: `|B₀| * |H₀| * (|H₀| - 1) ≤ 2 * ((m₂ - m₁) * M_B + 2 * H_max)`.
* **Theorem 18 (Multi-Window Cherry-Involution & Box-Disjointness Lock):**
  - `multi_window_cherry_involution_disjoint`: `C⁺(W₁)` disjoint from `τ(C⁺(W₂))`.
  - `multi_window_box_shapes_disjoint` & `multi_window_box_shapes_card_bound`:
    pairwise disjointness and global `m`-packing bound on 4-point box shapes.
* **Theorem 19 (Sidon-in-Product Almost-Injectivity & Collapse):**
  - `sidon_product_almost_injective`: `|W| ≤ |resProj W m₀| + (M_B - 1)`.
  - `sidon_product_collapse`: `(|W| - |resProj W m₀|)² ≤ 2 * |resProj W m₀| * (M_B - 1)`.
-/

namespace Erdos158MultiScale

open scoped BigOperators

/-! ## Section 0: Core Definitions & Elementary `ℕ` / `Finset` Helpers -/

/-- Short-witnessed saturated sums `S₂^{(<D)}(A)` witnessed by `1 ≤ d < D`. -/
def shortSatSums (A : Finset ℕ) (D : ℕ) : Finset ℕ :=
  (Finset.Ico 1 D).biUnion (fun d => ((fiber A d).offDiag).image (fun p => p.1 + p.2 + d))

/-- Total short-difference mass `M₁(A, D) = ∑_{1 ≤ d < D} r_A(d)`. -/
def shortDiffMass (A : Finset ℕ) (D : ℕ) : ℕ :=
  ∑ d ∈ Finset.Ico 1 D, diffCount A d

/-- The `t`-th length-`D` block `A ∩ [tD, (t+1)D)`. -/
def block (A : Finset ℕ) (D t : ℕ) : Finset ℕ :=
  A.filter (fun a => t * D ≤ a ∧ a < (t + 1) * D)

/-- Element count `w_t = |A ∩ [tD, (t+1)D)|`. -/
def blockCount (A : Finset ℕ) (D t : ℕ) : ℕ :=
  (block A D t).card

private lemma sq_eq_mul_pred_add (n : ℕ) : n ^ 2 = n * (n - 1) + n := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma sq_le_two_mul_mul_pred {n : ℕ} (hn : 2 ≤ n) : n ^ 2 ≤ 2 * (n * (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : 2 + k - 1 = k + 1 := by omega
  rw [hsub]
  have hid : 2 * ((2 + k) * (k + 1)) = (2 + k) ^ 2 + k * k + 2 * k := by ring
  omega

private lemma offDiag_card_eq_mul_pred {α : Type*} [DecidableEq α] (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card]
  cases h : s.card with
  | zero => simp
  | succ k =>
    have hid : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    rw [Nat.add_sub_cancel, hid, Nat.add_sub_cancel]

private lemma two_mul_card_strictPairs (S : Finset ℕ) :
    2 * (strictPairs S).card = S.card * (S.card - 1) := by
  let R : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.2 < p.1)
  have hdisj : Disjoint (strictPairs S) R := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [strictPairs, R, Finset.mem_filter] at hp1 hp2
    omega
  have hunion : strictPairs S ∪ R = S.offDiag := by
    ext ⟨a, b⟩
    simp only [strictPairs, R, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hgt⟩) <;> exact ⟨ha, hb, by omega⟩
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hgt⟩
  have hswap : R = (strictPairs S).image Prod.swap := by
    ext ⟨a, b⟩
    simp only [strictPairs, R, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hgt⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hgt⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx⟩, hlt⟩
  have hRcard : R.card = (strictPairs S).card := by
    rw [hswap]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  have htot : (strictPairs S).card + R.card = S.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hRcard, offDiag_card_eq_mul_pred] at htot
  omega

/-- Elementary Cauchy–Schwarz inequality in `ℕ`. -/
theorem sum_mul_sq_le_sq_mul_sq_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have h2 : 2 * (∑ i ∈ s, f i * g i) ^ 2 ≤ 2 * ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2)) := by
    calc 2 * (∑ i ∈ s, f i * g i) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, 2 * (f i * g j) * (f j * g i) := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i * g j) ^ 2 + (f j * g i) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact two_mul_le_sq_add_sq (f i * g j) (f j * g i)
      _ = (∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2) + (∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2) := by
            simp_rw [Finset.sum_add_distrib, mul_pow]
      _ = 2 * ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2)) := by
            have hA : ∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2 =
                (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by
              rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
            have hB : ∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2 =
                (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by
              rw [Finset.sum_comm]
              exact hA
            rw [hA, hB]
            ring
  omega

private lemma card_ge_two_of_distinct {α : Type*} [DecidableEq α] {S : Finset α}
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : 2 ≤ S.card := by
  let f : ℕ → α := fun i => if i = 0 then a else b
  have hle : (Finset.range 2).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl <;> simp [f, ha, hb]
    · intro i hi j hj hEq
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      have hi' : i = 0 ∨ i = 1 := by omega
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
        simp [f, hab, hab.symm] at hEq ⊢
  simpa using hle

private lemma card_ge_three_of_distinct {α : Type*} [DecidableEq α] {S : Finset α}
    {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.card := by
  let f : ℕ → α := fun i => if i = 0 then a else if i = 1 then b else c
  have hle : (Finset.range 3).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl | rfl <;> simp [f, ha, hb, hc]
    · intro i hi j hj hEq
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
        simp [f, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at hEq ⊢
  simpa using hle

private lemma card_quad_le_four {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset α)
  have h2 := Finset.card_insert_le b ({c, d} : Finset α)
  have h3 := Finset.card_insert_le c ({d} : Finset α)
  have h4 : ({d} : Finset α).card = 1 := Finset.card_singleton d
  omega

private lemma mul_add_ne_of_ne {m u₁ u₂ h₁ h₂ : ℕ}
    (h1 : h₁ < m) (h2 : h₂ < m) (hne : u₁ ≠ u₂) : m * u₁ + h₁ ≠ m * u₂ + h₂ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : m * (u₁ + 1) ≤ m * u₂ := Nat.mul_le_mul_left m hlt
    have : m * u₁ + h₁ < m * u₂ + h₂ := by
      calc m * u₁ + h₁ < m * u₁ + m := Nat.add_lt_add_left h1 _
        _ = m * (u₁ + 1) := by ring
        _ ≤ m * u₂ := hstep
        _ ≤ m * u₂ + h₂ := Nat.le_add_right _ _
    omega
  · have hstep : m * (u₂ + 1) ≤ m * u₁ := Nat.mul_le_mul_left m hgt
    have : m * u₂ + h₂ < m * u₁ + h₁ := by
      calc m * u₂ + h₂ < m * u₂ + m := Nat.add_lt_add_left h2 _
        _ = m * (u₂ + 1) := by ring
        _ ≤ m * u₁ := hstep
        _ ≤ m * u₁ + h₁ := Nat.le_add_right _ _
    omega

private lemma mem_unorderedSumReps_minmax {A : Finset ℕ} {a b s : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hsum : a + b = s) :
    (min a b, max a b) ∈ unorderedSumReps A s := by
  have hmin : min a b = a ∨ min a b = b := by omega
  have hmax : max a b = a ∨ max a b = b := by omega
  simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨?_, ?_⟩, by omega, by omega⟩
  · rcases hmin with h | h <;> rw [h] <;> assumption
  · rcases hmax with h | h <;> rw [h] <;> assumption

private lemma two_mul_card_posDiffs_of_sidon {S : Finset ℕ} (hS : IsSidon S) :
    2 * (posDiffs S).card = S.card * (S.card - 1) := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (strictPairs S : Set (ℕ × ℕ)) := by
    intro p hp q hq hEq
    simp only [Finset.mem_coe, strictPairs, Finset.mem_filter, Finset.mem_product] at hp hq
    rcases p with ⟨a₁, a₂⟩
    rcases q with ⟨b₁, b₂⟩
    simp only at hp hq hEq
    by_contra hne
    have hne1 : a₁ ≠ b₁ := by
      intro h1
      apply hne
      ext <;> omega
    let s := a₁ + b₂
    let u₁ : ℕ × ℕ := (min a₁ b₂, max a₁ b₂)
    let u₂ : ℕ × ℕ := (min b₁ a₂, max b₁ a₂)
    have hu1 : u₁ ∈ unorderedSumReps S s := mem_unorderedSumReps_minmax hp.1.1 hq.1.2 rfl
    have hu2 : u₂ ∈ unorderedSumReps S s := mem_unorderedSumReps_minmax hq.1.1 hp.1.2 (by dsimp [s]; omega)
    have hdiff : u₁ ≠ u₂ := by
      intro heq
      have hfst : min a₁ b₂ = min b₁ a₂ := congrArg Prod.fst heq
      omega
    have hge2 : 2 ≤ (unorderedSumReps S s).card := card_ge_two_of_distinct hu1 hu2 hdiff
    have hle1 := hS s
    omega
  rw [posDiffs, Finset.card_image_of_injOn hinj]
  exact two_mul_card_strictPairs S

/-! ## Section 1 (Theorem 16): 4-Adic Harmonic `L²` Lemma & Linear-Density `S₂` Lower Bound -/

/-- Recursive 4-adic weight sequence `v_L(t)` on `t < 4^L`:
`v_0(0) = 2`, and `v_{L+1}(t) = 2 * v_L(t)` for `t < 4^L` else `2`. -/
def fourAdicWeight : ℕ → ℕ → ℕ
  | 0, _ => 2
  | L + 1, t => if t < 4 ^ L then 2 * fourAdicWeight L t else 2

/-- Exact `L²` norm of the 4-adic weight sequence:
`∑_{t < 4^L} v_L(t)² = (3L + 4) * 4^L`. -/
lemma sum_sq_fourAdicWeight (L : ℕ) :
    ∑ t ∈ Finset.range (4 ^ L), (fourAdicWeight L t) ^ 2 = (3 * L + 4) * 4 ^ L := by
  induction L with
  | zero =>
    simp [fourAdicWeight]
  | succ L ih =>
    have hle : 4 ^ L ≤ 4 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ L)
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have h1 : ∑ t ∈ Finset.range (4 ^ L), (fourAdicWeight (L + 1) t) ^ 2 =
        4 * ∑ t ∈ Finset.range (4 ^ L), (fourAdicWeight L t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_range] at ht
      simp only [fourAdicWeight, ht, ↓reduceIte]
      ring
    have h2 : ∑ t ∈ Finset.Ico (4 ^ L) (4 ^ (L + 1)), (fourAdicWeight (L + 1) t) ^ 2 =
        (4 ^ (L + 1) - 4 ^ L) * 4 := by
      have hcongr : ∑ t ∈ Finset.Ico (4 ^ L) (4 ^ (L + 1)), (fourAdicWeight (L + 1) t) ^ 2 =
          ∑ _t ∈ Finset.Ico (4 ^ L) (4 ^ (L + 1)), 4 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.mem_Ico] at ht
        have hnot : ¬ (t < 4 ^ L) := by omega
        simp [fourAdicWeight, hnot]
      rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.card_Ico]
    rw [h1, ih, h2]
    have hpow : 4 ^ (L + 1) = 4 * 4 ^ L := by ring
    have hsub : 4 ^ (L + 1) - 4 ^ L = 3 * 4 ^ L := by omega
    rw [hsub]
    ring

/-- Exact 4-adic summation-by-parts identity for any nonnegative sequence `w : ℕ → ℕ`. -/
lemma sum_mul_fourAdicWeight (w : ℕ → ℕ) (L : ℕ) :
    ∑ t ∈ Finset.range (4 ^ L), w t * fourAdicWeight L t =
      (∑ j ∈ Finset.range L, 2 ^ (L - j) * (∑ t ∈ Finset.range (4 ^ j), w t)) +
        2 * (∑ t ∈ Finset.range (4 ^ L), w t) := by
  induction L with
  | zero =>
    simp [fourAdicWeight, mul_comm]
  | succ L ih =>
    have hle : 4 ^ L ≤ 4 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ L)
    have hsplit : ∑ t ∈ Finset.range (4 ^ (L + 1)), w t * fourAdicWeight (L + 1) t =
        2 * (∑ t ∈ Finset.range (4 ^ L), w t * fourAdicWeight L t) +
          2 * (∑ t ∈ Finset.Ico (4 ^ L) (4 ^ (L + 1)), w t) := by
      rw [← Finset.sum_range_add_sum_Ico _ hle]
      have hA : ∑ t ∈ Finset.range (4 ^ L), w t * fourAdicWeight (L + 1) t =
          2 * ∑ t ∈ Finset.range (4 ^ L), w t * fourAdicWeight L t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.mem_range] at ht
        simp only [fourAdicWeight, ht, ↓reduceIte]
        ring
      have hB : ∑ t ∈ Finset.Ico (4 ^ L) (4 ^ (L + 1)), w t * fourAdicWeight (L + 1) t =
          2 * ∑ t ∈ Finset.Ico (4 ^ L) (4 ^ (L + 1)), w t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.mem_Ico] at ht
        have hnot : ¬ (t < 4 ^ L) := by omega
        simp only [fourAdicWeight, hnot, ↓reduceIte]
        ring
      rw [hA, hB]
    have htail : (∑ t ∈ Finset.range (4 ^ L), w t) +
        (∑ t ∈ Finset.Ico (4 ^ L) (4 ^ (L + 1)), w t) =
        ∑ t ∈ Finset.range (4 ^ (L + 1)), w t :=
      Finset.sum_range_add_sum_Ico w hle
    have hpow_shift : 2 * (∑ j ∈ Finset.range L, 2 ^ (L - j) * (∑ t ∈ Finset.range (4 ^ j), w t)) =
        ∑ j ∈ Finset.range L, 2 ^ (L + 1 - j) * (∑ t ∈ Finset.range (4 ^ j), w t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hsub : L + 1 - j = (L - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hsum_succ : ∑ j ∈ Finset.range (L + 1),
          2 ^ (L + 1 - j) * (∑ t ∈ Finset.range (4 ^ j), w t) =
        (∑ j ∈ Finset.range L, 2 ^ (L + 1 - j) * (∑ t ∈ Finset.range (4 ^ j), w t)) +
          2 * (∑ t ∈ Finset.range (4 ^ L), w t) := by
      rw [Finset.sum_range_succ]
      have hsub : L + 1 - L = 1 := by omega
      simp [hsub]
    rw [hsplit, ih, mul_add, hpow_shift, hsum_succ]
    omega

/-- **Theorem 16a (4-Adic Abel-Summation Harmonic `L²` Lower Bound).**
If `∑_{t < 4^j} w_t ≥ 2^j * R` for all `0 ≤ j ≤ L`, then
`(L + 2)² * R² ≤ (3L + 4) * ∑_{t < 4^L} w_t²`. -/
theorem harmonic_l2_block_lb (w : ℕ → ℕ) (L R : ℕ)
    (hden : ∀ j ≤ L, 2 ^ j * R ≤ ∑ t ∈ Finset.range (4 ^ j), w t) :
    (L + 2) ^ 2 * R ^ 2 ≤ (3 * L + 4) * ∑ t ∈ Finset.range (4 ^ L), (w t) ^ 2 := by
  have hlin : (L + 2) * 2 ^ L * R ≤ ∑ t ∈ Finset.range (4 ^ L), w t * fourAdicWeight L t := by
    rw [sum_mul_fourAdicWeight]
    have hterm : ∑ j ∈ Finset.range L, 2 ^ L * R ≤
        ∑ j ∈ Finset.range L, 2 ^ (L - j) * (∑ t ∈ Finset.range (4 ^ j), w t) := by
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hjL : j ≤ L := Nat.le_of_lt hj
      calc 2 ^ L * R = 2 ^ (L - j) * (2 ^ j * R) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjL]
        _ ≤ 2 ^ (L - j) * (∑ t ∈ Finset.range (4 ^ j), w t) :=
            Nat.mul_le_mul_left _ (hden j hjL)
    have hconst : ∑ _j ∈ Finset.range L, 2 ^ L * R = L * (2 ^ L * R) := by
      simp [Finset.sum_const]
    have hlast : 2 * (2 ^ L * R) ≤ 2 * (∑ t ∈ Finset.range (4 ^ L), w t) :=
      Nat.mul_le_mul_left 2 (hden L le_rfl)
    rw [hconst] at hterm
    have hgoal : (L + 2) * 2 ^ L * R = L * (2 ^ L * R) + 2 * (2 ^ L * R) := by ring
    omega
  have hcs := sum_mul_sq_le_sq_mul_sq_nat (Finset.range (4 ^ L)) w (fourAdicWeight L)
  rw [sum_sq_fourAdicWeight] at hcs
  have hsq : ((L + 2) * 2 ^ L * R) ^ 2 ≤
      (∑ t ∈ Finset.range (4 ^ L), (w t) ^ 2) * ((3 * L + 4) * 4 ^ L) :=
    le_trans (Nat.pow_le_pow_left hlin 2) hcs
  have hpow4 : (2 ^ L) ^ 2 = 4 ^ L := by
    rw [← pow_mul, mul_comm L 2, pow_mul]
    rfl
  have hL : ((L + 2) * 2 ^ L * R) ^ 2 = ((L + 2) ^ 2 * R ^ 2) * 4 ^ L := by
    calc ((L + 2) * 2 ^ L * R) ^ 2
        = (L + 2) ^ 2 * R ^ 2 * (2 ^ L) ^ 2 := by ring
      _ = ((L + 2) ^ 2 * R ^ 2) * 4 ^ L := by rw [hpow4]
  have hR : (∑ t ∈ Finset.range (4 ^ L), (w t) ^ 2) * ((3 * L + 4) * 4 ^ L) =
      ((3 * L + 4) * ∑ t ∈ Finset.range (4 ^ L), (w t) ^ 2) * 4 ^ L := by ring
  rw [hL, hR] at hsq
  have hpos : 0 < 4 ^ L := Nat.pow_pos (by decide : 0 < 4)
  exact Nat.le_of_mul_le_mul_right hsq hpos

private lemma block_pairwiseDisjoint (A : Finset ℕ) (D T : ℕ) :
    ((Finset.range T : Finset ℕ) : Set ℕ).PairwiseDisjoint (block A D) := by
  intro t₁ _ t₂ _ hne
  refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
  simp only [block, Finset.mem_filter] at ha1 ha2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (t₁ + 1) * D ≤ t₂ * D := Nat.mul_le_mul_right D hlt
    omega
  · have hstep : (t₂ + 1) * D ≤ t₁ * D := Nat.mul_le_mul_right D hgt
    omega

private lemma sum_blockCount_eq_filter_card (A : Finset ℕ) {D : ℕ} (hD : 0 < D) (T : ℕ) :
    ∑ t ∈ Finset.range T, blockCount A D t = (A.filter (fun a => a < T * D)).card := by
  have hunion : (Finset.range T).biUnion (block A D) = A.filter (fun a => a < T * D) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_range, block, Finset.mem_filter]
    constructor
    · rintro ⟨t, ht, ha, _, hlt⟩
      refine ⟨ha, lt_of_lt_of_le hlt (Nat.mul_le_mul_right D ht)⟩
    · rintro ⟨ha, hlt⟩
      refine ⟨a / D, (Nat.div_lt_iff_lt_mul hD).mpr hlt, ha, ?_, ?_⟩
      · have hdm := Nat.div_add_mod a D
        rw [mul_comm]
        omega
      · have hdm := Nat.div_add_mod a D
        have hmod := Nat.mod_lt a hD
        have hmul : (a / D + 1) * D = D * (a / D) + D := by ring
        omega
  rw [← hunion, Finset.card_biUnion (block_pairwiseDisjoint A D T)]
  rfl

private lemma sum_block_pairs_le_two_mul_shortDiffMass (A : Finset ℕ) (D T : ℕ) :
    ∑ t ∈ Finset.range T, blockCount A D t * (blockCount A D t - 1) ≤
      2 * shortDiffMass A D := by
  let P : ℕ → Finset (ℕ × ℕ) := fun t => strictPairs (block A D t)
  have hdisj : ((Finset.range T : Finset ℕ) : Set ℕ).PairwiseDisjoint P := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [P, strictPairs, block, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : (t₁ + 1) * D ≤ t₂ * D := Nat.mul_le_mul_right D hlt
      omega
    · have hstep : (t₂ + 1) * D ≤ t₁ * D := Nat.mul_le_mul_right D hgt
      omega
  let U : Finset (ℕ × ℕ) := (Finset.range T).biUnion P
  let F : ℕ → Finset (ℕ × ℕ) := fun d => (fiber A d).image (fun a => (d, a))
  have hFdisj : ((Finset.Ico 1 D : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    simp only [F, Finset.mem_image] at hq1 hq2
    rcases hq1 with ⟨_, _, rfl⟩
    rcases hq2 with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm
  let V : Finset (ℕ × ℕ) := (Finset.Ico 1 D).biUnion F
  have hUleV : U.card ≤ V.card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2 - p.1, p.1)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, U, Finset.mem_biUnion, Finset.mem_range, P, strictPairs,
        block, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨t, _, ⟨⟨haA, hta, _⟩, ⟨hbA, _, htb⟩⟩, hlt⟩
      simp only [Finset.mem_coe, V, F, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
        fiber, Finset.mem_filter]
      refine ⟨p.2 - p.1, ⟨by omega, ?_⟩, p.1, ⟨haA, ?_⟩, rfl⟩
      · have hstep : (t + 1) * D = t * D + D := by ring
        omega
      · have hadd : p.1 + (p.2 - p.1) = p.2 := by omega
        rw [hadd]
        exact hbA
    · intro p hp q hq hEq
      simp only [Finset.mem_coe, U, Finset.mem_biUnion, Finset.mem_range, P, strictPairs,
        Finset.mem_filter] at hp hq
      rcases hp with ⟨_, _, _, hltp⟩
      rcases hq with ⟨_, _, _, hltq⟩
      have hd : p.2 - p.1 = q.2 - q.1 := congrArg Prod.fst hEq
      have ha : p.1 = q.1 := congrArg Prod.snd hEq
      ext <;> omega
  have hUcard : U.card = ∑ t ∈ Finset.range T, (P t).card := Finset.card_biUnion hdisj
  have hVcard : V.card = shortDiffMass A D := by
    rw [Finset.card_biUnion hFdisj]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    rfl
  have hsum : ∑ t ∈ Finset.range T, blockCount A D t * (blockCount A D t - 1) =
      2 * ∑ t ∈ Finset.range T, (P t).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (two_mul_card_strictPairs (block A D t)).symm
  rw [hsum, ← hUcard, ← hVcard]
  exact Nat.mul_le_mul_left 2 hUleV

/-- **Theorem 16b (Short-Difference Mass Lower Bound).** -/
theorem short_diff_mass_lb (A : Finset ℕ) {D : ℕ} (hD : 0 < D) (L R : ℕ)
    (hden : ∀ j ≤ L, 2 ^ j * R ≤ (A.filter (fun a => a < 4 ^ j * D)).card) :
    (L + 2) ^ 2 * R ^ 2 ≤ (3 * L + 4) * (2 * shortDiffMass A D + A.card) := by
  have hden' : ∀ j ≤ L, 2 ^ j * R ≤ ∑ t ∈ Finset.range (4 ^ j), blockCount A D t := by
    intro j hj
    rw [sum_blockCount_eq_filter_card A hD (4 ^ j)]
    exact hden j hj
  have hl2 := harmonic_l2_block_lb (blockCount A D) L R hden'
  have hsq : ∑ t ∈ Finset.range (4 ^ L), (blockCount A D t) ^ 2 ≤
      2 * shortDiffMass A D + A.card := by
    have hsplit : ∑ t ∈ Finset.range (4 ^ L), (blockCount A D t) ^ 2 =
        (∑ t ∈ Finset.range (4 ^ L), blockCount A D t * (blockCount A D t - 1)) +
          ∑ t ∈ Finset.range (4 ^ L), blockCount A D t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => sq_eq_mul_pred_add (blockCount A D t)
    have hpair := sum_block_pairs_le_two_mul_shortDiffMass A D (4 ^ L)
    have hcnt : ∑ t ∈ Finset.range (4 ^ L), blockCount A D t ≤ A.card := by
      rw [sum_blockCount_eq_filter_card A hD (4 ^ L)]
      exact Finset.card_filter_le _ _
    omega
  exact le_trans hl2 (Nat.mul_le_mul_left (3 * L + 4) hsq)

/-- Standalone 1-sided rectangle-pair bound for `B₂[2]` sets:
`∑_{1 ≤ d < D} r_A(d)(r_A(d) - 1) ≤ 4 * |S₂^{(<D)}(A)|`. -/
theorem rect_pairs_short_le_four_mul_shortSatSums (A : Finset ℕ) (D : ℕ) (hA : IsB22 A) :
    ∑ d ∈ Finset.Ico 1 D, diffCount A d * (diffCount A d - 1) ≤ 4 * (shortSatSums A D).card := by
  let G : ℕ → Finset (ℕ × ℕ × ℕ) := fun d => ((fiber A d).offDiag).image (fun p => (d, p))
  have hGdisj : ((Finset.Ico 1 D : Finset ℕ) : Set ℕ).PairwiseDisjoint G := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    simp only [G, Finset.mem_image] at hq1 hq2
    rcases hq1 with ⟨_, _, rfl⟩
    rcases hq2 with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm
  let T : Finset (ℕ × ℕ × ℕ) := (Finset.Ico 1 D).biUnion G
  let f : (ℕ × ℕ × ℕ) → ℕ := fun x => x.2.1 + x.2.2 + x.1
  have hmaps : ∀ x ∈ T, f x ∈ shortSatSums A D := by
    intro x hx
    simp only [T, G, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with ⟨d, hd, p, hp, rfl⟩
    simp only [shortSatSums, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨d, hd, p, hp, rfl⟩
  have hTcard : T.card = ∑ d ∈ Finset.Ico 1 D, diffCount A d * (diffCount A d - 1) := by
    rw [Finset.card_biUnion hGdisj]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact offDiag_card_eq_mul_pred (fiber A d)
  rw [← hTcard, Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ s ∈ shortSatSums A D, (T.filter (fun x => f x = s)).card ≤ 4 := by
    intro s _
    set Ts := T.filter (fun x => f x = s)
    by_cases hne : Ts.Nonempty
    · obtain ⟨⟨d₀', a₀', b₀'⟩, hx₀⟩ := hne
      simp only [Ts, T, G, f, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico,
        Finset.mem_image, Finset.mem_offDiag, fiber] at hx₀
      rcases hx₀ with ⟨⟨d₀, ⟨hd₀1, _⟩, ⟨a₀, b₀⟩, ⟨⟨ha₀A, ha₀dA⟩, ⟨hb₀A, hb₀dA⟩, hab₀⟩, hEq0⟩, hs₀⟩
      simp only [Prod.mk.injEq] at hEq0
      rcases hEq0 with ⟨rfl, rfl, rfl⟩
      let q₁ : ℕ × ℕ := (min a₀ (b₀ + d₀), max a₀ (b₀ + d₀))
      let q₂ : ℕ × ℕ := (min b₀ (a₀ + d₀), max b₀ (a₀ + d₀))
      have hq₁ : q₁ ∈ unorderedSumReps A s := mem_unorderedSumReps_minmax ha₀A hb₀dA (by omega)
      have hq₂ : q₂ ∈ unorderedSumReps A s := mem_unorderedSumReps_minmax hb₀A ha₀dA (by omega)
      have hqne : q₁ ≠ q₂ := by
        intro heq
        have h1 : min a₀ (b₀ + d₀) = min b₀ (a₀ + d₀) := congrArg Prod.fst heq
        have h2 : max a₀ (b₀ + d₀) = max b₀ (a₀ + d₀) := congrArg Prod.snd heq
        omega
      have hq1_ne_fst : q₁.1 ≠ q₂.1 := by
        intro hfst
        have hs1 : q₁.1 + q₁.2 = s := by simp only [q₁]; omega
        have hs2 : q₂.1 + q₂.2 = s := by simp only [q₂]; omega
        apply hqne
        ext <;> omega
      let u : ℕ × ℕ := if q₁.1 < q₂.1 then q₁ else q₂
      let v : ℕ × ℕ := if q₁.1 < q₂.1 then q₂ else q₁
      have hu_mem : u ∈ unorderedSumReps A s := by dsimp [u]; split_ifs <;> assumption
      have hv_mem : v ∈ unorderedSumReps A s := by dsimp [v]; split_ifs <;> assumption
      have huv_ne : u ≠ v := by
        dsimp [u, v]; split_ifs
        · exact hqne
        · exact hqne.symm
      have huv_ord : u.1 < v.1 ∧ v.1 ≤ v.2 ∧ v.2 < u.2 := by
        have h1 : q₁.1 ≤ q₁.2 ∧ q₁.1 + q₁.2 = s := by simp only [q₁]; omega
        have h2 : q₂.1 ≤ q₂.2 ∧ q₂.1 + q₂.2 = s := by simp only [q₂]; omega
        dsimp [u, v]; split_ifs <;> omega
      have hmem_uv : ∀ p ∈ unorderedSumReps A s, p = u ∨ p = v := by
        intro p hp
        by_contra hnot
        have hpu : p ≠ u := fun h => hnot (Or.inl h)
        have hpv : p ≠ v := fun h => hnot (Or.inr h)
        have hge3 := card_ge_three_of_distinct hp hu_mem hv_mem hpu hpv huv_ne
        have hle2 := hA s
        omega
      let target : Finset (ℕ × ℕ) := {(u.1, v.1), (u.1, v.2), (v.1, u.1), (v.2, u.1)}
      have hle_target : Ts.card ≤ target.card := by
        refine Finset.card_le_card_of_injOn (fun x => x.2) ?_ ?_
        · intro x hx
          rcases x with ⟨d', a', b'⟩
          simp only [Finset.mem_coe, Ts, T, G, f, Finset.mem_filter, Finset.mem_biUnion,
            Finset.mem_Ico, Finset.mem_image, Finset.mem_offDiag, fiber] at hx
          rcases hx with ⟨⟨d, ⟨hd1, _⟩, ⟨a, b⟩, ⟨⟨haA, hadA⟩, ⟨hbA, hbdA⟩, hab⟩, hEq⟩, hsum⟩
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl⟩
          let p₁ : ℕ × ℕ := (min a (b + d), max a (b + d))
          let p₂ : ℕ × ℕ := (min b (a + d), max b (a + d))
          have hp₁ : p₁ ∈ unorderedSumReps A s := mem_unorderedSumReps_minmax haA hbdA (by omega)
          have hp₂ : p₂ ∈ unorderedSumReps A s := mem_unorderedSumReps_minmax hbA hadA (by omega)
          have hpne : p₁ ≠ p₂ := by
            intro heq
            have h1 : min a (b + d) = min b (a + d) := congrArg Prod.fst heq
            have h2 : max a (b + d) = max b (a + d) := congrArg Prod.snd heq
            omega
          simp only [Finset.mem_coe, target, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rcases hmem_uv p₁ hp₁ with h1u | h1v <;> rcases hmem_uv p₂ hp₂ with h2u | h2v
          · exact absurd (h1u.trans h2u.symm) hpne
          · have h1f : min a (b + d) = u.1 := congrArg Prod.fst h1u
            have h1s : max a (b + d) = u.2 := congrArg Prod.snd h1u
            have h2f : min b (a + d) = v.1 := congrArg Prod.fst h2v
            have h2s : max b (a + d) = v.2 := congrArg Prod.snd h2v
            omega
          · have h1f : min a (b + d) = v.1 := congrArg Prod.fst h1v
            have h1s : max a (b + d) = v.2 := congrArg Prod.snd h1v
            have h2f : min b (a + d) = u.1 := congrArg Prod.fst h2u
            have h2s : max b (a + d) = u.2 := congrArg Prod.snd h2u
            omega
          · exact absurd (h1v.trans h2v.symm) hpne
        · intro x hx y hy hEq
          rcases x with ⟨dx, ax, bx⟩
          rcases y with ⟨dy, ay, by_⟩
          simp only [Finset.mem_coe, Ts, f, Finset.mem_filter] at hx hy
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          have hdeq : dx = dy := by omega
          subst hdeq
          rfl
      exact le_trans hle_target (card_quad_le_four _ _ _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  calc ∑ s ∈ shortSatSums A D, (T.filter (fun x => f x = s)).card
      ≤ ∑ _s ∈ shortSatSums A D, 4 := Finset.sum_le_sum hfib
    _ = 4 * (shortSatSums A D).card := by simp [Finset.sum_const, mul_comm]

/-- **Theorem 16c (Unconditional Linear-Density `S₂` Lower Bound).**
If `A` is `B₂[2]` and satisfies the 4-adic density threshold up to `4^L * D` with
`(3L + 4)(4D + |A|) ≤ (L + 2)² R²`, then `D ≤ 2 * |S₂^{(<D)}(A)|`. -/
theorem linear_density_s2_lb (A : Finset ℕ) {D : ℕ} (hD : 0 < D) (L R : ℕ)
    (hA : IsB22 A)
    (hden : ∀ j ≤ L, 2 ^ j * R ≤ (A.filter (fun a => a < 4 ^ j * D)).card)
    (hthr : (3 * L + 4) * (4 * D + A.card) ≤ (L + 2) ^ 2 * R ^ 2) :
    D ≤ 2 * (shortSatSums A D).card := by
  have hmass := short_diff_mass_lb A hD L R hden
  have h2D : 2 * D ≤ shortDiffMass A D := by
    have hmul : (3 * L + 4) * (4 * D + A.card) ≤ (3 * L + 4) * (2 * shortDiffMass A D + A.card) :=
      le_trans hthr hmass
    have hpos : 0 < 3 * L + 4 := by omega
    have hle := Nat.le_of_mul_le_mul_left hmul hpos
    omega
  have hcs := sum_mul_sq_le_sq_mul_sq_nat (Finset.Ico 1 D) (diffCount A) (fun _ => 1)
  have hones : ∑ _d ∈ Finset.Ico 1 D, (1 : ℕ) ^ 2 = D - 1 := by
    simp [Finset.sum_const, Nat.card_Ico]
  have hsum1 : ∑ d ∈ Finset.Ico 1 D, diffCount A d * 1 = shortDiffMass A D := by
    simp [shortDiffMass]
  have hsumsq : ∑ d ∈ Finset.Ico 1 D, (diffCount A d) ^ 2 ≤
      4 * (shortSatSums A D).card + shortDiffMass A D := by
    have hsplit : ∑ d ∈ Finset.Ico 1 D, (diffCount A d) ^ 2 =
        (∑ d ∈ Finset.Ico 1 D, diffCount A d * (diffCount A d - 1)) + shortDiffMass A D := by
      rw [shortDiffMass, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => sq_eq_mul_pred_add (diffCount A d)
    rw [hsplit]
    exact Nat.add_le_add_right (rect_pairs_short_le_four_mul_shortSatSums A D hA) _
  rw [hones, hsum1] at hcs
  set M₁ := shortDiffMass A D
  set S := (shortSatSums A D).card
  have hMsq : M₁ * M₁ ≤ 4 * S * D + M₁ * D := by
    calc M₁ * M₁ = M₁ ^ 2 := (sq M₁).symm
      _ ≤ (∑ d ∈ Finset.Ico 1 D, (diffCount A d) ^ 2) * (D - 1) := hcs
      _ ≤ (4 * S + M₁) * D := Nat.mul_le_mul hsumsq (Nat.sub_le D 1)
      _ = 4 * S * D + M₁ * D := by ring
  have h1 : 2 * D * D ≤ M₁ * D := Nat.mul_le_mul_right D h2D
  have h2 : 2 * D * M₁ ≤ M₁ * M₁ := Nat.mul_le_mul_right M₁ h2D
  have hcomb : 2 * (D * D) + M₁ * D ≤ 2 * ((2 * S) * D) + M₁ * D := by
    have hL : 2 * (D * D) = 2 * D * D := by ring
    have hR : 2 * ((2 * S) * D) = 4 * S * D := by ring
    have hM : 2 * D * M₁ = M₁ * D + M₁ * D := by ring
    omega
  have hcancel : D * D ≤ (2 * S) * D := by omega
  exact Nat.le_of_mul_le_mul_right hcancel hD

/-! ## Section 2 (Theorem 17): Weighted Multi-Window Product Lock & Sheared Modulus Lock -/

/-- Product window `m₀ * B + H`. -/
def prodWindow (m₀ : ℕ) (B H : Finset ℕ) : Finset ℕ :=
  (B ×ˢ H).image (fun p => m₀ * p.1 + p.2)

private lemma card_prodWindow {m₀ : ℕ} {B H : Finset ℕ} (hH : ∀ h ∈ H, h < m₀) :
    (prodWindow m₀ B H).card = B.card * H.card := by
  rw [prodWindow, Finset.card_image_of_injOn]
  · exact Finset.card_product B H
  · intro p hp q hq hEq
    simp only [Finset.mem_coe, Finset.mem_product] at hp hq
    dsimp only at hEq
    have hu : p.1 = q.1 := by
      by_contra hne
      exact mul_add_ne_of_ne (hH p.2 hp.2) (hH q.2 hq.2) hne hEq
    ext
    · exact hu
    · rw [hu] at hEq; omega

/-- **Theorem 17a (Pairwise Disjointness of Product Difference Rectangles).**
If `W_i = m₀ B_i + H_i` and `W_j = m₀ B_j + H_j` satisfy `CrossB22 W_i W_j` with `H_i < m₀`,
then `(B_i - B_i)⁺ × (H_i - H_i)⁺` and `(B_j - B_j)⁺ × (H_j - H_j)⁺` are disjoint. -/
theorem product_window_diffs_disjoint {m₀ : ℕ} {B₁ H₁ B₂ H₂ : Finset ℕ}
    (hH₁ : ∀ h ∈ H₁, h < m₀)
    (hcross : CrossB22 (prodWindow m₀ B₁ H₁) (prodWindow m₀ B₂ H₂)) :
    Disjoint (posDiffs B₁ ×ˢ posDiffs H₁) (posDiffs B₂ ×ˢ posDiffs H₂) := by
  refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
  simp only [Finset.mem_product, posDiffs, strictPairs, Finset.mem_image, Finset.mem_filter] at hp1 hp2
  rcases hp1 with ⟨⟨⟨u₁, u₂⟩, ⟨⟨hu1, hu2⟩, hult⟩, hdB1⟩, ⟨⟨h₁, h₂⟩, ⟨⟨hh1, hh2⟩, hhlt⟩, hdH1⟩⟩
  rcases hp2 with ⟨⟨⟨v₁, v₂⟩, ⟨⟨hv1, hv2⟩, hvlt⟩, hdB2⟩, ⟨⟨k₁, k₂⟩, ⟨⟨hk1, hk2⟩, hklt⟩, hdH2⟩⟩
  simp only at hult hhlt hvlt hklt hdB1 hdH1 hdB2 hdH2
  let s := m₀ * (u₁ + v₂) + (h₁ + k₂)
  let p1 : ℕ × ℕ := (m₀ * u₁ + h₁, m₀ * v₂ + k₂)
  let p2 : ℕ × ℕ := (m₀ * u₁ + h₂, m₀ * v₂ + k₁)
  let p3 : ℕ × ℕ := (m₀ * u₂ + h₁, m₀ * v₁ + k₂)
  have hmem : ∀ u ∈ B₁, ∀ h ∈ H₁, ∀ v ∈ B₂, ∀ k ∈ H₂,
      m₀ * u + h + (m₀ * v + k) = s →
      (m₀ * u + h, m₀ * v + k) ∈ crossSumReps (prodWindow m₀ B₁ H₁) (prodWindow m₀ B₂ H₂) s := by
    intro u hu h hh v hv k hk hsum
    simp only [crossSumReps, prodWindow, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨(u, h), ⟨hu, hh⟩, rfl⟩, ⟨(v, k), ⟨hv, hk⟩, rfl⟩⟩, hsum⟩
  have hp1_mem : p1 ∈ crossSumReps (prodWindow m₀ B₁ H₁) (prodWindow m₀ B₂ H₂) s :=
    hmem u₁ hu1 h₁ hh1 v₂ hv2 k₂ hk2 (by dsimp [s]; ring)
  have hp2_mem : p2 ∈ crossSumReps (prodWindow m₀ B₁ H₁) (prodWindow m₀ B₂ H₂) s :=
    hmem u₁ hu1 h₂ hh2 v₂ hv2 k₁ hk1 (by
      have hk : h₁ + k₂ = h₂ + k₁ := by omega
      dsimp [s]; rw [hk]; ring)
  have hp3_mem : p3 ∈ crossSumReps (prodWindow m₀ B₁ H₁) (prodWindow m₀ B₂ H₂) s :=
    hmem u₂ hu2 h₁ hh1 v₁ hv1 k₂ hk2 (by
      have huv : u₁ + v₂ = u₂ + v₁ := by omega
      dsimp [s]; rw [huv]; ring)
  have h12 : p1 ≠ p2 := by intro h; have := congrArg Prod.fst h; dsimp [p1, p2] at this; omega
  have h13 : p1 ≠ p3 := by
    intro h
    exact mul_add_ne_of_ne (hH₁ h₁ hh1) (hH₁ h₁ hh1) (by omega) (congrArg Prod.fst h)
  have h23 : p2 ≠ p3 := by
    intro h
    exact mul_add_ne_of_ne (hH₁ h₂ hh2) (hH₁ h₁ hh1) (by omega) (congrArg Prod.fst h)
  have hge3 := card_ge_three_of_distinct hp1_mem hp2_mem hp3_mem h12 h13 h23
  have hle2 := hcross s
  omega

/-- **Theorem 17b (Weighted Multi-Window Product Lock).**
For any `T` Sidon-product windows `W_t = m₀ B_t + H_t` with `B_t ⊆ range M_B`, `H_t ⊆ range H_max`
(`2 * H_max ≤ m₀`) and pairwise `CrossB22 (W_i) (W_j)`:
`∑_{t < T, |B_t| ≥ 2, |H_t| ≥ 2} |W_t|² ≤ 8 * M_B * m₀`. -/
theorem weighted_multi_window_product_lock (m₀ M_B H_max T : ℕ)
    (B H : ℕ → Finset ℕ)
    (hcarry : 2 * H_max ≤ m₀)
    (hB_sub : ∀ t < T, B t ⊆ Finset.range M_B)
    (hH_sub : ∀ t < T, H t ⊆ Finset.range H_max)
    (hB_sid : ∀ t < T, IsSidon (B t))
    (hH_sid : ∀ t < T, IsSidon (H t))
    (hcross : ∀ i < T, ∀ j < T, i ≠ j →
      CrossB22 (prodWindow m₀ (B i) (H i)) (prodWindow m₀ (B j) (H j))) :
    ∑ t ∈ (Finset.range T).filter (fun t => 2 ≤ (B t).card ∧ 2 ≤ (H t).card),
      (prodWindow m₀ (B t) (H t)).card ^ 2 ≤ 8 * M_B * m₀ := by
  let D : ℕ → Finset (ℕ × ℕ) := fun t => posDiffs (B t) ×ˢ posDiffs (H t)
  have hH_lt : ∀ t < T, ∀ h ∈ H t, h < m₀ := by
    intro t ht h hh
    have hlt := Finset.mem_range.mp (hH_sub t ht hh)
    omega
  have hdisj : ((Finset.range T : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    exact product_window_diffs_disjoint (hH_lt i hi) (hcross i hi j hj hij)
  have hsub : (Finset.range T).biUnion D ⊆ Finset.Ico 1 M_B ×ˢ Finset.Ico 1 H_max := by
    intro ⟨p1, p2⟩ hp
    simp only [Finset.mem_biUnion, Finset.mem_range, D, Finset.mem_product, posDiffs,
      strictPairs, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with ⟨t, ht, ⟨⟨u₁, u₂⟩, ⟨⟨hu1, hu2⟩, hult⟩, hdB⟩, ⟨⟨h₁, h₂⟩, ⟨⟨hh1, hh2⟩, hhlt⟩, hdH⟩⟩
    simp only at hult hhlt hdB hdH
    have hu2_lt := Finset.mem_range.mp (hB_sub t ht hu2)
    have hh2_lt := Finset.mem_range.mp (hH_sub t ht hh2)
    simp only [Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hpack : ∑ t ∈ Finset.range T, (posDiffs (B t)).card * (posDiffs (H t)).card ≤
      (M_B - 1) * (H_max - 1) := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_product, Nat.card_Ico, Nat.card_Ico] at hcard
    simpa only [D, Finset.card_product] using hcard
  let good := (Finset.range T).filter (fun t => 2 ≤ (B t).card ∧ 2 ≤ (H t).card)
  have hgood_le : ∑ t ∈ good, (prodWindow m₀ (B t) (H t)).card ^ 2 ≤
      16 * ∑ t ∈ Finset.range T, (posDiffs (B t)).card * (posDiffs (H t)).card := by
    calc ∑ t ∈ good, (prodWindow m₀ (B t) (H t)).card ^ 2
        ≤ ∑ t ∈ good, 16 * ((posDiffs (B t)).card * (posDiffs (H t)).card) := by
            refine Finset.sum_le_sum fun t ht => ?_
            simp only [good, Finset.mem_filter, Finset.mem_range] at ht
            rw [card_prodWindow (hH_lt t ht.1), mul_pow]
            have hb := sq_le_two_mul_mul_pred ht.2.1
            have hh := sq_le_two_mul_mul_pred ht.2.2
            have hdb := two_mul_card_posDiffs_of_sidon (hB_sid t ht.1)
            have hdh := two_mul_card_posDiffs_of_sidon (hH_sid t ht.1)
            calc (B t).card ^ 2 * (H t).card ^ 2
                ≤ (2 * ((B t).card * ((B t).card - 1))) * (2 * ((H t).card * ((H t).card - 1))) :=
                  Nat.mul_le_mul hb hh
              _ = (4 * (posDiffs (B t)).card) * (4 * (posDiffs (H t)).card) := by
                  rw [← hdb, ← hdh]; ring
              _ = 16 * ((posDiffs (B t)).card * (posDiffs (H t)).card) := by ring
      _ = 16 * ∑ t ∈ good, (posDiffs (B t)).card * (posDiffs (H t)).card :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ 16 * ∑ t ∈ Finset.range T, (posDiffs (B t)).card * (posDiffs (H t)).card :=
            Nat.mul_le_mul_left 16
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _)
  calc ∑ t ∈ good, (prodWindow m₀ (B t) (H t)).card ^ 2
      ≤ 16 * ((M_B - 1) * (H_max - 1)) := le_trans hgood_le (Nat.mul_le_mul_left 16 hpack)
    _ = 8 * (M_B - 1) * (2 * (H_max - 1)) := by ring
    _ ≤ 8 * M_B * m₀ := by
        have h1 : 8 * (M_B - 1) ≤ 8 * M_B := Nat.mul_le_mul_left 8 (Nat.sub_le M_B 1)
        have h2 : 2 * (H_max - 1) ≤ m₀ := by omega
        exact Nat.mul_le_mul h1 h2

/-- **Corollary (Smooth & Clumpy Multi-Window Product Kill).**
Combining Theorem 16a and Theorem 17b: any `4^L` non-degenerate Sidon-product windows satisfying
the 4-adic density lower bound `∑_{t < 4^j} |W_t| ≥ 2^j * R` obey
`(L + 2)² * R² ≤ (3L + 4) * (8 * M_B * m₀)`. -/
theorem multi_window_product_density_cap (m₀ M_B H_max L R : ℕ)
    (B H : ℕ → Finset ℕ)
    (hcarry : 2 * H_max ≤ m₀)
    (hB_sub : ∀ t < 4 ^ L, B t ⊆ Finset.range M_B)
    (hH_sub : ∀ t < 4 ^ L, H t ⊆ Finset.range H_max)
    (hB_sid : ∀ t < 4 ^ L, IsSidon (B t))
    (hH_sid : ∀ t < 4 ^ L, IsSidon (H t))
    (hnondeg : ∀ t < 4 ^ L, 2 ≤ (B t).card ∧ 2 ≤ (H t).card)
    (hcross : ∀ i < 4 ^ L, ∀ j < 4 ^ L, i ≠ j →
      CrossB22 (prodWindow m₀ (B i) (H i)) (prodWindow m₀ (B j) (H j)))
    (hden : ∀ j ≤ L, 2 ^ j * R ≤ ∑ t ∈ Finset.range (4 ^ j), (prodWindow m₀ (B t) (H t)).card) :
    (L + 2) ^ 2 * R ^ 2 ≤ (3 * L + 4) * (8 * M_B * m₀) := by
  have hl2 := harmonic_l2_block_lb (fun t => (prodWindow m₀ (B t) (H t)).card) L R hden
  have hlock := weighted_multi_window_product_lock m₀ M_B H_max (4 ^ L) B H
    hcarry hB_sub hH_sub hB_sid hH_sid hcross
  have hfilt : (Finset.range (4 ^ L)).filter (fun t => 2 ≤ (B t).card ∧ 2 ≤ (H t).card) =
      Finset.range (4 ^ L) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    exact hnondeg t
  rw [hfilt] at hlock
  exact le_trans hl2 (Nat.mul_le_mul_left (3 * L + 4) hlock)

/-- **Theorem 17c (Sheared Modulus Lock).**
If `W₁ = m₁ B₀ + H₀` and `W₂ = m₂ B₀ + H₀` with `m₁ < m₂`, Sidon `H₀ ⊆ range H_max`
(`H_max ≤ m₁`), `B₀ ⊆ range M_B`, and `CrossB22 W₁ W₂`, then
`|B₀| * |H₀| * (|H₀| - 1) ≤ 2 * ((m₂ - m₁) * M_B + 2 * H_max)`. -/
theorem sheared_modulus_lock {m₁ m₂ M_B H_max : ℕ} {B₀ H₀ : Finset ℕ}
    (hm : m₁ < m₂) (hHm : H_max ≤ m₁)
    (hB_sub : B₀ ⊆ Finset.range M_B) (hH_sub : H₀ ⊆ Finset.range H_max)
    (hH_sid : IsSidon H₀)
    (hcross : CrossB22 (prodWindow m₁ B₀ H₀) (prodWindow m₂ B₀ H₀)) :
    B₀.card * (H₀.card * (H₀.card - 1)) ≤ 2 * ((m₂ - m₁) * M_B + 2 * H_max) := by
  let S_ord : Finset ℕ := (strictPairs H₀).image (fun p => p.1 + p.2)
  have hS_inj : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (strictPairs H₀ : Set (ℕ × ℕ)) := by
    intro p hp q hq hEq
    simp only [Finset.mem_coe, strictPairs, Finset.mem_filter, Finset.mem_product] at hp hq
    have hp_rep : p ∈ unorderedSumReps H₀ (p.1 + p.2) := by
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
      exact ⟨hp.1, le_of_lt hp.2, trivial⟩
    have hq_rep : q ∈ unorderedSumReps H₀ (p.1 + p.2) := by
      simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product]
      exact ⟨hq.1, le_of_lt hq.2, hEq.symm⟩
    by_contra hne
    have hge2 := card_ge_two_of_distinct hp_rep hq_rep hne
    have hle1 := hH_sid (p.1 + p.2)
    omega
  have hS_card : 2 * S_ord.card = H₀.card * (H₀.card - 1) := by
    rw [Finset.card_image_of_injOn hS_inj]
    exact two_mul_card_strictPairs H₀
  let Δ := m₂ - m₁
  let trans : ℕ → Finset ℕ := fun v => S_ord.image (fun s => Δ * v + s)
  have hdisj : (B₀ : Set ℕ).PairwiseDisjoint trans := by
    intro v₁ hv₁ v₂ hv₂ hne
    simp only [Finset.mem_coe] at hv₁ hv₂
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [trans, S_ord, strictPairs, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hx1 hx2
    rcases hx1 with ⟨_, ⟨⟨h₁, h₁'⟩, ⟨⟨hh1, hh1'⟩, hlt1⟩, rfl⟩, hx1⟩
    rcases hx2 with ⟨_, ⟨⟨h₂, h₂'⟩, ⟨⟨hh2, hh2'⟩, hlt2⟩, rfl⟩, hx2⟩
    simp only at hlt1 hlt2 hx1 hx2
    let S := m₁ * v₂ + m₂ * v₁ + (h₁ + h₁')
    let p1 : ℕ × ℕ := (m₁ * v₂ + h₁, m₂ * v₁ + h₁')
    let p2 : ℕ × ℕ := (m₁ * v₂ + h₁', m₂ * v₁ + h₁)
    let p3 : ℕ × ℕ := (m₁ * v₁ + h₂, m₂ * v₂ + h₂')
    have hmem : ∀ u ∈ B₀, ∀ h ∈ H₀, ∀ v ∈ B₀, ∀ k ∈ H₀,
        m₁ * u + h + (m₂ * v + k) = S →
        (m₁ * u + h, m₂ * v + k) ∈ crossSumReps (prodWindow m₁ B₀ H₀) (prodWindow m₂ B₀ H₀) S := by
      intro u hu h hh v hv k hk hsum
      simp only [crossSumReps, prodWindow, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      exact ⟨⟨⟨(u, h), ⟨hu, hh⟩, rfl⟩, ⟨(v, k), ⟨hv, hk⟩, rfl⟩⟩, hsum⟩
    have hp1 : p1 ∈ crossSumReps (prodWindow m₁ B₀ H₀) (prodWindow m₂ B₀ H₀) S :=
      hmem v₂ hv₂ h₁ hh1 v₁ hv₁ h₁' hh1' (by dsimp [S]; ring)
    have hp2 : p2 ∈ crossSumReps (prodWindow m₁ B₀ H₀) (prodWindow m₂ B₀ H₀) S :=
      hmem v₂ hv₂ h₁' hh1' v₁ hv₁ h₁ hh1 (by dsimp [S]; ring)
    have hp3 : p3 ∈ crossSumReps (prodWindow m₁ B₀ H₀) (prodWindow m₂ B₀ H₀) S :=
      hmem v₁ hv₁ h₂ hh2 v₂ hv₂ h₂' hh2' (by
        have hm2 : m₂ = m₁ + Δ := by dsimp [Δ]; omega
        have heq : Δ * v₁ + (h₁ + h₁') = Δ * v₂ + (h₂ + h₂') := hx1.trans hx2.symm
        dsimp [S]
        rw [hm2]
        have hL : m₁ * v₁ + h₂ + ((m₁ + Δ) * v₂ + h₂') =
            m₁ * (v₁ + v₂) + (Δ * v₂ + (h₂ + h₂')) := by ring
        have hR : m₁ * v₂ + (m₁ + Δ) * v₁ + (h₁ + h₁') =
            m₁ * (v₁ + v₂) + (Δ * v₁ + (h₁ + h₁')) := by ring
        rw [hL, hR, heq])
    have hh1_lt : h₁ < m₁ := lt_of_lt_of_le (Finset.mem_range.mp (hH_sub hh1)) hHm
    have hh1'_lt : h₁' < m₁ := lt_of_lt_of_le (Finset.mem_range.mp (hH_sub hh1')) hHm
    have hh2_lt : h₂ < m₁ := lt_of_lt_of_le (Finset.mem_range.mp (hH_sub hh2)) hHm
    have h12 : p1 ≠ p2 := by intro h; have := congrArg Prod.fst h; dsimp [p1, p2] at this; omega
    have h13 : p1 ≠ p3 := by
      intro h
      exact mul_add_ne_of_ne hh1_lt hh2_lt hne.symm (congrArg Prod.fst h)
    have h23 : p2 ≠ p3 := by
      intro h
      exact mul_add_ne_of_ne hh1'_lt hh2_lt hne.symm (congrArg Prod.fst h)
    have hge3 := card_ge_three_of_distinct hp1 hp2 hp3 h12 h13 h23
    have hle2 := hcross S
    omega
  have hsub : B₀.biUnion trans ⊆ Finset.range (Δ * M_B + 2 * H_max) := by
    intro x hx
    simp only [Finset.mem_biUnion, trans, S_ord, strictPairs, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product] at hx
    rcases hx with ⟨v, hv, _, ⟨⟨h₁, h₂⟩, ⟨⟨hh1, hh2⟩, _⟩, rfl⟩, rfl⟩
    have hv_lt := Finset.mem_range.mp (hB_sub hv)
    have hh1_lt := Finset.mem_range.mp (hH_sub hh1)
    have hh2_lt := Finset.mem_range.mp (hH_sub hh2)
    simp only [Finset.mem_range]
    have hdv : Δ * v ≤ Δ * M_B := Nat.mul_le_mul_left Δ (Nat.le_of_lt hv_lt)
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_range] at hcard
  have htr_card : ∀ v ∈ B₀, (trans v).card = S_ord.card := fun v _ =>
    Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hsum : ∑ v ∈ B₀, (trans v).card = B₀.card * S_ord.card := by
    rw [Finset.sum_congr rfl htr_card]
    simp [Finset.sum_const]
  rw [hsum] at hcard
  calc B₀.card * (H₀.card * (H₀.card - 1))
      = B₀.card * (2 * S_ord.card) := by rw [← hS_card]
    _ = 2 * (B₀.card * S_ord.card) := by ring
    _ ≤ 2 * (Δ * M_B + 2 * H_max) := Nat.mul_le_mul_left 2 hcard

/-! ## Section 3 (Theorem 18): Multi-Window Cherry-Involution & Box-Disjointness Lock -/

/-- Forward cherry shapes `C⁺(W) = {(d₁, d₂) | 0 < d₁ < d₂ ∧ ∃ x ∈ W, x+d₁ ∈ W ∧ x+d₂ ∈ W}`. -/
def cherryShapes (W : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((W ×ˢ W ×ˢ W).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)).image
    (fun t => (t.2.1 - t.1, t.2.2 - t.1))

/-- Involution `τ(d₁, d₂) = (d₂ - d₁, d₂)` swapping forward and backward cherries. -/
def cherryInvolution (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2 - p.1, p.2)

/-- 4-point box shapes `B(W) = {(d₁, d₁+d₂) | 0 < d₁ < d₂ ∧ ∃ x, {x, x+d₁, x+d₂, x+d₁+d₂} ⊆ W}`. -/
def boxShapes (W : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((W ×ˢ W ×ˢ W ×ˢ W).filter (fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.1 + t.2.2.2 = t.2.1 + t.2.2.1)).image
    (fun t => (t.2.1 - t.1, t.2.2.2 - t.1))

/-- **Theorem 18a (Multi-Window Cherry-Involution Lock).**
For arbitrary sets `W₁, W₂ ⊆ ℕ` satisfying `CrossB22 W₁ W₂`, `C⁺(W₁)` and `τ(C⁺(W₂))` are disjoint. -/
theorem multi_window_cherry_involution_disjoint {W₁ W₂ : Finset ℕ} (hcross : CrossB22 W₁ W₂) :
    Disjoint (cherryShapes W₁) ((cherryShapes W₂).image cherryInvolution) := by
  refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
  simp only [cherryShapes, cherryInvolution, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product] at hp1 hp2
  rcases hp1 with ⟨⟨x₁, x₂, x₃⟩, ⟨⟨hx1, hx2, hx3⟩, hx12, hx23⟩, hp1⟩
  rcases hp2 with ⟨_, ⟨⟨y₁, y₂, y₃⟩, ⟨⟨hy1, hy2, hy3⟩, hy12, hy23⟩, rfl⟩, hp2⟩
  simp only at hx12 hx23 hy12 hy23 hp1 hp2
  have hd1 : x₂ - x₁ = (y₃ - y₁) - (y₂ - y₁) := by
    have := congrArg Prod.fst (hp1.trans hp2.symm)
    simpa using this
  have hd2 : x₃ - x₁ = y₃ - y₁ := by
    have := congrArg Prod.snd (hp1.trans hp2.symm)
    simpa using this
  let s := x₁ + y₃
  have h1 : (x₁, y₃) ∈ crossSumReps W₁ W₂ s := by
    simp [crossSumReps, hx1, hy3, s]
  have h2 : (x₂, y₂) ∈ crossSumReps W₁ W₂ s := by
    simp only [crossSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx2, hy2⟩, by dsimp [s]; omega⟩
  have h3 : (x₃, y₁) ∈ crossSumReps W₁ W₂ s := by
    simp only [crossSumReps, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx3, hy1⟩, by dsimp [s]; omega⟩
  have h12 : (x₁, y₃) ≠ (x₂, y₂) := by intro h; have := congrArg Prod.fst h; omega
  have h13 : (x₁, y₃) ≠ (x₃, y₁) := by intro h; have := congrArg Prod.fst h; omega
  have h23 : (x₂, y₂) ≠ (x₃, y₁) := by intro h; have := congrArg Prod.fst h; omega
  have hge3 := card_ge_three_of_distinct h1 h2 h3 h12 h13 h23
  have hle2 := hcross s
  omega

private lemma boxShapes_subset_cherryShapes (W : Finset ℕ) :
    boxShapes W ⊆ cherryShapes W := by
  intro p hp
  simp only [boxShapes, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hp
  rcases hp with ⟨⟨x, b₁, b₂, b₃⟩, ⟨⟨hx, hb1, _, hb3⟩, h1, h2, hbox⟩, rfl⟩
  simp only at h1 h2 hbox hb3
  simp only [cherryShapes, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact ⟨(x, b₁, b₃), ⟨⟨hx, hb1, hb3⟩, h1, by dsimp; omega⟩, rfl⟩

private lemma boxShapes_subset_involution_cherryShapes (W : Finset ℕ) :
    boxShapes W ⊆ (cherryShapes W).image cherryInvolution := by
  intro p hp
  simp only [boxShapes, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hp
  rcases hp with ⟨⟨x, b₁, b₂, b₃⟩, ⟨⟨hx, _, hb2, hb3⟩, h1, h2, hbox⟩, rfl⟩
  simp only at h1 h2 hbox
  simp only [Finset.mem_image, cherryShapes, cherryInvolution, Finset.mem_filter,
    Finset.mem_product]
  refine ⟨(b₂ - x, b₃ - x), ⟨(x, b₂, b₃), ⟨⟨hx, hb2, hb3⟩, by dsimp; omega, by dsimp; omega⟩, rfl⟩, ?_⟩
  exact Prod.ext (by dsimp; omega) rfl

/-- **Theorem 18b (Multi-Window Box-Disjointness Lock).**
Any two windows `W₁, W₂` with `CrossB22 W₁ W₂` have disjoint 4-point box-shape sets. -/
theorem multi_window_box_shapes_disjoint {W₁ W₂ : Finset ℕ} (hcross : CrossB22 W₁ W₂) :
    Disjoint (boxShapes W₁) (boxShapes W₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 =>
    Finset.disjoint_left.mp (multi_window_cherry_involution_disjoint hcross)
      (boxShapes_subset_cherryShapes W₁ h1)
      (boxShapes_subset_involution_cherryShapes W₂ h2)

/-- **Theorem 18c (Global Box-Shape Packing Cap).**
For any `T` windows `W_t ⊆ range m` with pairwise `CrossB22 (W_i) (W_j)`:
`2 * ∑_{t < T} |B(W_t)| ≤ (m - 1) * (m - 2)`. -/
theorem multi_window_box_shapes_card_bound (m T : ℕ) (W : ℕ → Finset ℕ)
    (hsub : ∀ t < T, W t ⊆ Finset.range m)
    (hcross : ∀ i < T, ∀ j < T, i ≠ j → CrossB22 (W i) (W j)) :
    2 * ∑ t ∈ Finset.range T, (boxShapes (W t)).card ≤ (m - 1) * (m - 2) := by
  have hdisj : ((Finset.range T : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun t => boxShapes (W t)) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    exact multi_window_box_shapes_disjoint (hcross i hi j hj hij)
  have hpack : (Finset.range T).biUnion (fun t => boxShapes (W t)) ⊆ strictPairs (Finset.Ico 1 m) := by
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_range, boxShapes, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨t, ht, ⟨x, b₁, b₂, b₃⟩, ⟨⟨_, _, _, hb3⟩, h1, h2, hbox⟩, rfl⟩
    simp only at h1 h2 hbox
    have hb3_lt : b₃ < m := by simpa using Finset.mem_range.mp (hsub t ht hb3)
    simp only [strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  have hle := Finset.card_le_card hpack
  rw [Finset.card_biUnion hdisj] at hle
  have hsp := two_mul_card_strictPairs (Finset.Ico 1 m)
  rw [Nat.card_Ico] at hsp
  have hsub2 : m - 1 - 1 = m - 2 := by omega
  rw [hsub2] at hsp
  calc 2 * ∑ t ∈ Finset.range T, (boxShapes (W t)).card
      ≤ 2 * (strictPairs (Finset.Ico 1 m)).card := Nat.mul_le_mul_left 2 hle
    _ = (m - 1) * (m - 2) := hsp

/-! ## Section 4 (Theorem 19): Sidon-in-Product Almost-Injectivity & Collapse -/

/-- Quotient fiber `{w / m₀ | w ∈ W, w % m₀ = r}` in residue class `r mod m₀`. -/
def quotFiber (W : Finset ℕ) (m₀ r : ℕ) : Finset ℕ :=
  (W.filter (fun w => w % m₀ = r)).image (· / m₀)

/-- Residue projection `{w % m₀ | w ∈ W}`. -/
def resProj (W : Finset ℕ) (m₀ : ℕ) : Finset ℕ :=
  W.image (· % m₀)

private lemma quotFiber_card_eq_filter_card (W : Finset ℕ) (m₀ r : ℕ) :
    (quotFiber W m₀ r).card = (W.filter (fun w => w % m₀ = r)).card := by
  rw [quotFiber, Finset.card_image_of_injOn]
  intro w₁ hw₁ w₂ hw₂ hEq
  simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
  have h1 := Nat.div_add_mod w₁ m₀
  have h2 := Nat.div_add_mod w₂ m₀
  dsimp only at hEq
  rw [hw₁.2] at h1
  rw [hw₂.2] at h2
  rw [hEq] at h1
  omega

private lemma card_eq_sum_quotFiber (W : Finset ℕ) (m₀ : ℕ) :
    W.card = ∑ r ∈ resProj W m₀, (quotFiber W m₀ r).card := by
  have hmaps : ∀ w ∈ W, w % m₀ ∈ resProj W m₀ := fun w hw => Finset.mem_image_of_mem _ hw
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun r _ => (quotFiber_card_eq_filter_card W m₀ r).symm

private lemma quotFiber_sidon {W : Finset ℕ} {m₀ r : ℕ} (hm₀ : 0 < m₀) (hW : IsSidon W) :
    IsSidon (quotFiber W m₀ r) := by
  intro s
  have hinj : (unorderedSumReps (quotFiber W m₀ r) s).card ≤
      (unorderedSumReps W (m₀ * s + 2 * r)).card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (m₀ * p.1 + r, m₀ * p.2 + r)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, unorderedSumReps, quotFiber, Finset.mem_filter,
        Finset.mem_product, Finset.mem_image] at hp
      rcases hp with ⟨⟨⟨w₁, ⟨hw1, hr1⟩, hq1⟩, ⟨w₂, ⟨hw2, hr2⟩, hq2⟩⟩, hle, hsum⟩
      have hw1_eq : m₀ * p.1 + r = w₁ := by
        rw [← hq1, ← hr1]; exact Nat.div_add_mod w₁ m₀
      have hw2_eq : m₀ * p.2 + r = w₂ := by
        rw [← hq2, ← hr2]; exact Nat.div_add_mod w₂ m₀
      simp only [Finset.mem_coe, unorderedSumReps, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨by rw [hw1_eq]; exact hw1, by rw [hw2_eq]; exact hw2⟩, ?_, ?_⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left m₀ hle) r
      · calc m₀ * p.1 + r + (m₀ * p.2 + r) = m₀ * (p.1 + p.2) + 2 * r := by ring
          _ = m₀ * s + 2 * r := by rw [hsum]
    · intro p _ q _ hEq
      simp only [Prod.mk.injEq] at hEq
      have h1 : m₀ * p.1 = m₀ * q.1 := by omega
      have h2 : m₀ * p.2 = m₀ * q.2 := by omega
      ext
      · exact Nat.eq_of_mul_eq_mul_left hm₀ h1
      · exact Nat.eq_of_mul_eq_mul_left hm₀ h2
  exact le_trans hinj (hW (m₀ * s + 2 * r))

private lemma sum_quotFiber_pairs_le {W : Finset ℕ} {m₀ M_B : ℕ}
    (hm₀ : 0 < m₀) (hW_sub : W ⊆ Finset.range (m₀ * M_B)) (hW : IsSidon W) :
    ∑ r ∈ resProj W m₀, (quotFiber W m₀ r).card * ((quotFiber W m₀ r).card - 1) ≤
      2 * (M_B - 1) := by
  let D : ℕ → Finset ℕ := fun r => posDiffs (quotFiber W m₀ r)
  have hdisj : (resProj W m₀ : Set ℕ).PairwiseDisjoint D := by
    intro r₁ hr₁ r₂ hr₂ hne
    simp only [Finset.mem_coe, resProj, Finset.mem_image] at hr₁ hr₂
    rcases hr₁ with ⟨w₁0, _, rfl⟩
    rcases hr₂ with ⟨w₂0, _, rfl⟩
    have hr1_lt : w₁0 % m₀ < m₀ := Nat.mod_lt w₁0 hm₀
    refine Finset.disjoint_left.mpr fun d hd1 hd2 => ?_
    simp only [D, posDiffs, strictPairs, quotFiber, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hd1 hd2
    rcases hd1 with ⟨⟨q₁, q₂⟩, ⟨⟨⟨a₁, ⟨ha1, hra1⟩, hqa1⟩, ⟨a₂, ⟨ha2, hra2⟩, hqa2⟩⟩, hqlt⟩, hdq⟩
    rcases hd2 with ⟨⟨p₁, p₂⟩, ⟨⟨⟨b₁, ⟨hb1, hrb1⟩, hqb1⟩, ⟨b₂, ⟨hb2, hrb2⟩, hqb2⟩⟩, hplt⟩, hdp⟩
    simp only at hqlt hdq hplt hdp hqa1 hqa2 hqb1 hqb2
    have ha1_eq : m₀ * q₁ + w₁0 % m₀ = a₁ := by rw [← hqa1, ← hra1]; exact Nat.div_add_mod a₁ m₀
    have ha2_eq : m₀ * q₂ + w₁0 % m₀ = a₂ := by rw [← hqa2, ← hra2]; exact Nat.div_add_mod a₂ m₀
    have hb1_eq : m₀ * p₁ + w₂0 % m₀ = b₁ := by rw [← hqb1, ← hrb1]; exact Nat.div_add_mod b₁ m₀
    have hb2_eq : m₀ * p₂ + w₂0 % m₀ = b₂ := by rw [← hqb2, ← hrb2]; exact Nat.div_add_mod b₂ m₀
    have hsum : a₁ + b₂ = a₂ + b₁ := by
      have hq : q₁ + p₂ = q₂ + p₁ := by omega
      rw [← ha1_eq, ← ha2_eq, ← hb1_eq, ← hb2_eq]
      calc m₀ * q₁ + w₁0 % m₀ + (m₀ * p₂ + w₂0 % m₀)
          = m₀ * (q₁ + p₂) + (w₁0 % m₀ + w₂0 % m₀) := by ring
        _ = m₀ * (q₂ + p₁) + (w₁0 % m₀ + w₂0 % m₀) := by rw [hq]
        _ = m₀ * q₂ + w₁0 % m₀ + (m₀ * p₁ + w₂0 % m₀) := by ring
    let s := a₁ + b₂
    let u₁ : ℕ × ℕ := (min a₁ b₂, max a₁ b₂)
    let u₂ : ℕ × ℕ := (min a₂ b₁, max a₂ b₁)
    have hu1 : u₁ ∈ unorderedSumReps W s := mem_unorderedSumReps_minmax ha1 hb2 rfl
    have hu2 : u₂ ∈ unorderedSumReps W s := mem_unorderedSumReps_minmax ha2 hb1 (by dsimp [s]; omega)
    have hdiff : u₁ ≠ u₂ := by
      intro heq
      have h1 : min a₁ b₂ = min a₂ b₁ := congrArg Prod.fst heq
      have h2 : max a₁ b₂ = max a₂ b₁ := congrArg Prod.snd heq
      have ha_ne : a₁ ≠ a₂ := by
        rw [← ha1_eq, ← ha2_eq]
        exact mul_add_ne_of_ne hr1_lt hr1_lt (by omega)
      have hab_ne : a₁ ≠ b₁ := by
        intro hab
        apply hne
        rw [← hra1, ← hrb1, hab]
      omega
    have hge2 := card_ge_two_of_distinct hu1 hu2 hdiff
    have hle1 := hW s
    omega
  have hsub : (resProj W m₀).biUnion D ⊆ Finset.Ico 1 M_B := by
    intro d hd
    simp only [Finset.mem_biUnion, D, posDiffs, strictPairs, quotFiber, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product] at hd
    rcases hd with ⟨r, _, ⟨q₁, q₂⟩, ⟨⟨_, ⟨w₂, ⟨hw2, _⟩, hq2⟩⟩, hlt⟩, rfl⟩
    simp only at hlt hq2
    have hw2_lt : w₂ < M_B * m₀ := by
      rw [mul_comm]
      exact Finset.mem_range.mp (hW_sub hw2)
    have hq2_lt : q₂ < M_B := by
      rw [← hq2]
      exact (Nat.div_lt_iff_lt_mul hm₀).mpr hw2_lt
    simp only [Finset.mem_Ico]
    exact ⟨by omega, by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Nat.card_Ico] at hcard
  have hsum : ∑ r ∈ resProj W m₀, (quotFiber W m₀ r).card * ((quotFiber W m₀ r).card - 1) =
      2 * ∑ r ∈ resProj W m₀, (D r).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (two_mul_card_posDiffs_of_sidon (quotFiber_sidon hm₀ hW)).symm
  rw [hsum]
  exact Nat.mul_le_mul_left 2 hcard

/-- **Theorem 19a (Sidon-in-Product Almost-Injectivity).**
Every Sidon set `W ⊆ [0, m₀ * M_B)` maps almost injectively modulo `m₀`:
`|W| ≤ |resProj W m₀| + (M_B - 1)`. -/
theorem sidon_product_almost_injective {W : Finset ℕ} {m₀ M_B : ℕ}
    (hm₀ : 0 < m₀) (hW_sub : W ⊆ Finset.range (m₀ * M_B)) (hW : IsSidon W) :
    W.card ≤ (resProj W m₀).card + (M_B - 1) := by
  have hpairs := sum_quotFiber_pairs_le hm₀ hW_sub hW
  have h2le : ∑ r ∈ resProj W m₀, 2 * ((quotFiber W m₀ r).card - 1) ≤
      ∑ r ∈ resProj W m₀, (quotFiber W m₀ r).card * ((quotFiber W m₀ r).card - 1) := by
    refine Finset.sum_le_sum fun r _ => ?_
    cases h : (quotFiber W m₀ r).card with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ j =>
        have : 2 ≤ j + 2 := by omega
        exact Nat.mul_le_mul_right _ this
  have hsum_sub : (∑ r ∈ resProj W m₀, ((quotFiber W m₀ r).card - 1)) + (resProj W m₀).card =
      W.card := by
    rw [card_eq_sum_quotFiber W m₀]
    have hones : (resProj W m₀).card = ∑ _r ∈ resProj W m₀, 1 := by
      simp [Finset.sum_const]
    rw [hones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [resProj, Finset.mem_image] at hr
    rcases hr with ⟨w, hw, rfl⟩
    have hpos : 1 ≤ (quotFiber W m₀ (w % m₀)).card := by
      rw [quotFiber_card_eq_filter_card]
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    omega
  rw [← Finset.mul_sum] at h2le
  have hle_diff : ∑ r ∈ resProj W m₀, ((quotFiber W m₀ r).card - 1) ≤ M_B - 1 := by omega
  omega

/-- **Theorem 19b (Sidon-in-Product Collapse).**
If a Sidon set `W ⊆ [0, m₀ * M_B)` hits `K = |resProj W m₀|` residues mod `m₀`, then
`(|W| - K)² ≤ 2 * K * (M_B - 1)`. -/
theorem sidon_product_collapse {W : Finset ℕ} {m₀ M_B : ℕ}
    (hm₀ : 0 < m₀) (hW_sub : W ⊆ Finset.range (m₀ * M_B)) (hW : IsSidon W) :
    (W.card - (resProj W m₀).card) ^ 2 ≤ 2 * (resProj W m₀).card * (M_B - 1) := by
  have hsum_sub : ∑ r ∈ resProj W m₀, ((quotFiber W m₀ r).card - 1) =
      W.card - (resProj W m₀).card := by
    have hones : (resProj W m₀).card = ∑ _r ∈ resProj W m₀, 1 := by
      simp [Finset.sum_const]
    have hadd : (∑ r ∈ resProj W m₀, ((quotFiber W m₀ r).card - 1)) + (resProj W m₀).card =
        W.card := by
      rw [card_eq_sum_quotFiber W m₀, hones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [resProj, Finset.mem_image] at hr
      rcases hr with ⟨w, hw, rfl⟩
      have hpos : 1 ≤ (quotFiber W m₀ (w % m₀)).card := by
        rw [quotFiber_card_eq_filter_card]
        exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
      omega
    omega
  have hcs := sum_mul_sq_le_sq_mul_sq_nat (resProj W m₀)
    (fun r => (quotFiber W m₀ r).card - 1) (fun _ => 1)
  have h1 : ∑ r ∈ resProj W m₀, ((quotFiber W m₀ r).card - 1) * 1 =
      W.card - (resProj W m₀).card := by
    simpa using hsum_sub
  have hones : ∑ _r ∈ resProj W m₀, (1 : ℕ) ^ 2 = (resProj W m₀).card := by
    simp [Finset.sum_const]
  have hsq_le : ∑ r ∈ resProj W m₀, ((quotFiber W m₀ r).card - 1) ^ 2 ≤ 2 * (M_B - 1) := by
    have hstep : ∑ r ∈ resProj W m₀, ((quotFiber W m₀ r).card - 1) ^ 2 ≤
        ∑ r ∈ resProj W m₀, (quotFiber W m₀ r).card * ((quotFiber W m₀ r).card - 1) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    exact le_trans hstep (sum_quotFiber_pairs_le hm₀ hW_sub hW)
  rw [h1, hones] at hcs
  calc (W.card - (resProj W m₀).card) ^ 2
      ≤ (∑ r ∈ resProj W m₀, ((quotFiber W m₀ r).card - 1) ^ 2) * (resProj W m₀).card := hcs
    _ ≤ (2 * (M_B - 1)) * (resProj W m₀).card := Nat.mul_le_mul_right _ hsq_le
    _ = 2 * (resProj W m₀).card * (M_B - 1) := by ring


/-! ### Bounded-Jitter Multi-Window Lock (Translation-Invariant Sumset Windows) -/

def sumsetWindow (X H : Finset ℕ) : Finset ℕ :=
  (X ×ˢ H).image (fun p => p.1 + p.2)

def jitterBase (m₀ : ℕ) (B : Finset ℕ) (τ : ℕ → ℕ) : Finset ℕ :=
  B.image (fun b => m₀ * b + τ b)

def jitterProdWindow (m₀ : ℕ) (B H : Finset ℕ) (τ : ℕ → ℕ) : Finset ℕ :=
  sumsetWindow (jitterBase m₀ B τ) H

/-- A bounded jitter changes a positive base difference by at most J - 1. -/
private lemma jittered_diff_bounds {m J b₁ b₂ t₁ t₂ : ℕ}
    (hJ : 0 < J) (hJ2 : 2 * J ≤ m) (ht₁ : t₁ < J) (ht₂ : t₂ < J)
    (hb : b₁ < b₂) :
    m * (b₂ - b₁) + 1 - J ≤ (m * b₂ + t₂) - (m * b₁ + t₁) ∧
      (m * b₂ + t₂) - (m * b₁ + t₁) < m * (b₂ - b₁) + J := by
  have hgap : 1 ≤ b₂ - b₁ := by omega
  have hm : J ≤ m := by omega
  have hlebase : m * b₁ ≤ m * b₂ :=
    Nat.mul_le_mul_left m (Nat.le_of_lt hb)
  have hmul : m * b₂ = m * b₁ + m * (b₂ - b₁) := by
    have h := (Nat.mul_sub_left_distrib m b₂ b₁).symm
    omega
  have hmgap : m ≤ m * (b₂ - b₁) := by
    simpa using Nat.mul_le_mul_left m hgap
  have hle : m * b₁ + t₁ ≤ m * b₂ + t₂ := by
    rw [hmul]
    omega
  have hcancel := Nat.sub_add_cancel hle
  rw [hmul] at hcancel
  omega

/-- The jitter map is strictly increasing when the perturbation is smaller
than the block scale. -/
private lemma jitter_map_strict_mono {m J : ℕ} {B : Finset ℕ} {τ : ℕ → ℕ}
    (hJ2 : 2 * J ≤ m) (hτ : ∀ b ∈ B, τ b < J) :
    ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ →
      m * b₁ + τ b₁ < m * b₂ + τ b₂ := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have ht₁ := hτ b₁ hb₁
  have ht₂ := hτ b₂ hb₂
  have hJle : J ≤ m := by omega
  calc
    m * b₁ + τ b₁ < m * b₁ + J := Nat.add_lt_add_left ht₁ _
    _ ≤ m * b₁ + m := Nat.add_le_add_left hJle _
    _ = m * (b₁ + 1) := by rw [Nat.mul_succ]
    _ ≤ m * b₂ := Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr hlt)
    _ ≤ m * b₂ + τ b₂ := Nat.le_add_right _ _

/-- Distinct points of a jittered block are separated by D when J+D
fits inside one base block. -/
private lemma jitterBase_separated {m J D : ℕ} {B : Finset ℕ}
    {τ : ℕ → ℕ} (hJ : 0 < J) (hJ2 : 2 * J ≤ m)
    (hcarry : J + D ≤ m) (hτ : ∀ b ∈ B, τ b < J) :
    ∀ x₁ ∈ jitterBase m B τ, ∀ x₂ ∈ jitterBase m B τ,
      x₁ < x₂ → D ≤ x₂ - x₁ := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rcases Finset.mem_image.mp hx₁ with ⟨b₁, hb₁, heq₁⟩
  rcases Finset.mem_image.mp hx₂ with ⟨b₂, hb₂, heq₂⟩
  have hb_lt : b₁ < b₂ := by
    by_contra hnot
    have hle : b₂ ≤ b₁ := Nat.le_of_not_lt hnot
    rcases eq_or_lt_of_le hle with heq | hgt
    · subst b₂
      rw [← heq₁, ← heq₂] at hlt
      exact (Nat.lt_irrefl _ hlt)
    · have hmono := jitter_map_strict_mono hJ2 hτ b₂ hb₂ b₁ hb₁ hgt
      rw [← heq₁, ← heq₂] at hlt
      omega
  have hbounds := jittered_diff_bounds hJ hJ2 (hτ b₁ hb₁) (hτ b₂ hb₂) hb_lt
  have hmgap : m ≤ m * (b₂ - b₁) := by
    simpa using Nat.mul_le_mul_left m (show 1 ≤ b₂ - b₁ by omega)
  rw [← heq₁, ← heq₂]
  omega


theorem sumset_window_diffs_disjoint {D : ℕ} {X₁ H₁ X₂ H₂ : Finset ℕ}
    (hH₁ : ∀ h ∈ H₁, h < D)
    (hsep : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, x₁ < x₂ → D ≤ x₂ - x₁)
    (hcross : CrossB22 (sumsetWindow X₁ H₁) (sumsetWindow X₂ H₂)) :
    Disjoint (posDiffs X₁ ×ˢ posDiffs H₁) (posDiffs X₂ ×ˢ posDiffs H₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases p with ⟨Δ, d⟩
  rw [Finset.mem_product] at hp₁ hp₂
  rcases Finset.mem_image.mp hp₁.1 with ⟨⟨x₁, x₁'⟩, hx₁p, hΔ₁⟩
  rcases Finset.mem_image.mp hp₁.2 with ⟨⟨h₁, h₁'⟩, hh₁p, hd₁⟩
  rcases Finset.mem_image.mp hp₂.1 with ⟨⟨x₂, x₂'⟩, hx₂p, hΔ₂⟩
  rcases Finset.mem_image.mp hp₂.2 with ⟨⟨h₂, h₂'⟩, hh₂p, hd₂⟩
  simp only [strictPairs, Finset.mem_filter, Finset.mem_product] at hx₁p hh₁p hx₂p hh₂p
  rcases hx₁p with ⟨⟨hx₁, hx₁'⟩, hx₁_lt⟩
  rcases hh₁p with ⟨⟨hh₁, hh₁'⟩, hh₁_lt⟩
  rcases hx₂p with ⟨⟨hx₂, hx₂'⟩, hx₂_lt⟩
  rcases hh₂p with ⟨⟨hh₂, hh₂'⟩, hh₂_lt⟩
  have hD_sep : D ≤ x₁' - x₁ := hsep x₁ hx₁ x₁' hx₁' hx₁_lt
  have hh₁'_lt : h₁' < D := hH₁ h₁' hh₁'
  let s : ℕ := (x₁ + h₁) + (x₂' + h₂')
  let q₁ : ℕ × ℕ := (x₁ + h₁, x₂' + h₂')
  let q₂ : ℕ × ℕ := (x₁ + h₁', x₂' + h₂)
  let q₃ : ℕ × ℕ := (x₁' + h₁, x₂ + h₂')
  have hmem₁ : q₁ ∈ crossSumReps (sumsetWindow X₁ H₁) (sumsetWindow X₂ H₂) s := by
    simp only [crossSumReps, sumsetWindow, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    refine ⟨⟨⟨(x₁, h₁), ⟨hx₁, hh₁⟩, rfl⟩, ⟨(x₂', h₂'), ⟨hx₂', hh₂'⟩, rfl⟩⟩, rfl⟩
  have hmem₂ : q₂ ∈ crossSumReps (sumsetWindow X₁ H₁) (sumsetWindow X₂ H₂) s := by
    simp only [crossSumReps, sumsetWindow, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    refine ⟨⟨⟨(x₁, h₁'), ⟨hx₁, hh₁'⟩, rfl⟩, ⟨(x₂', h₂), ⟨hx₂', hh₂⟩, rfl⟩⟩, ?_⟩
    dsimp [q₂, s]; omega
  have hmem₃ : q₃ ∈ crossSumReps (sumsetWindow X₁ H₁) (sumsetWindow X₂ H₂) s := by
    simp only [crossSumReps, sumsetWindow, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    refine ⟨⟨⟨(x₁', h₁), ⟨hx₁', hh₁⟩, rfl⟩, ⟨(x₂, h₂'), ⟨hx₂, hh₂'⟩, rfl⟩⟩, ?_⟩
    dsimp [q₃, s]; omega
  have hq12 : q₁ ≠ q₂ := by intro h; have := congrArg Prod.fst h; dsimp [q₁, q₂] at this; omega
  have hq13 : q₁ ≠ q₃ := by intro h; have := congrArg Prod.fst h; dsimp [q₁, q₃] at this; omega
  have hq23 : q₂ ≠ q₃ := by intro h; have := congrArg Prod.fst h; dsimp [q₂, q₃] at this; omega
  have hsub : ({q₁, q₂, q₃} : Finset (ℕ × ℕ)) ⊆ crossSumReps (sumsetWindow X₁ H₁) (sumsetWindow X₂ H₂) s := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption
  have hcard3 : ({q₁, q₂, q₃} : Finset (ℕ × ℕ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hq23]
    · simp [hq12, hq13]
  have hle := (Finset.card_le_card hsub).trans (hcross s); omega

private lemma strictPairs_card_two_mul (S : Finset ℕ) : 2 * (strictPairs S).card = S.card * (S.card - 1) := by
  have hdisj : Disjoint (strictPairs S) ((strictPairs S).image Prod.swap) := by
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp₁ hp₂
    rcases hp₂ with ⟨q, ⟨_, hq_lt⟩, rfl⟩; exact Nat.lt_asymm hp₁.2 hq_lt
  have hunion : strictPairs S ∪ (strictPairs S).image Prod.swap = S.offDiag := by
    ext ⟨a, b⟩; simp only [Finset.mem_union, strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_offDiag, Prod.swap, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨c, d⟩, ⟨⟨hc, hd⟩, hlt⟩, rfl, rfl⟩)
      · exact ⟨ha, hb, ne_of_lt hlt⟩
      · exact ⟨hd, hc, ne_of_gt hlt⟩
    · rintro ⟨ha, hb, hne⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨(b, a), ⟨⟨hb, ha⟩, hgt⟩, rfl, rfl⟩
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card] at h
  have hsub : S.card * S.card - S.card = S.card * (S.card - 1) := by cases S.card <;> simp [Nat.mul_succ]
  omega

private lemma sidon_sq_le_four_mul_posDiffs {S : Finset ℕ} (hS : Erdos158.N.IsSidon S) (h2 : 2 ≤ S.card) : S.card ^ 2 ≤ 4 * (posDiffs S).card := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (strictPairs S) := by
    intro p₁ hp₁ p₂ hp₂ heq; simp only [Finset.mem_coe, strictPairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    change p₁.2 - p₁.1 = p₂.2 - p₂.1 at heq
    have hsum : p₁.2 + p₂.1 = p₂.2 + p₁.1 := by
      calc
        p₁.2 + p₂.1 = (p₁.2 - p₁.1 + p₁.1) + p₂.1 := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hp₁.2)]
        _ = (p₂.2 - p₂.1 + p₂.1) + p₁.1 := by
          rw [heq]
          omega
        _ = p₂.2 + p₁.1 := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hp₂.2)]
    rcases hS p₁.2 hp₁.1.2 p₂.1 hp₂.1.1 p₂.2 hp₂.1.2 p₁.1 hp₁.1.1 hsum with ⟨h1, h2'⟩ | ⟨h1, _⟩
    · exact Prod.ext h2'.symm h1
    · omega
  have hpd : (posDiffs S).card = (strictPairs S).card := Finset.card_image_of_injOn hinj
  have hsp := strictPairs_card_two_mul S; rw [hpd]
  have hsq : S.card ^ 2 ≤ 2 * (S.card * (S.card - 1)) :=
    sq_le_two_mul_mul_pred h2
  omega


/-- Every natural difference fiber of a B₂[2] set is one deletion away
from a Sidon set. A Sidon subset of [0,N) has square-cardinality at most
4N, so the full fiber has size at most sqrt(4N)+1. -/
theorem fiber_card_le_sqrt_four_mul
    {A : Finset ℕ} (hA : Erdos158.N.Unordered.IsB22 A)
    {N d : ℕ} (hAsub : A ⊆ Finset.range N) (hd : 1 ≤ d) :
    (Erdos158.N.fiber A d).card ≤ Nat.sqrt (4 * N) + 1 := by
  obtain ⟨x, hSidon, hcard⟩ :=
    Erdos158Fibers.nat_fiber_sidon_after_delete hA d hd
  let S : Finset ℕ := (Erdos158.N.fiber A d).erase x
  have hSsub : S ⊆ Finset.range N := by
    intro a ha
    have ha' :
        a ∈ Erdos158.N.fiber A d :=
      (Finset.mem_erase.mp (by simpa [S] using ha)).2
    exact hAsub (Finset.mem_filter.mp ha').1
  have hSsidon : Erdos158.N.IsSidon S :=
    (Erdos158.N.IsSidon_iff_unordered S).2 (by simpa [S] using hSidon)
  have hpdsub : posDiffs S ⊆ Finset.range N := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    simp only [strictPairs, Finset.mem_filter, Finset.mem_product] at hp
    have hp1 : p.1 < N := Finset.mem_range.mp (hSsub hp.1.1)
    have hp2 : p.2 < N := Finset.mem_range.mp (hSsub hp.1.2)
    simp only [Finset.mem_range]
    omega
  have hpdcard : (posDiffs S).card ≤ N := by
    calc
      (posDiffs S).card ≤ (Finset.range N).card :=
        Finset.card_le_card hpdsub
      _ = N := by simp
  have hsq : S.card ^ 2 ≤ 4 * N := by
    by_cases h2 : 2 ≤ S.card
    · exact (sidon_sq_le_four_mul_posDiffs hSsidon h2).trans
        (Nat.mul_le_mul_left 4 hpdcard)
    · by_cases hN : 0 < N
      · have hsmall : S.card ≤ 1 := by omega
        have hsmallSq : S.card ^ 2 ≤ 1 := by nlinarith
        have hOne : 1 ≤ 4 * N := by omega
        exact hsmallSq.trans hOne
      · have hN0 : N = 0 := by omega
        have hSne : ¬ S.Nonempty := by
          rintro ⟨a, ha⟩
          have ha' := hSsub ha
          simp [hN0] at ha'
        have hSempty : S = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hSne
        simp [hSempty, hN0]
  have hk : S.card ≤ Nat.sqrt (4 * N) := Nat.le_sqrt'.mpr hsq
  have hcard' :
      (Erdos158.N.fiber A d).card ≤ S.card + 1 := by
    simpa [S] using hcard
  omega

/-- The fiber-based incidence estimate becomes explicit: for a set in
[0,N), the total common-neighbor count over all block separations is at most
(M-1)(sqrt(4N)+D), independently of the number of blocks. -/
theorem blockPair_total_common_neighbors_le_sqrt
    {A : Finset ℕ} (hA : Erdos158.N.Unordered.IsB22 A)
    {N M T D : ℕ} (hD : 0 < D)
    (hAsub : A ⊆ Finset.range N) :
    (∑ Δ ∈ Finset.Ico 1 M,
      (Erdos158Cubes.blockPairStarts M T Δ).sum
        (fun i =>
          (Erdos158Cubes.horizontalPairHeights A D (D * Δ) i).card))
      ≤ (M - 1) * (Nat.sqrt (4 * N) + D) := by
  have hsum :
      (∑ Δ ∈ Finset.Ico 1 M,
        (Erdos158.N.fiber A (D * Δ)).card)
        ≤ (M - 1) * (Nat.sqrt (4 * N) + 1) := by
    calc
      (∑ Δ ∈ Finset.Ico 1 M,
        (Erdos158.N.fiber A (D * Δ)).card)
          ≤ ∑ Δ ∈ Finset.Ico 1 M, (Nat.sqrt (4 * N) + 1) := by
            apply Finset.sum_le_sum
            intro Δ hΔ
            have hΔpos : 1 ≤ Δ := (Finset.mem_Ico.mp hΔ).1
            have hDΔ : 1 ≤ D * Δ := by
              have hpos : 0 < D * Δ := Nat.mul_pos hD (by omega)
              omega
            exact fiber_card_le_sqrt_four_mul hA hAsub hDΔ
      _ = (M - 1) * (Nat.sqrt (4 * N) + 1) := by
        simp [Nat.card_Ico]
  have hbase :=
    Erdos158Cubes.blockPair_total_common_neighbors_le_fibers hA M T D hD
  calc
    (∑ Δ ∈ Finset.Ico 1 M,
      (Erdos158Cubes.blockPairStarts M T Δ).sum
        (fun i =>
          (Erdos158Cubes.horizontalPairHeights A D (D * Δ) i).card))
        ≤ (∑ Δ ∈ Finset.Ico 1 M,
            (Erdos158.N.fiber A (D * Δ)).card) +
          (M - 1) * (D - 1) := hbase
    _ ≤ (M - 1) * (Nat.sqrt (4 * N) + 1) +
        (M - 1) * (D - 1) := Nat.add_le_add_right hsum _
    _ = (M - 1) * (Nat.sqrt (4 * N) + D) := by
      rw [← Nat.mul_add]
      congr 1
      omega


/-- Column-pair starts belonging to macroblock t. The quotient condition
selects exactly the flattened column indices in that block. -/
def blockPairStartsInBlock (M t Δ : ℕ) : Finset ℕ :=
  (Erdos158Cubes.blockPairStarts M (t + 1) Δ).filter (fun i => i / M = t)

/-- Total excess common-neighbor incidences charged to macroblock t, summed
over all positive within-block column separations. -/
def blockPairExcessAt (A : Finset ℕ) (M D t : ℕ) : ℕ :=
  ∑ Δ ∈ Finset.Ico 1 M,
    (Erdos158Cubes.excessIncidences
      (blockPairStartsInBlock M t Δ)
      (Erdos158Cubes.horizontalPairHeights A D (D * Δ))).card

/-- The per-block excess charges form a genuine partition of the global
fixed-separation excess incidences. In particular, their total is bounded
independently of the number of blocks. -/
theorem sum_blockPairExcessAt_le
    {A : Finset ℕ} (hA : Erdos158.N.Unordered.IsB22 A)
    (M T D : ℕ) (hM : 0 < M) (hD : 0 < D) :
    (∑ t ∈ Finset.range T, blockPairExcessAt A M D t)
      ≤ (M - 1) * (D - 1) := by
  have hpartition :
      ∀ Δ : ℕ,
        (∑ t ∈ Finset.range T,
          (Erdos158Cubes.excessIncidences
            (blockPairStartsInBlock M t Δ)
            (Erdos158Cubes.horizontalPairHeights A D (D * Δ))).card)
          =
        (Erdos158Cubes.excessIncidences
          (Erdos158Cubes.blockPairStarts M T Δ)
          (Erdos158Cubes.horizontalPairHeights A D (D * Δ))).card := by
    intro Δ
    let E : ℕ → Finset (Σ _ : ℕ, ℕ) := fun t =>
      Erdos158Cubes.excessIncidences
        (blockPairStartsInBlock M t Δ)
        (Erdos158Cubes.horizontalPairHeights A D (D * Δ))
    have hdisj : ((Finset.range T : Finset ℕ) : Set ℕ).PairwiseDisjoint E := by
      intro t ht u hu htu
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      rcases Finset.mem_sigma.mp hp1 with ⟨hi1, _⟩
      rcases Finset.mem_sigma.mp hp2 with ⟨hi2, _⟩
      unfold blockPairStartsInBlock at hi1 hi2
      rcases Finset.mem_filter.mp hi1 with ⟨_, hquot1⟩
      rcases Finset.mem_filter.mp hi2 with ⟨_, hquot2⟩
      omega
    have hunion :
        (Finset.range T).biUnion E =
          Erdos158Cubes.excessIncidences
            (Erdos158Cubes.blockPairStarts M T Δ)
            (Erdos158Cubes.horizontalPairHeights A D (D * Δ)) := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_biUnion.mp hp with ⟨t, ht, hp⟩
        rcases Finset.mem_range.mp ht with htlt
        rcases Finset.mem_sigma.mp hp with ⟨hi, he⟩
        unfold blockPairStartsInBlock at hi
        rcases Finset.mem_filter.mp hi with ⟨hi, hquot⟩
        rcases Finset.mem_filter.mp hi with ⟨hirange, hmod⟩
        have hit : p.1 < (t + 1) * M := Finset.mem_range.mp hirange
        have hstep : (t + 1) * M ≤ T * M :=
          Nat.mul_le_mul_right M (Nat.succ_le_iff.mpr htlt)
        have hglobal : p.1 ∈ Erdos158Cubes.blockPairStarts M T Δ :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (lt_of_lt_of_le hit hstep), hmod⟩
        exact Finset.mem_sigma.mpr ⟨hglobal, he⟩
      · intro hp
        rcases Finset.mem_sigma.mp hp with ⟨hi, he⟩
        rcases Finset.mem_filter.mp hi with ⟨hirange, hmod⟩
        have hilt : p.1 < T * M := Finset.mem_range.mp hirange
        let t : ℕ := p.1 / M
        have ht : t < T := by
          dsimp [t]
          exact (Nat.div_lt_iff_lt_mul hM).2 hilt
        have hlocalStart : p.1 ∈ Erdos158Cubes.blockPairStarts M (t + 1) Δ := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr ?_, hmod⟩
          have hmodlt : p.1 % M < M := Nat.mod_lt p.1 hM
          have hdivmod :
              p.1 = M * (p.1 / M) + p.1 % M := by
            simpa [Nat.mul_comm] using (Nat.div_add_mod p.1 M).symm
          calc
            p.1 = M * (p.1 / M) + p.1 % M := hdivmod
            _ < M * (p.1 / M) + M := Nat.add_lt_add_left hmodlt _
            _ = (p.1 / M + 1) * M := by ring
        have hlocal : p.1 ∈ blockPairStartsInBlock M t Δ := by
          unfold blockPairStartsInBlock
          exact Finset.mem_filter.mpr ⟨hlocalStart, by rfl⟩
        exact Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_range.mpr ht, Finset.mem_sigma.mpr ⟨hlocal, he⟩⟩
    calc
      (∑ t ∈ Finset.range T, (E t).card)
          = ((Finset.range T).biUnion E).card := by
            rw [Finset.card_biUnion hdisj]
      _ = (Erdos158Cubes.excessIncidences
          (Erdos158Cubes.blockPairStarts M T Δ)
          (Erdos158Cubes.horizontalPairHeights A D (D * Δ))).card := by
            rw [hunion]
  unfold blockPairExcessAt
  rw [Finset.sum_comm]
  calc
    (∑ Δ ∈ Finset.Ico 1 M,
      ∑ t ∈ Finset.range T,
        (Erdos158Cubes.excessIncidences
          (blockPairStartsInBlock M t Δ)
          (Erdos158Cubes.horizontalPairHeights A D (D * Δ))).card)
        ≤ (∑ Δ ∈ Finset.Ico 1 M,
            (Erdos158Cubes.excessIncidences
              (Erdos158Cubes.blockPairStarts M T Δ)
              (Erdos158Cubes.horizontalPairHeights A D (D * Δ))).card) := by
          apply Finset.sum_le_sum
          intro Δ hΔ
          rw [hpartition Δ]
    _ ≤ (M - 1) * (D - 1) :=
      Erdos158Cubes.blockPair_total_excess_budget hA M T D hD

private lemma jitterBase_sq_le_four_mul_posDiffs {m₀ J : ℕ} {B : Finset ℕ} {τ : ℕ → ℕ} (hJ2 : 2 * J ≤ m₀) (hτ : ∀ b ∈ B, τ b < J) (hB : Erdos158.N.IsSidon B) (h2 : 2 ≤ B.card) : B.card ^ 2 ≤ 4 * (posDiffs (jitterBase m₀ B τ)).card := by
  let f : ℕ → ℕ := fun b => m₀ * b + τ b
  have hf_mono : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ → f b₁ < f b₂ := by
    intro b₁ hb₁ b₂ hb₂ hlt
    have h1 := hτ b₁ hb₁
    have h2' := hτ b₂ hb₂
    have hJle : J ≤ m₀ := by omega
    dsimp [f]
    calc
      m₀ * b₁ + τ b₁ < m₀ * b₁ + J := Nat.add_lt_add_left h1 _
      _ ≤ m₀ * b₁ + m₀ := Nat.add_le_add_left hJle _
      _ = m₀ * (b₁ + 1) := by rw [Nat.mul_succ]
      _ ≤ m₀ * b₂ := Nat.mul_le_mul_left m₀ (Nat.succ_le_iff.mpr hlt)
      _ ≤ m₀ * b₂ + τ b₂ := Nat.le_add_right _ _
  have hmap_sub : (strictPairs B).image (fun p => f p.2 - f p.1) ⊆ posDiffs (jitterBase m₀ B τ) := by
    intro d hd; rcases Finset.mem_image.mp hd with ⟨⟨b₁, b₂⟩, hp, rfl⟩; simp only [strictPairs, Finset.mem_filter, Finset.mem_product] at hp
    refine Finset.mem_image.mpr ⟨(f b₁, f b₂), ?_, rfl⟩; simp only [strictPairs, jitterBase, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨b₁, hp.1.1, rfl⟩, ⟨b₂, hp.1.2, rfl⟩⟩, hf_mono b₁ hp.1.1 b₂ hp.1.2 hp.2⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => f p.2 - f p.1) (strictPairs B) := by
    intro p₁ hp₁ p₂ hp₂ heq; simp only [Finset.mem_coe, strictPairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hτ1 := hτ p₁.1 hp₁.1.1; have hτ2 := hτ p₁.2 hp₁.1.2; have hτ3 := hτ p₂.1 hp₂.1.1; have hτ4 := hτ p₂.2 hp₂.1.2
    change f p₁.2 - f p₁.1 = f p₂.2 - f p₂.1 at heq
    dsimp [f] at heq
    have hdiff_eq : p₁.2 - p₁.1 = p₂.2 - p₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbnd₁ := jittered_diff_bounds (by omega) hJ2 hτ1 hτ2 hp₁.2
        have hbnd₂ := jittered_diff_bounds (by omega) hJ2 hτ3 hτ4 hp₂.2
        have hstep : m₀ * (p₁.2 - p₁.1) + m₀ ≤ m₀ * (p₂.2 - p₂.1) := by
          have h := Nat.mul_le_mul_left m₀ (Nat.succ_le_iff.mpr hlt)
          simpa [Nat.mul_succ] using h
        have hsep : m₀ * (p₁.2 - p₁.1) + J ≤
            m₀ * (p₂.2 - p₂.1) + 1 - J := by omega
        have : m₀ * p₁.2 + τ p₁.2 - (m₀ * p₁.1 + τ p₁.1) <
            m₀ * p₂.2 + τ p₂.2 - (m₀ * p₂.1 + τ p₂.1) := by omega
        omega
      · have hbnd₁ := jittered_diff_bounds (by omega) hJ2 hτ1 hτ2 hp₁.2
        have hbnd₂ := jittered_diff_bounds (by omega) hJ2 hτ3 hτ4 hp₂.2
        have hstep : m₀ * (p₂.2 - p₂.1) + m₀ ≤ m₀ * (p₁.2 - p₁.1) := by
          have h := Nat.mul_le_mul_left m₀ (Nat.succ_le_iff.mpr hgt)
          simpa [Nat.mul_succ] using h
        have hsep : m₀ * (p₂.2 - p₂.1) + J ≤
            m₀ * (p₁.2 - p₁.1) + 1 - J := by omega
        have : m₀ * p₂.2 + τ p₂.2 - (m₀ * p₂.1 + τ p₂.1) <
            m₀ * p₁.2 + τ p₁.2 - (m₀ * p₁.1 + τ p₁.1) := by omega
        omega
    have hsum : p₁.2 + p₂.1 = p₂.2 + p₁.1 := by
      calc
        p₁.2 + p₂.1 = (p₁.2 - p₁.1 + p₁.1) + p₂.1 := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hp₁.2)]
        _ = (p₂.2 - p₂.1 + p₂.1) + p₁.1 := by
          rw [hdiff_eq]
          omega
        _ = p₂.2 + p₁.1 := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hp₂.2)]
    rcases hB p₁.2 hp₁.1.2 p₂.1 hp₂.1.1 p₂.2 hp₂.1.2 p₁.1 hp₁.1.1 hsum with ⟨h1, h2'⟩ | ⟨h1, _⟩
    · exact Prod.ext h2'.symm h1
    · omega
  have hle : (strictPairs B).card ≤ (posDiffs (jitterBase m₀ B τ)).card := by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hmap_sub
  have hsp := strictPairs_card_two_mul B
  have hsq : B.card ^ 2 ≤ 2 * (B.card * (B.card - 1)) :=
    sq_le_two_mul_mul_pred h2
  omega

theorem weighted_multi_window_jitter_lock (m₀ M_B D J T : ℕ) (B H : ℕ → Finset ℕ) (τ : ℕ → ℕ → ℕ) (hJ : 0 < J) (hJ2 : 2 * J ≤ m₀) (hcarry : J + D ≤ m₀)
    (hB_sub : ∀ t < T, B t ⊆ Finset.range M_B) (hH_sub : ∀ t < T, H t ⊆ Finset.range D) (hτ_lt : ∀ t < T, ∀ b ∈ B t, τ t b < J) (hB_sid : ∀ t < T, Erdos158.N.IsSidon (B t)) (hH_sid : ∀ t < T, Erdos158.N.IsSidon (H t)) (hcross : ∀ i < T, ∀ j < T, i ≠ j → CrossB22 (jitterProdWindow m₀ (B i) (H i) (τ i)) (jitterProdWindow m₀ (B j) (H j) (τ j))) : ∑ t ∈ (Finset.range T).filter (fun t => 2 ≤ (B t).card ∧ 2 ≤ (H t).card), (jitterProdWindow m₀ (B t) (H t) (τ t)).card ^ 2 ≤ 16 * (M_B - 1) * (2 * J - 1) * (D - 1) := by
  let S_act := (Finset.range T).filter (fun t => 2 ≤ (B t).card ∧ 2 ≤ (H t).card)
  let U_X : Finset ℕ := (Finset.Ico 1 M_B).biUnion (fun k => Finset.Ico (m₀ * k + 1 - J) (m₀ * k + J))
  let U_H : Finset ℕ := Finset.Ico 1 D
  have hterm : ∀ t ∈ S_act, (jitterProdWindow m₀ (B t) (H t) (τ t)).card ^ 2 ≤ 16 * (posDiffs (jitterBase m₀ (B t) (τ t)) ×ˢ posDiffs (H t)).card := by
    intro t ht; simp only [S_act, Finset.mem_filter, Finset.mem_range] at ht; rcases ht with ⟨htT, hB2, hH2⟩
    have hcard_le : (jitterProdWindow m₀ (B t) (H t) (τ t)).card ≤ (B t).card * (H t).card :=
      (Finset.card_image_le.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le))
    have hsq_le : (jitterProdWindow m₀ (B t) (H t) (τ t)).card ^ 2 ≤ (B t).card ^ 2 * (H t).card ^ 2 :=
      (Nat.pow_le_pow_left hcard_le 2).trans (mul_pow _ _ 2).le
    have hBsq := jitterBase_sq_le_four_mul_posDiffs hJ2 (hτ_lt t htT) (hB_sid t htT) hB2
    have hHsq := sidon_sq_le_four_mul_posDiffs (hH_sid t htT) hH2
    rw [Finset.card_product]; nlinarith
  have hgap_sep : ∀ t < T, ∀ x₁ ∈ jitterBase m₀ (B t) (τ t),
      ∀ x₂ ∈ jitterBase m₀ (B t) (τ t), x₁ < x₂ → D ≤ x₂ - x₁ := by
    intro t ht
    exact jitterBase_separated hJ hJ2 hcarry (hτ_lt t ht)
  have hdisj : Set.PairwiseDisjoint (S_act : Set ℕ) (fun t => posDiffs (jitterBase m₀ (B t) (τ t)) ×ˢ posDiffs (H t)) := by
    intro i hi j hj hij; simp only [Finset.mem_coe, S_act, Finset.mem_filter, Finset.mem_range] at hi hj
    apply sumset_window_diffs_disjoint (D := D)
    · intro h hh
      exact Finset.mem_range.mp (hH_sub i hi.1 hh)
    · exact hgap_sep i hi.1
    · exact hcross i hi.1 j hj.1 hij
  have hsub_U : S_act.biUnion (fun t => posDiffs (jitterBase m₀ (B t) (τ t)) ×ˢ posDiffs (H t)) ⊆ U_X ×ˢ U_H := by
    intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨t, ht, hp_t⟩; simp only [S_act, Finset.mem_filter, Finset.mem_range] at ht
    rcases p with ⟨Δ, d⟩; rw [Finset.mem_product] at hp_t ⊢; constructor
    · rcases Finset.mem_image.mp hp_t.1 with ⟨⟨x₁, x₂⟩, hx, rfl⟩; simp only [strictPairs, Finset.mem_filter, Finset.mem_product] at hx
      have horder := hx.2
      rcases Finset.mem_image.mp hx.1.1 with ⟨b₁, hb₁, rfl⟩; rcases Finset.mem_image.mp hx.1.2 with ⟨b₂, hb₂, rfl⟩
      have hb₁_lt := Finset.mem_range.mp (hB_sub t ht.1 hb₁); have hb₂_lt := Finset.mem_range.mp (hB_sub t ht.1 hb₂)
      have hτ1 := hτ_lt t ht.1 b₁ hb₁; have hτ2 := hτ_lt t ht.1 b₂ hb₂
      have hb_lt : b₁ < b₂ := by
        by_contra hge
        have hle : b₂ ≤ b₁ := Nat.le_of_not_lt hge
        rcases eq_or_lt_of_le hle with heq | hgt
        · subst b₂
          exact (Nat.lt_irrefl _ hx.2)
        · have hstep : m₀ * (b₂ + 1) ≤ m₀ * b₁ :=
            Nat.mul_le_mul_left m₀ (Nat.succ_le_iff.mpr hgt)
          have hJle : J ≤ m₀ := by omega
          have hgap : m₀ * b₂ + J ≤ m₀ * b₁ := by
            calc
              m₀ * b₂ + J ≤ m₀ * b₂ + m₀ := Nat.add_le_add_left hJle _
              _ = m₀ * (b₂ + 1) := by rw [Nat.mul_succ]
              _ ≤ m₀ * b₁ := hstep
          have hx₂ : m₀ * b₂ + τ t b₂ < m₀ * b₂ + J :=
            Nat.add_lt_add_left hτ2 _
          change m₀ * b₁ + τ t b₁ < m₀ * b₂ + τ t b₂ at horder
          omega
      have hbounds := jittered_diff_bounds hJ hJ2 hτ1 hτ2 hb_lt
      refine Finset.mem_biUnion.mpr ⟨b₂ - b₁, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      exact Finset.mem_Ico.mpr hbounds
    · rcases Finset.mem_image.mp hp_t.2 with ⟨⟨h₁, h₂⟩, hh, rfl⟩; simp only [strictPairs, Finset.mem_filter, Finset.mem_product] at hh
      have hh₂_lt := Finset.mem_range.mp (hH_sub t ht.1 hh.1.2); rw [Finset.mem_Ico]; omega
  have hUX_card : U_X.card ≤ (M_B - 1) * (2 * J - 1) := by
    calc
      U_X.card ≤ ∑ k ∈ Finset.Ico 1 M_B,
          (Finset.Ico (m₀ * k + 1 - J) (m₀ * k + J)).card :=
        Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Ico 1 M_B, (2 * J - 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hmk : 2 * J ≤ m₀ * k := by
          calc
            2 * J ≤ (2 * J) * k := Nat.le_mul_of_pos_right _ hk.1
            _ ≤ m₀ * k := Nat.mul_le_mul_right k hJ2
        rw [Nat.card_Ico]
        omega
      _ = (M_B - 1) * (2 * J - 1) := by
        simp [Nat.card_Ico]
  have hsum_card : ∑ t ∈ S_act, (posDiffs (jitterBase m₀ (B t) (τ t)) ×ˢ posDiffs (H t)).card ≤ (M_B - 1) * (2 * J - 1) * (D - 1) := by
    rw [← Finset.card_biUnion hdisj]; exact ((Finset.card_le_card hsub_U).trans_eq (Finset.card_product _ _)).trans (by rw [Nat.card_Ico]; exact Nat.mul_le_mul_right (D - 1) hUX_card)
  calc ∑ t ∈ S_act, (jitterProdWindow m₀ (B t) (H t) (τ t)).card ^ 2 ≤ 16 * ∑ t ∈ S_act, (posDiffs (jitterBase m₀ (B t) (τ t)) ×ˢ posDiffs (H t)).card := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ 16 * ((M_B - 1) * (2 * J - 1) * (D - 1)) := Nat.mul_le_mul_left 16 hsum_card
    _ = 16 * (M_B - 1) * (2 * J - 1) * (D - 1) := by ring

/-- A global ordered B₂[2] bound gives a cross-B₂[2] bound for
disjoint subsets. Each cross representation and its reversal are distinct
ordered representations in the ambient set. -/
private lemma crossB22_of_isB22_of_disjoint {A X Y : Finset ℕ}
    (hA : Erdos158.N.IsB22 A) (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (hXY : Disjoint X Y) : CrossB22 X Y := by
  intro s
  let C : Finset (ℕ × ℕ) := crossSumReps X Y s
  have hdisj : Disjoint C (C.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rcases p with ⟨c, d⟩
    rcases Finset.mem_image.mp hp' with ⟨q, hq, hqp⟩
    rcases q with ⟨a, b⟩
    simp only [C, crossSumReps, Finset.mem_filter, Finset.mem_product] at hp hq
    simp only [Prod.swap, Prod.mk.injEq] at hqp
    have hX : c ∈ X := hp.1.1
    have hY : c ∈ Y := by
      rw [← hqp.1]
      exact hq.1.2
    exact (Finset.disjoint_left.mp hXY) hX hY
  have hsub : C ∪ C.image Prod.swap ⊆
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · simp only [C, crossSumReps, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hXA hp.1.1, hYA hp.1.2⟩, hp.2⟩
    · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      simp only [C, crossSumReps, Finset.mem_filter, Finset.mem_product] at hq
      simp only [Prod.swap, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hYA hq.1.2, hXA hq.1.1⟩, by omega⟩
  have hcard : 2 * C.card ≤ ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card := by
    calc
      2 * C.card = (C ∪ C.image Prod.swap).card := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Prod.swap_injective]
        omega
      _ ≤ ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card :=
        Finset.card_le_card hsub
  by_cases hs : s ∈ Erdos158.N.diagSums A
  · have hsum := hA.1 s hs
    change 2 * C.card ≤ Erdos158.N.sumCount A s at hcard
    change C.card ≤ 2
    change Erdos158.N.sumCount A s ≤ 3 at hsum
    omega
  · have hsum := hA.2 s hs
    change 2 * C.card ≤ Erdos158.N.sumCount A s at hcard
    change C.card ≤ 2
    change Erdos158.N.sumCount A s ≤ 4 at hsum
    omega

/-- Global-B₂[2] version of the jitter lock: cross-window B₂[2] follows
automatically when the windows are pairwise disjoint subsets of one ambient
B₂[2] set. The component Sidon hypotheses remain explicit. -/
theorem weighted_multi_window_jitter_lock_of_global_B22
    {A : Finset ℕ} (hA : Erdos158.N.IsB22 A)
    (m₀ M_B D J T : ℕ) (B H : ℕ → Finset ℕ) (τ : ℕ → ℕ → ℕ)
    (hJ : 0 < J) (hJ2 : 2 * J ≤ m₀) (hcarry : J + D ≤ m₀)
    (hB_sub : ∀ t < T, B t ⊆ Finset.range M_B)
    (hH_sub : ∀ t < T, H t ⊆ Finset.range D)
    (hτ_lt : ∀ t < T, ∀ b ∈ B t, τ t b < J)
    (hB_sid : ∀ t < T, Erdos158.N.IsSidon (B t))
    (hH_sid : ∀ t < T, Erdos158.N.IsSidon (H t))
    (hW_sub : ∀ t < T, jitterProdWindow m₀ (B t) (H t) (τ t) ⊆ A)
    (hW_disjoint : ∀ i < T, ∀ j < T, i ≠ j →
      Disjoint (jitterProdWindow m₀ (B i) (H i) (τ i))
        (jitterProdWindow m₀ (B j) (H j) (τ j))) :
    ∑ t ∈ (Finset.range T).filter (fun t => 2 ≤ (B t).card ∧ 2 ≤ (H t).card),
      (jitterProdWindow m₀ (B t) (H t) (τ t)).card ^ 2 ≤
        16 * (M_B - 1) * (2 * J - 1) * (D - 1) := by
  apply weighted_multi_window_jitter_lock m₀ M_B D J T B H τ
    hJ hJ2 hcarry hB_sub hH_sub hτ_lt hB_sid hH_sid
  intro i hi j hj hij
  exact crossB22_of_isB22_of_disjoint hA (hW_sub i hi) (hW_sub j hj)
    (hW_disjoint i hi j hj hij)

theorem multi_window_jitter_density_cap (m₀ M_B D J L R : ℕ) (B H : ℕ → Finset ℕ) (τ : ℕ → ℕ → ℕ) (hJ : 0 < J) (hJ2 : 2 * J ≤ m₀) (hcarry : J + D ≤ m₀)
    (hB_sub : ∀ t < 4 ^ L, B t ⊆ Finset.range M_B) (hH_sub : ∀ t < 4 ^ L, H t ⊆ Finset.range D) (hτ_lt : ∀ t < 4 ^ L, ∀ b ∈ B t, τ t b < J) (hB_sid : ∀ t < 4 ^ L, Erdos158.N.IsSidon (B t)) (hH_sid : ∀ t < 4 ^ L, Erdos158.N.IsSidon (H t)) (hnondeg : ∀ t < 4 ^ L, 2 ≤ (B t).card ∧ 2 ≤ (H t).card) (hcross : ∀ i < 4 ^ L, ∀ j < 4 ^ L, i ≠ j → CrossB22 (jitterProdWindow m₀ (B i) (H i) (τ i)) (jitterProdWindow m₀ (B j) (H j) (τ j))) (hden : ∀ j ≤ L, 2 ^ j * R ≤ ∑ t ∈ Finset.range (4 ^ j), (jitterProdWindow m₀ (B t) (H t) (τ t)).card) : (L + 2) ^ 2 * R ^ 2 ≤ (3 * L + 4) * (16 * (M_B - 1) * (2 * J - 1) * (D - 1)) := by
  have h1 := harmonic_l2_block_lb (fun t => (jitterProdWindow m₀ (B t) (H t) (τ t)).card) L R hden
  have h2 := weighted_multi_window_jitter_lock m₀ M_B D J (4 ^ L) B H τ hJ hJ2 hcarry hB_sub hH_sub hτ_lt hB_sid hH_sid hcross
  have hfilt : (Finset.range (4 ^ L)).filter (fun t => 2 ≤ (B t).card ∧ 2 ≤ (H t).card) = Finset.range (4 ^ L) := by ext t; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; exact hnondeg t
  rw [hfilt] at h2; exact h1.trans (Nat.mul_le_mul_left (3 * L + 4) h2)

/-- Full density-cap wrapper for windows cut from one ambient B₂[2] set.
The only cross-window input is pairwise disjointness; CrossB22 is derived. -/
theorem multi_window_jitter_density_cap_of_global_B22
    {A : Finset ℕ} (hA : Erdos158.N.IsB22 A)
    (m₀ M_B D J L R : ℕ) (B H : ℕ → Finset ℕ) (τ : ℕ → ℕ → ℕ)
    (hJ : 0 < J) (hJ2 : 2 * J ≤ m₀) (hcarry : J + D ≤ m₀)
    (hB_sub : ∀ t < 4 ^ L, B t ⊆ Finset.range M_B)
    (hH_sub : ∀ t < 4 ^ L, H t ⊆ Finset.range D)
    (hτ_lt : ∀ t < 4 ^ L, ∀ b ∈ B t, τ t b < J)
    (hB_sid : ∀ t < 4 ^ L, Erdos158.N.IsSidon (B t))
    (hH_sid : ∀ t < 4 ^ L, Erdos158.N.IsSidon (H t))
    (hnondeg : ∀ t < 4 ^ L, 2 ≤ (B t).card ∧ 2 ≤ (H t).card)
    (hW_sub : ∀ t < 4 ^ L, jitterProdWindow m₀ (B t) (H t) (τ t) ⊆ A)
    (hW_disjoint : ∀ i < 4 ^ L, ∀ j < 4 ^ L, i ≠ j →
      Disjoint (jitterProdWindow m₀ (B i) (H i) (τ i))
        (jitterProdWindow m₀ (B j) (H j) (τ j)))
    (hden : ∀ j ≤ L, 2 ^ j * R ≤
      ∑ t ∈ Finset.range (4 ^ j),
        (jitterProdWindow m₀ (B t) (H t) (τ t)).card) :
    (L + 2) ^ 2 * R ^ 2 ≤
      (3 * L + 4) * (16 * (M_B - 1) * (2 * J - 1) * (D - 1)) := by
  apply multi_window_jitter_density_cap m₀ M_B D J L R B H τ
    hJ hJ2 hcarry hB_sub hH_sub hτ_lt hB_sid hH_sid hnondeg
  · intro i hi j hj hij
    exact crossB22_of_isB22_of_disjoint hA (hW_sub i hi) (hW_sub j hj)
      (hW_disjoint i hi j hj hij)
  · exact hden

end Erdos158MultiScale
