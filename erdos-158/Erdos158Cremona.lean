import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #158 — Cremona–Collineation Integer Sidon Escape (Theorem 22)

Standalone Lean 4 (`v4.38.0-rc2`) formalization of the deterministic core of Theorem 22
with zero `ZMod`, `Matrix`, `ProbabilityTheory`, `NormNum`, or `Positivity` imports:

* **Zero-Carry Cross-`B₂[2]` Family (`cremonaLift_crossB22`):**
  For any modular Sidon set `B₀ ⊆ {0, ..., v - 1}`, any Singer collineation `ψ` on `{0, ..., v - 1}`,
  and any `m₀ ≥ 2 * v`, the integer Cremona lift
  `W_ψ^ℤ = {m₀ * x + ψ((-x) mod v) : 0 ≤ x < v}` has size `v` and satisfies
  `max_{s ∈ ℕ} r_{(m₀ B₀ + B₀) + W_ψ^ℤ}(s) ≤ 2`.
* **Orbit 3 Empty (`orbit3_collinear_collisions_empty`, `orbit3_collinear_threeAP_empty`):**
  No 4 points on a Singer line form a nontrivial modular collision `x₁ + x₂ ≡ x₃ + x₄ (mod v)`,
  and no 3 distinct points on a Singer line form a 3-AP.
* **Deterministic Hypergraph Alteration (`theorem22_sidon_alteration`,
  `theorem22_cremona_sidon_extension`):**
  Pure `Finset.powersetCard` double-counting + deletion yields a strictly Sidon subset
  `S ⊆ W_ψ^ℤ` preserving `CrossB22 (m₀ B₀ + B₀) S` with cleared-binomial bound
  `C(v, k) * k ≤ C(v, k) * |S| + |T₃(W)| * C(v - 3, k - 3) + |T₄(W)| * C(v - 4, k - 4)`.
* **Verified `q = 2` Native-Sidon Witness (`theorem22_witness_q2`):**
  `B₀ = {0, 1, 5}` mod `7`, `ψ = [6, 2, 4, 0, 3, 1, 5]`, `W = {6, 19, 29, 45, 56, 74, 86}`.
-/

namespace Erdos158Cremona

open scoped BigOperators

/-! ## Section 0: Core Definitions & Elementary `ℕ` / `Finset` Helpers -/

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

/-- Product set `m₀ B₀ + H₀ = {m₀ * b + h : b ∈ B₀, h ∈ H₀}`. -/
def prodSet (m₀ : ℕ) (B₀ H₀ : Finset ℕ) : Finset ℕ :=
  (B₀ ×ˢ H₀).image (fun p => m₀ * p.1 + p.2)

/-- Negation on `{0, ..., v - 1}` representing `-x mod v`. -/
def modNeg (v x : ℕ) : ℕ :=
  if x = 0 then 0 else v - x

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

private lemma mul_add_mod_eq {M a r : ℕ} (hr : r < M) : (M * a + r) % M = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma modNeg_lt {v x : ℕ} (hv : 0 < v) (hx : x < v) : modNeg v x < v := by
  unfold modNeg
  split_ifs <;> omega

private lemma modNeg_modNeg {v x : ℕ} (hx : x < v) : modNeg v (modNeg v x) = x := by
  unfold modNeg
  split_ifs <;> omega

private lemma add_modNeg_mod {v x : ℕ} (hx : x < v) : (x + modNeg v x) % v = 0 := by
  unfold modNeg
  split_ifs with h0
  · subst h0; simp
  · have hsum : x + (v - x) = v := by omega
    rw [hsum, Nat.mod_self]

private lemma modNeg_add_add_mod {v x b : ℕ} (hx : x < v) :
    (modNeg v x + (b + x)) % v = b % v := by
  have hrearr : modNeg v x + (b + x) = b + (x + modNeg v x) := by omega
  rw [hrearr, Nat.add_mod, add_modNeg_mod hx, add_zero, Nat.mod_mod]

private lemma eq_of_add_mod_eq {v a b c : ℕ} (hv : 0 < v) (ha : a < v) (hb : b < v)
    (h : (a + c) % v = (b + c) % v) : a = b := by
  have hc : c % v < v := Nat.mod_lt c hv
  have h1 : (a + c % v) % v = (b + c % v) % v := by
    calc (a + c % v) % v = (a % v + c % v % v) % v := Nat.add_mod a (c % v) v
      _ = (a % v + c % v) % v := by rw [Nat.mod_mod]
      _ = (a + c) % v := (Nat.add_mod a c v).symm
      _ = (b + c) % v := h
      _ = (b % v + c % v) % v := Nat.add_mod b c v
      _ = (b % v + c % v % v) % v := by rw [Nat.mod_mod]
      _ = (b + c % v) % v := (Nat.add_mod b (c % v) v).symm
  have hmod : ∀ u < v, (u + c % v) % v = if u + c % v < v then u + c % v else u + c % v - v := by
    intro u hu
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : u + c % v - v < v := by omega
      have heq : u + c % v = (u + c % v - v) + v := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  rw [hmod a ha, hmod b hb] at h1
  split_ifs at h1 <;> omega

private lemma mod_eq_of_add_mod_zero {v a b c d : ℕ} (hv : 0 < v)
    (hab : a % v = b % v) (hac : (a + c) % v = 0) (hbd : (b + d) % v = 0) :
    c % v = d % v := by
  have ha : a % v < v := Nat.mod_lt a hv
  have hc : c % v < v := Nat.mod_lt c hv
  have hd : d % v < v := Nat.mod_lt d hv
  have h1 : (c % v + a % v) % v = (d % v + a % v) % v := by
    have hl : (c % v + a % v) % v = (a + c) % v := by
      rw [add_comm, ← Nat.add_mod]
    have hr : (d % v + a % v) % v = (b + d) % v := by
      rw [hab, add_comm, ← Nat.add_mod]
    rw [hl, hr, hac, hbd]
  exact eq_of_add_mod_eq hv hc hd h1

private lemma crossB22_mono_right {A B B' : Finset ℕ} (hsub : B' ⊆ B) (h : CrossB22 A B) :
    CrossB22 A B' := by
  intro s
  refine le_trans (Finset.card_le_card ?_) (h s)
  intro p hp
  simp only [crossSumReps, Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨hp.1.1, hsub hp.1.2⟩, hp.2⟩

private lemma isSidon_of_forall {A : Finset ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d) :
    IsSidon A := by
  intro s
  refine Finset.card_le_one.mpr (fun p hp q hq => ?_)
  simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hp hq
  obtain ⟨h1, h2⟩ := h p.1 hp.1.1 p.2 hp.1.2 q.1 hq.1.1 q.2 hq.1.2 hp.2.1 hq.2.1
    (hp.2.2.trans hq.2.2.symm)
  exact Prod.ext h1 h2

private lemma exists_min_le_avg {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hs : s.Nonempty) : ∃ a ∈ s, s.card * f a ≤ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert x t hx ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨a, ha, hle⟩ := ih ht
      rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx]
      by_cases hxa : f x ≤ f a
      · refine ⟨x, Finset.mem_insert_self x t, ?_⟩
        have h1 : t.card * f x ≤ t.card * f a := Nat.mul_le_mul_left t.card hxa
        have h2 : (t.card + 1) * f x = f x + t.card * f x := by ring
        omega
      · refine ⟨a, Finset.mem_insert_of_mem ha, ?_⟩
        have h2 : (t.card + 1) * f a = f a + t.card * f a := by ring
        omega
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht0
      refine ⟨x, Finset.mem_singleton_self x, ?_⟩
      simp

/-! ## Section 1: Cremona–Collineation Lift & Cross-`B₂[2]` Theorem -/

/-- `B₀ ⊆ {0, ..., v - 1}` is a modular Sidon set modulo `v`. -/
def IsModSidon (v : ℕ) (B₀ : Finset ℕ) : Prop :=
  (∀ b ∈ B₀, b < v) ∧
  (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, ∀ b₃ ∈ B₀, ∀ b₄ ∈ B₀,
    (b₁ + b₂) % v = (b₃ + b₄) % v → (b₁ = b₃ ∧ b₂ = b₄) ∨ (b₁ = b₄ ∧ b₂ = b₃))

/-- Ordered modular sum representations `(b₁, b₂) ∈ B₀ × B₀` with `(b₁ + b₂) % v = r`. -/
def modSumPairs (v : ℕ) (B₀ : Finset ℕ) (r : ℕ) : Finset (ℕ × ℕ) :=
  (B₀ ×ˢ B₀).filter (fun p => (p.1 + p.2) % v = r)

/-- Any modular Sidon set has at most `2` ordered representations of every residue `r mod v`. -/
lemma modSumPairs_card_le_two {v : ℕ} {B₀ : Finset ℕ} (hB : IsModSidon v B₀) (r : ℕ) :
    (modSumPairs v B₀ r).card ≤ 2 := by
  by_cases hne : (modSumPairs v B₀ r).Nonempty
  · obtain ⟨⟨b₁, b₂⟩, hb⟩ := hne
    have hb' := Finset.mem_filter.mp hb
    have hbp := Finset.mem_product.mp hb'.1
    have hsub : modSumPairs v B₀ r ⊆ ({(b₁, b₂), (b₂, b₁)} : Finset (ℕ × ℕ)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpp := Finset.mem_product.mp hp'.1
      have hsum : (p.1 + p.2) % v = (b₁ + b₂) % v := hp'.2.trans hb'.2.symm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hB.2 p.1 hpp.1 p.2 hpp.2 b₁ hbp.1 b₂ hbp.2 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    have h2 : ({(b₁, b₂), (b₂, b₁)} : Finset (ℕ × ℕ)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    exact le_trans (Finset.card_le_card hsub) h2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- A permutation `ψ` of `{0, ..., v - 1}` is a Singer collineation for `B₀` if it maps
every Singer line `L(g) = {z < v : (z + g) % v ∈ B₀}` into a Singer line `L(t)`. -/
def IsSingerCollineation (v : ℕ) (B₀ : Finset ℕ) (ψ : ℕ → ℕ) : Prop :=
  (∀ z < v, ψ z < v) ∧
  (∀ z₁ < v, ∀ z₂ < v, ψ z₁ = ψ z₂ → z₁ = z₂) ∧
  (∀ g < v, ∃ t < v, ∀ z < v, (z + g) % v ∈ B₀ → (ψ z + t) % v ∈ B₀)

/-- Integer Cremona–collineation lift `W_ψ^ℤ = {m₀ * x + ψ((-x) mod v) : 0 ≤ x < v}`. -/
def cremonaLift (v m₀ : ℕ) (ψ : ℕ → ℕ) : Finset ℕ :=
  (Finset.range v).image (fun x => m₀ * x + ψ (modNeg v x))

/-- The Cremona lift has exact cardinality `v`. -/
theorem cremonaLift_card {v m₀ : ℕ} {ψ : ℕ → ℕ} (hv : 0 < v) (hm : v ≤ m₀)
    (hψ_lt : ∀ z < v, ψ z < v) :
    (cremonaLift v m₀ ψ).card = v := by
  unfold cremonaLift
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x₁ hx₁ x₂ hx₂ heq
  have hr₁ : ψ (modNeg v x₁) < m₀ :=
    lt_of_lt_of_le (hψ_lt _ (modNeg_lt hv (Finset.mem_range.mp (Finset.mem_coe.mp hx₁)))) hm
  have hr₂ : ψ (modNeg v x₂) < m₀ :=
    lt_of_lt_of_le (hψ_lt _ (modNeg_lt hv (Finset.mem_range.mp (Finset.mem_coe.mp hx₂)))) hm
  exact (mul_add_eq_mul_add_iff hr₁ hr₂ heq).1

/-- Every element of `cremonaLift v m₀ ψ` lies strictly below `m₀ * v`. -/
theorem cremonaLift_lt {v m₀ : ℕ} {ψ : ℕ → ℕ} (hv : 0 < v) (hm : v ≤ m₀)
    (hψ_lt : ∀ z < v, ψ z < v) {w : ℕ} (hw : w ∈ cremonaLift v m₀ ψ) :
    w < m₀ * v := by
  rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
  have hx_lt : x < v := Finset.mem_range.mp hx
  have hr : ψ (modNeg v x) < m₀ := lt_of_lt_of_le (hψ_lt _ (modNeg_lt hv hx_lt)) hm
  have hle : m₀ * (x + 1) ≤ m₀ * v := Nat.mul_le_mul_left m₀ hx_lt
  have h1 : m₀ * (x + 1) = m₀ * x + m₀ := by ring
  omega

/-- **Theorem 22 (Part 1 — Zero-Carry Cross-`B₂[2]` Escape):**
For every modular Sidon set `B₀ ⊆ {0, ..., v - 1}`, every Singer collineation `ψ`, and every
`m₀ ≥ 2 * v`, the integer Cremona lift `W_ψ^ℤ` satisfies `CrossB22 (m₀ B₀ + B₀) W_ψ^ℤ`. -/
theorem cremonaLift_crossB22 {v m₀ : ℕ} {B₀ : Finset ℕ} {ψ : ℕ → ℕ}
    (hv : 0 < v) (hm : 2 * v ≤ m₀)
    (hB : IsModSidon v B₀) (hψ : IsSingerCollineation v B₀ ψ) :
    CrossB22 (prodSet m₀ B₀ B₀) (cremonaLift v m₀ ψ) := by
  intro s
  let g₁ := (s / m₀) % v
  let g₂ := s % m₀
  obtain ⟨t, _ht, hline⟩ := hψ.2.2 g₁ (Nat.mod_lt _ hv)
  let R := crossSumReps (prodSet m₀ B₀ B₀) (cremonaLift v m₀ ψ) s
  let proj : ℕ × ℕ → ℕ × ℕ := fun q => (q.1 % m₀, (q.2 % m₀ + t) % v)
  have hunpack : ∀ q ∈ R,
      ∃ b ∈ B₀, ∃ h ∈ B₀, ∃ x < v,
        q.1 = m₀ * b + h ∧ q.2 = m₀ * x + ψ (modNeg v x) ∧
        b + x = s / m₀ ∧ h + ψ (modNeg v x) = g₂ ∧
        q.1 % m₀ = h ∧ q.2 % m₀ = ψ (modNeg v x) := by
    intro q hq
    simp only [R, crossSumReps, Finset.mem_filter, Finset.mem_product] at hq
    rcases Finset.mem_image.mp hq.1.1 with ⟨⟨b, h⟩, hbh, hq1⟩
    rcases Finset.mem_product.mp hbh with ⟨hb, hh⟩
    rcases Finset.mem_image.mp hq.1.2 with ⟨x, hx, hq2⟩
    have hx_lt : x < v := Finset.mem_range.mp hx
    have hh_lt : h < v := hB.1 h hh
    have hψ_lt : ψ (modNeg v x) < v := hψ.1 _ (modNeg_lt hv hx_lt)
    have hsum_r_lt : h + ψ (modNeg v x) < m₀ := by omega
    have hg2_lt : g₂ < m₀ := Nat.mod_lt s (by omega)
    have heq_s : m₀ * (b + x) + (h + ψ (modNeg v x)) = m₀ * (s / m₀) + g₂ := by
      have hdiv : m₀ * (s / m₀) + g₂ = s := Nat.div_add_mod s m₀
      calc m₀ * (b + x) + (h + ψ (modNeg v x))
          = (m₀ * b + h) + (m₀ * x + ψ (modNeg v x)) := by ring
        _ = q.1 + q.2 := by rw [hq1, hq2]
        _ = s := hq.2
        _ = m₀ * (s / m₀) + g₂ := hdiv.symm
    obtain ⟨hbx, hhr⟩ := mul_add_eq_mul_add_iff hsum_r_lt hg2_lt heq_s
    have hq1_mod : q.1 % m₀ = h := by
      rw [← hq1]; exact mul_add_mod_eq (by omega)
    have hq2_mod : q.2 % m₀ = ψ (modNeg v x) := by
      rw [← hq2]; exact mul_add_mod_eq (by omega)
    exact ⟨b, hb, h, hh, x, hx_lt, hq1.symm, hq2.symm, hbx, hhr, hq1_mod, hq2_mod⟩
  have hsub : R.image proj ⊆ modSumPairs v B₀ ((g₂ + t) % v) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    obtain ⟨b, hb, h, hh, x, hx_lt, _, _, hbx, hhr, hq1m, hq2m⟩ := hunpack q hq
    let z := modNeg v x
    have hz_lt : z < v := modNeg_lt hv hx_lt
    have hzg1 : (z + g₁) % v ∈ B₀ := by
      have heq : (z + g₁) % v = b := by
        dsimp only [z, g₁]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hbx, modNeg_add_add_mod hx_lt,
          Nat.mod_eq_of_lt (hB.1 b hb)]
      rw [heq]; exact hb
    have hψt_mem : (ψ z + t) % v ∈ B₀ := hline z hz_lt hzg1
    have hsum_mod : (h + (ψ z + t) % v) % v = (g₂ + t) % v := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← add_assoc, hhr]
    simp only [proj, hq1m, hq2m, modSumPairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hh, hψt_mem⟩, hsum_mod⟩
  have hinj : Set.InjOn proj ↑R := by
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨_, _, h₁, _, x₁, hx₁, _, hq₁2, _, hhr₁, hq₁m, _⟩ := hunpack q₁ (Finset.mem_coe.mp hq₁)
    obtain ⟨_, _, h₂, _, x₂, hx₂, _, hq₂2, _, hhr₂, hq₂m, _⟩ := hunpack q₂ (Finset.mem_coe.mp hq₂)
    have hh_eq : h₁ = h₂ := by
      have hf : (proj q₁).1 = (proj q₂).1 := congrArg Prod.fst heq
      dsimp only [proj] at hf
      omega
    have hψ_eq : ψ (modNeg v x₁) = ψ (modNeg v x₂) := by omega
    have hz_eq : modNeg v x₁ = modNeg v x₂ :=
      hψ.2.1 _ (modNeg_lt hv hx₁) _ (modNeg_lt hv hx₂) hψ_eq
    have hx_eq : x₁ = x₂ := by
      have := congrArg (modNeg v) hz_eq
      rwa [modNeg_modNeg hx₁, modNeg_modNeg hx₂] at this
    have h2_eq : q₁.2 = q₂.2 := by rw [hq₁2, hq₂2, hx_eq]
    have hs₁ : q₁.1 + q₁.2 = s := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2
    have hs₂ : q₂.1 + q₂.2 = s := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2
    exact Prod.ext (by omega) h2_eq
  calc R.card = (R.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (modSumPairs v B₀ ((g₂ + t) % v)).card := Finset.card_le_card hsub
    _ ≤ 2 := modSumPairs_card_le_two hB _

/-! ## Section 2: Orbit 3 Empty (Zero Collinear Collisions & 3-APs) -/

/-- **Theorem 22 (Part 2 — Orbit 3 Empty):**
No 4 points `x₁, x₂, x₃, x₄ < v` whose Cremona images `z_i = -x_i mod v` lie on the same
Singer line `L(g)` can satisfy a nontrivial modular collision `(x₁ + x₂) % v = (x₃ + x₄) % v`. -/
theorem orbit3_collinear_collisions_empty {v g : ℕ} {B₀ : Finset ℕ}
    (hv : 0 < v) (hB : IsModSidon v B₀)
    {x₁ x₂ x₃ x₄ : ℕ} (hx₁ : x₁ < v) (hx₂ : x₂ < v) (hx₃ : x₃ < v) (hx₄ : x₄ < v)
    (hL₁ : (modNeg v x₁ + g) % v ∈ B₀) (hL₂ : (modNeg v x₂ + g) % v ∈ B₀)
    (hL₃ : (modNeg v x₃ + g) % v ∈ B₀) (hL₄ : (modNeg v x₄ + g) % v ∈ B₀)
    (hsum : (x₁ + x₂) % v = (x₃ + x₄) % v) :
    (x₁ = x₃ ∧ x₂ = x₄) ∨ (x₁ = x₄ ∧ x₂ = x₃) := by
  let z₁ := modNeg v x₁; let z₂ := modNeg v x₂; let z₃ := modNeg v x₃; let z₄ := modNeg v x₄
  have hz₁ : z₁ < v := modNeg_lt hv hx₁
  have hz₂ : z₂ < v := modNeg_lt hv hx₂
  have hz₃ : z₃ < v := modNeg_lt hv hx₃
  have hz₄ : z₄ < v := modNeg_lt hv hx₄
  have h12_zero : (x₁ + x₂ + (z₁ + z₂)) % v = 0 := by
    have hrearr : x₁ + x₂ + (z₁ + z₂) = (x₁ + z₁) + (x₂ + z₂) := by omega
    rw [hrearr, Nat.add_mod, add_modNeg_mod hx₁, add_modNeg_mod hx₂]
    simp
  have h34_zero : (x₃ + x₄ + (z₃ + z₄)) % v = 0 := by
    have hrearr : x₃ + x₄ + (z₃ + z₄) = (x₃ + z₃) + (x₄ + z₄) := by omega
    rw [hrearr, Nat.add_mod, add_modNeg_mod hx₃, add_modNeg_mod hx₄]
    simp
  have hzsum : (z₁ + z₂) % v = (z₃ + z₄) % v :=
    mod_eq_of_add_mod_zero hv hsum h12_zero h34_zero
  let b₁ := (z₁ + g) % v; let b₂ := (z₂ + g) % v
  let b₃ := (z₃ + g) % v; let b₄ := (z₄ + g) % v
  have hbsum : (b₁ + b₂) % v = (b₃ + b₄) % v := by
    have hL : (b₁ + b₂) % v = ((z₁ + z₂) + (g + g)) % v := by
      dsimp only [b₁, b₂]
      rw [← Nat.add_mod]
      congr 1; omega
    have hR : (b₃ + b₄) % v = ((z₃ + z₄) + (g + g)) % v := by
      dsimp only [b₃, b₄]
      rw [← Nat.add_mod]
      congr 1; omega
    rw [hL, hR, Nat.add_mod, hzsum, ← Nat.add_mod]
  have hz_of_b : ∀ {xa xb : ℕ}, xa < v → xb < v →
      (modNeg v xa + g) % v = (modNeg v xb + g) % v → xa = xb := by
    intro xa xb hxa hxb heq
    have hzeq : modNeg v xa = modNeg v xb :=
      eq_of_add_mod_eq hv (modNeg_lt hv hxa) (modNeg_lt hv hxb) heq
    have := congrArg (modNeg v) hzeq
    rwa [modNeg_modNeg hxa, modNeg_modNeg hxb] at this
  rcases hB.2 b₁ hL₁ b₂ hL₂ b₃ hL₃ b₄ hL₄ hbsum with ⟨h13, h24⟩ | ⟨h14, h23⟩
  · exact Or.inl ⟨hz_of_b hx₁ hx₃ h13, hz_of_b hx₂ hx₄ h24⟩
  · exact Or.inr ⟨hz_of_b hx₁ hx₄ h14, hz_of_b hx₂ hx₃ h23⟩

/-- Corollary: zero nontrivial collinear 3-APs on any Singer line. -/
theorem orbit3_collinear_threeAP_empty {v g : ℕ} {B₀ : Finset ℕ}
    (hv : 0 < v) (hB : IsModSidon v B₀)
    {x₁ x₂ x₃ : ℕ} (hx₁ : x₁ < v) (hx₂ : x₂ < v) (hx₃ : x₃ < v)
    (hL₁ : (modNeg v x₁ + g) % v ∈ B₀) (hL₂ : (modNeg v x₂ + g) % v ∈ B₀)
    (hL₃ : (modNeg v x₃ + g) % v ∈ B₀)
    (hap : (2 * x₂) % v = (x₁ + x₃) % v) :
    x₁ = x₂ ∧ x₃ = x₂ := by
  have hsum : (x₂ + x₂) % v = (x₁ + x₃) % v := by simpa [two_mul] using hap
  rcases orbit3_collinear_collisions_empty hv hB hx₂ hx₂ hx₁ hx₃ hL₂ hL₂ hL₁ hL₃ hsum with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1.symm, h2.symm⟩
  · exact ⟨h2.symm, h1.symm⟩

/-! ## Section 3: Deterministic Hypergraph Alteration Core -/

/-- 3-element Sidon violations (3-APs `a < c < b` with `a + b = 2 * c`) inside `W`. -/
def sidonViol3 (W : Finset ℕ) : Finset (Finset ℕ) :=
  (W.powersetCard 3).filter (fun e =>
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, a < c ∧ c < b ∧ a + b = 2 * c)

/-- 4-element Sidon violations (`a < c < d < b` with `a + b = c + d`) inside `W`. -/
def sidonViol4 (W : Finset ℕ) : Finset (Finset ℕ) :=
  (W.powersetCard 4).filter (fun e =>
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, ∃ d ∈ e, a < c ∧ c < d ∧ d < b ∧ a + b = c + d)

private lemma not_isSidon_imp_viol {U : Finset ℕ} (h : ¬ IsSidon U) :
    (sidonViol3 U).Nonempty ∨ (sidonViol4 U).Nonempty := by
  have hex : ∃ s : ℕ, 2 ≤ (unorderedSumReps U s).card := by
    by_contra hall
    apply h
    intro s
    have hnot : ¬ 2 ≤ (unorderedSumReps U s).card := fun h2 => hall ⟨s, h2⟩
    omega
  obtain ⟨s, hs⟩ := hex
  have hnot1 : ¬ (unorderedSumReps U s).card ≤ 1 := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (unorderedSumReps U s).card)
  simp only [unorderedSumReps, Finset.mem_filter, Finset.mem_product] at hp hq
  have haux : ∀ a b c d : ℕ, a ∈ U → b ∈ U → c ∈ U → d ∈ U →
      a ≤ b → c ≤ d → a < c → a + b = c + d →
      (sidonViol3 U).Nonempty ∨ (sidonViol4 U).Nonempty := by
    intro a b c d ha hb hc hd _ hcd hac hsum
    have hdb : d < b := by omega
    by_cases hceq : c = d
    · left
      refine ⟨{a, c, b}, ?_⟩
      simp only [sidonViol3, Finset.mem_filter, Finset.mem_powersetCard]
      have hcard : ({a, c, b} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      have hsub : ({a, c, b} : Finset ℕ) ⊆ U := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact ⟨⟨hsub, hcard⟩, a, by simp, b, by simp, c, by simp, hac, by omega, by omega⟩
    · right
      have hcltd : c < d := by omega
      refine ⟨{a, c, d, b}, ?_⟩
      simp only [sidonViol4, Finset.mem_filter, Finset.mem_powersetCard]
      have hcard : ({a, c, d, b} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      have hsub : ({a, c, d, b} : Finset ℕ) ⊆ U := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      exact ⟨⟨hsub, hcard⟩, a, by simp, b, by simp, c, by simp, d, by simp, hac, hcltd, hdb, hsum⟩
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact haux p.1 p.2 q.1 q.2 hp.1.1 hp.1.2 hq.1.1 hq.1.2 hp.2.1 hq.2.1 hlt
      (hp.2.2.trans hq.2.2.symm)
  · exfalso
    exact hpq (Prod.ext heq (by omega))
  · exact haux q.1 q.2 p.1 p.2 hq.1.1 hq.1.2 hp.1.1 hp.1.2 hq.2.1 hp.2.1 hgt
      (hq.2.2.trans hp.2.2.symm)

/-- Greedy deletion: every `U : Finset ℕ` contains a Sidon subset `S ⊆ U` with
`|U| ≤ |S| + |sidonViol3 U| + |sidonViol4 U|`. -/
lemma exists_sidon_subset_delete (U : Finset ℕ) :
    ∃ S ⊆ U, IsSidon S ∧ U.card ≤ S.card + (sidonViol3 U).card + (sidonViol4 U).card := by
  suffices ∀ n : ℕ, ∀ V : Finset ℕ, V.card = n →
      ∃ S ⊆ V, IsSidon S ∧ V.card ≤ S.card + (sidonViol3 V).card + (sidonViol4 V).card from
    this U.card U rfl
  intro n
  induction n with
  | zero =>
    intro V hV
    refine ⟨V, Finset.Subset.refl _, ?_, by omega⟩
    have hV0 : V = ∅ := Finset.card_eq_zero.mp hV
    subst hV0
    intro s; simp [unorderedSumReps]
  | succ m ih =>
    intro V hV
    by_cases hsid : IsSidon V
    · exact ⟨V, Finset.Subset.refl _, hsid, by omega⟩
    · have hmono3 : ∀ x : ℕ, sidonViol3 (V.erase x) ⊆ sidonViol3 V := by
        intro x e he
        simp only [sidonViol3, Finset.mem_filter, Finset.mem_powersetCard] at he ⊢
        exact ⟨⟨Finset.Subset.trans he.1.1 (Finset.erase_subset x V), he.1.2⟩, he.2⟩
      have hmono4 : ∀ x : ℕ, sidonViol4 (V.erase x) ⊆ sidonViol4 V := by
        intro x e he
        simp only [sidonViol4, Finset.mem_filter, Finset.mem_powersetCard] at he ⊢
        exact ⟨⟨Finset.Subset.trans he.1.1 (Finset.erase_subset x V), he.1.2⟩, he.2⟩
      rcases not_isSidon_imp_viol hsid with ⟨e, he⟩ | ⟨e, he⟩
      · have he' := Finset.mem_filter.mp he
        have he_sub : e ⊆ V := (Finset.mem_powersetCard.mp he'.1).1
        have he_card : e.card = 3 := (Finset.mem_powersetCard.mp he'.1).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        have hxV : x ∈ V := he_sub hx
        have hcard_er : (V.erase x).card = m := by
          have := Finset.card_erase_add_one hxV; omega
        obtain ⟨S, hSV', hS_sid, hS_card⟩ := ih (V.erase x) hcard_er
        have he_not : e ∉ sidonViol3 (V.erase x) := by
          intro hmem
          have hsub' : e ⊆ V.erase x :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1).1
          exact (Finset.mem_erase.mp (hsub' hx)).1 rfl
        have hlt3 : (sidonViol3 (V.erase x)).card + 1 ≤ (sidonViol3 V).card := by
          have hss : insert e (sidonViol3 (V.erase x)) ⊆ sidonViol3 V :=
            Finset.insert_subset he (hmono3 x)
          have hc := Finset.card_le_card hss
          rw [Finset.card_insert_of_notMem he_not] at hc
          exact hc
        have hle4 : (sidonViol4 (V.erase x)).card ≤ (sidonViol4 V).card :=
          Finset.card_le_card (hmono4 x)
        exact ⟨S, Finset.Subset.trans hSV' (Finset.erase_subset x V), hS_sid, by omega⟩
      · have he' := Finset.mem_filter.mp he
        have he_sub : e ⊆ V := (Finset.mem_powersetCard.mp he'.1).1
        have he_card : e.card = 4 := (Finset.mem_powersetCard.mp he'.1).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        have hxV : x ∈ V := he_sub hx
        have hcard_er : (V.erase x).card = m := by
          have := Finset.card_erase_add_one hxV; omega
        obtain ⟨S, hSV', hS_sid, hS_card⟩ := ih (V.erase x) hcard_er
        have he_not : e ∉ sidonViol4 (V.erase x) := by
          intro hmem
          have hsub' : e ⊆ V.erase x :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1).1
          exact (Finset.mem_erase.mp (hsub' hx)).1 rfl
        have hlt4 : (sidonViol4 (V.erase x)).card + 1 ≤ (sidonViol4 V).card := by
          have hss : insert e (sidonViol4 (V.erase x)) ⊆ sidonViol4 V :=
            Finset.insert_subset he (hmono4 x)
          have hc := Finset.card_le_card hss
          rw [Finset.card_insert_of_notMem he_not] at hc
          exact hc
        have hle3 : (sidonViol3 (V.erase x)).card ≤ (sidonViol3 V).card :=
          Finset.card_le_card (hmono3 x)
        exact ⟨S, Finset.Subset.trans hSV' (Finset.erase_subset x V), hS_sid, by omega⟩

/-- Number of `k`-subsets of `W` containing a fixed `r`-subset `e ⊆ W` is `C(|W| - r, k - r)`. -/
lemma card_powersetCard_superset {W e : Finset ℕ} {r k : ℕ}
    (heW : e ⊆ W) (her : e.card = r) (hrk : r ≤ k) :
    ((W.powersetCard k).filter (fun U => e ⊆ U)).card = (W.card - r).choose (k - r) := by
  have hsdiff_card : (W \ e).card = W.card - r := by
    have hu : (W \ e) ∪ e = W := Finset.sdiff_union_of_subset heW
    have hd : Disjoint (W \ e) e := Finset.sdiff_disjoint
    have hc : (W \ e).card + e.card = W.card := by
      rw [← Finset.card_union_of_disjoint hd, hu]
    omega
  have himg : ((W \ e).powersetCard (k - r)).image (fun V => V ∪ e) =
      (W.powersetCard k).filter (fun U => e ⊆ U) := by
    ext U
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨V, ⟨hVsub, hVcard⟩, rfl⟩
      have hdisj : Disjoint V e := Disjoint.mono_left hVsub Finset.sdiff_disjoint
      refine ⟨⟨Finset.union_subset (Finset.Subset.trans hVsub Finset.sdiff_subset) heW, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hVcard, her]
      omega
    · rintro ⟨⟨hUW, hUcard⟩, heU⟩
      refine ⟨U \ e, ⟨?_, ?_⟩, Finset.sdiff_union_of_subset heU⟩
      · intro x hx
        have hx' := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hUW hx'.1, hx'.2⟩
      · have hd : Disjoint (U \ e) e := Finset.sdiff_disjoint
        have hc : (U \ e).card + e.card = U.card := by
          rw [← Finset.card_union_of_disjoint hd, Finset.sdiff_union_of_subset heU]
        omega
  have hinj : Set.InjOn (fun V => V ∪ e) ↑((W \ e).powersetCard (k - r)) := by
    intro V₁ hV₁ V₂ hV₂ heq
    dsimp only at heq
    have hd₁ : Disjoint V₁ e :=
      Disjoint.mono_left (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hV₁)).1 Finset.sdiff_disjoint
    have hd₂ : Disjoint V₂ e :=
      Disjoint.mono_left (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hV₂)).1 Finset.sdiff_disjoint
    ext x
    constructor
    · intro hx
      have hmem : x ∈ V₂ ∪ e := heq ▸ Finset.mem_union_left e hx
      rcases Finset.mem_union.mp hmem with hx₂ | hxe
      · exact hx₂
      · exact absurd hxe (Finset.disjoint_left.mp hd₁ hx)
    · intro hx
      have hmem : x ∈ V₁ ∪ e := heq.symm ▸ Finset.mem_union_left e hx
      rcases Finset.mem_union.mp hmem with hx₁ | hxe
      · exact hx₁
      · exact absurd hxe (Finset.disjoint_left.mp hd₂ hx)
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hsdiff_card]

private lemma sum_filter_powersetCard (W : Finset ℕ) (r k : ℕ) (hrk : r ≤ k)
    (P : Finset ℕ → Prop) [DecidablePred P] :
    ∑ U ∈ W.powersetCard k, ((U.powersetCard r).filter P).card =
      ((W.powersetCard r).filter P).card * (W.card - r).choose (k - r) := by
  let E := (W.powersetCard r).filter P
  have hterm : ∀ U ∈ W.powersetCard k,
      ((U.powersetCard r).filter P).card = ∑ e ∈ E, if e ⊆ U then 1 else 0 := by
    intro U hU
    have hUW : U ⊆ W := (Finset.mem_powersetCard.mp hU).1
    have hfeq : (U.powersetCard r).filter P = E.filter (fun e => e ⊆ U) := by
      ext e
      simp only [E, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨heU, her⟩, hPe⟩
        exact ⟨⟨⟨Finset.Subset.trans heU hUW, her⟩, hPe⟩, heU⟩
      · rintro ⟨⟨⟨_, her⟩, hPe⟩, heU⟩
        exact ⟨⟨heU, her⟩, hPe⟩
    rw [hfeq, Finset.card_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ e ∈ E,
      ∑ U ∈ W.powersetCard k, (if e ⊆ U then 1 else 0) = (W.card - r).choose (k - r) := by
    intro e he
    have he' := Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1
    rw [← Finset.card_filter]
    exact card_powersetCard_superset he'.1 he'.2 hrk
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- **Theorem 22 (Part 3 — Deterministic Hypergraph Alteration):**
For any finite `W ⊆ ℕ` and any `4 ≤ k ≤ |W|`, there exists a Sidon subset `S ⊆ W` with
`C(|W|, k) * k ≤ C(|W|, k) * |S| + |T₃(W)| * C(|W| - 3, k - 3) + |T₄(W)| * C(|W| - 4, k - 4)`. -/
theorem theorem22_sidon_alteration (W : Finset ℕ) {k : ℕ} (hk4 : 4 ≤ k) (hkW : k ≤ W.card) :
    ∃ S ⊆ W, IsSidon S ∧
      W.card.choose k * k ≤
        W.card.choose k * S.card +
        (sidonViol3 W).card * (W.card - 3).choose (k - 3) +
        (sidonViol4 W).card * (W.card - 4).choose (k - 4) := by
  classical
  have hne : (W.powersetCard k).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hkW
  obtain ⟨U, hU, hmin⟩ := exists_min_le_avg (W.powersetCard k)
    (fun U => (sidonViol3 U).card + (sidonViol4 U).card) hne
  have hU' := Finset.mem_powersetCard.mp hU
  have hsum3 : ∑ V ∈ W.powersetCard k, (sidonViol3 V).card =
      (sidonViol3 W).card * (W.card - 3).choose (k - 3) :=
    sum_filter_powersetCard W 3 k (by omega) _
  have hsum4 : ∑ V ∈ W.powersetCard k, (sidonViol4 V).card =
      (sidonViol4 W).card * (W.card - 4).choose (k - 4) :=
    sum_filter_powersetCard W 4 k (by omega) _
  rw [Finset.card_powersetCard, Finset.sum_add_distrib, hsum3, hsum4] at hmin
  obtain ⟨S, hSU, hS_sid, hS_del⟩ := exists_sidon_subset_delete U
  refine ⟨S, Finset.Subset.trans hSU hU'.1, hS_sid, ?_⟩
  rw [hU'.2] at hS_del
  have hmul : W.card.choose k * k ≤
      W.card.choose k * (S.card + ((sidonViol3 U).card + (sidonViol4 U).card)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hdist : W.card.choose k * (S.card + ((sidonViol3 U).card + (sidonViol4 U).card)) =
      W.card.choose k * S.card + W.card.choose k * ((sidonViol3 U).card + (sidonViol4 U).card) := by
    ring
  omega

/-- **Theorem 22 (Combined Cremona–Collineation Integer Sidon Extension):**
Every Cremona lift `W = cremonaLift v m₀ ψ` (`m₀ ≥ 2 * v`) contains a strictly Sidon subset
`S ⊆ W` satisfying `CrossB22 (m₀ B₀ + B₀) S` and the exact cleared-binomial alteration lower bound. -/
theorem theorem22_cremona_sidon_extension {v m₀ k : ℕ} {B₀ : Finset ℕ} {ψ : ℕ → ℕ}
    (hv : 0 < v) (hm : 2 * v ≤ m₀) (hk4 : 4 ≤ k) (hkv : k ≤ v)
    (hB : IsModSidon v B₀) (hψ : IsSingerCollineation v B₀ ψ) :
    ∃ S ⊆ cremonaLift v m₀ ψ,
      IsSidon S ∧
      CrossB22 (prodSet m₀ B₀ B₀) S ∧
      v.choose k * k ≤
        v.choose k * S.card +
        (sidonViol3 (cremonaLift v m₀ ψ)).card * (v - 3).choose (k - 3) +
        (sidonViol4 (cremonaLift v m₀ ψ)).card * (v - 4).choose (k - 4) := by
  have hcard : (cremonaLift v m₀ ψ).card = v := cremonaLift_card hv (by omega) hψ.1
  obtain ⟨S, hSW, hS_sid, hbound⟩ := theorem22_sidon_alteration (cremonaLift v m₀ ψ) hk4 (by omega)
  rw [hcard] at hbound
  exact ⟨S, hSW, hS_sid, crossB22_mono_right hSW (cremonaLift_crossB22 hv hm hB hψ), hbound⟩

/-! ## Section 4: Concrete Verified `q = 2` Native-Sidon Witness -/

/-- Explicit Singer set `B₀ = {0, 1, 5}` mod `7` (`q = 2, v = 7`). -/
def singerQ2 : Finset ℕ := {0, 1, 5}

/-- Explicit `PGL(3, 2)` collineation `ψ = [6, 2, 4, 0, 3, 1, 5]` on `{0, ..., 6}`. -/
def psiQ2 : ℕ → ℕ
  | 0 => 6
  | 1 => 2
  | 2 => 4
  | 3 => 0
  | 4 => 3
  | 5 => 1
  | _ => 5

/-- Associated Singer line map `t(g) = [6, 2, 0, 4, 5, 1, 3]` for `psiQ2`. -/
def tmapQ2 : ℕ → ℕ
  | 0 => 6
  | 1 => 2
  | 2 => 0
  | 3 => 4
  | 4 => 5
  | 5 => 1
  | _ => 3

/-- **Verified `q = 2` Witness:** `W = {6, 19, 29, 45, 56, 74, 86} ⊂ [0, 98)` has full size `7`,
is strictly Sidon in `ℕ`, and satisfies `CrossB22 (14 * B₀ + B₀) W`. -/
theorem theorem22_witness_q2 :
    (cremonaLift 7 14 psiQ2).card = 7 ∧
    IsSidon (cremonaLift 7 14 psiQ2) ∧
    CrossB22 (prodSet 14 singerQ2 singerQ2) (cremonaLift 7 14 psiQ2) := by
  have hB : IsModSidon 7 singerQ2 := by
    refine ⟨by decide, ?_⟩
    decide
  have hψ : IsSingerCollineation 7 singerQ2 psiQ2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro z₁ hz₁ z₂ hz₂ heq
      rcases (by omega : z₁ = 0 ∨ z₁ = 1 ∨ z₁ = 2 ∨ z₁ = 3 ∨ z₁ = 4 ∨ z₁ = 5 ∨ z₁ = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : z₂ = 0 ∨ z₂ = 1 ∨ z₂ = 2 ∨ z₂ = 3 ∨ z₂ = 4 ∨ z₂ = 5 ∨ z₂ = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [psiQ2]
    · intro g hg
      refine ⟨tmapQ2 g, ?_, ?_⟩
      · rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · intro z hz hmem
        rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [singerQ2, psiQ2, tmapQ2]
  have hWeq : cremonaLift 7 14 psiQ2 = ({6, 19, 29, 45, 56, 74, 86} : Finset ℕ) := by decide
  have hWsid : IsSidon (cremonaLift 7 14 psiQ2) := by
    rw [hWeq]
    exact isSidon_of_forall (by decide)
  exact ⟨cremonaLift_card (by omega) (by omega) hψ.1, hWsid,
    cremonaLift_crossB22 (by omega) (by omega) hB hψ⟩

end Erdos158Cremona
