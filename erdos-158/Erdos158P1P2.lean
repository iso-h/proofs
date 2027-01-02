import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos158P1P2

/-- First parabola lift: `2x + 4p * (x^2 mod p)`. -/
def p1Elem (p x : ℕ) : ℕ :=
  2 * x + 4 * p * ((x * x) % p)

/-- Second parabola lift: `1 + 2x + 4p * (2x^2 mod p)`. -/
def p2Elem (p x : ℕ) : ℕ :=
  1 + 2 * x + 4 * p * ((2 * x * x) % p)

def p1Set (p : ℕ) : Finset ℕ :=
  (Finset.range p).image (p1Elem p)

def p2Set (p : ℕ) : Finset ℕ :=
  (Finset.range p).image (p2Elem p)

/-- Carry-free lift of `P₁ ∪ P₂` into `[0, 4p²)`. -/
def p1p2 (p : ℕ) : Finset ℕ :=
  p1Set p ∪ p2Set p

/-- Unordered pair representations `a ≤ b` of `s` in `A`. -/
def unorderedSumReps (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun ab => ab.1 ≤ ab.2 ∧ ab.1 + ab.2 = s)

/-- Ordered difference fiber `{(a, b) ∈ A × A : a + d = b}`. -/
def diffFiber (A : Finset ℕ) (d : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun ab => ab.1 + d = ab.2)

/-! ### Basic decoding and cardinality -/

lemma p1Elem_lt (p x : ℕ) (hx : x < p) : p1Elem p x < 4 * p * p := by
  unfold p1Elem
  have hmod : (x * x) % p + 1 ≤ p := Nat.mod_lt _ (by omega)
  nlinarith

lemma p2Elem_lt (p x : ℕ) (hx : x < p) : p2Elem p x < 4 * p * p := by
  unfold p2Elem
  have hmod : (2 * x * x) % p + 1 ≤ p := Nat.mod_lt _ (by omega)
  nlinarith

lemma p1Elem_even (p x : ℕ) : p1Elem p x % 2 = 0 := by
  unfold p1Elem
  have h : 2 * x + 4 * p * ((x * x) % p) = 2 * (x + 2 * p * ((x * x) % p)) := by ring
  omega

lemma p2Elem_odd (p x : ℕ) : p2Elem p x % 2 = 1 := by
  unfold p2Elem
  have h : 1 + 2 * x + 4 * p * ((2 * x * x) % p) = 1 + 2 * (x + 2 * p * ((2 * x * x) % p)) := by ring
  omega

lemma p1Elem_injOn (p : ℕ) : Set.InjOn (p1Elem p) (Finset.range p : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  unfold p1Elem at hxy
  have hmod := congrArg (· % (4 * p)) hxy
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  omega

lemma p2Elem_injOn (p : ℕ) : Set.InjOn (p2Elem p) (Finset.range p : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  unfold p2Elem at hxy
  have hmod := congrArg (· % (4 * p)) hxy
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  omega

lemma disjoint_p1_p2 (p : ℕ) : Disjoint (p1Set p) (p2Set p) := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  rcases Finset.mem_image.mp ha1 with ⟨x, _, hax⟩
  rcases Finset.mem_image.mp ha2 with ⟨y, _, hay⟩
  have h1 := p1Elem_even p x
  have h2 := p2Elem_odd p y
  omega

theorem p1p2_card (p : ℕ) : (p1p2 p).card = 2 * p := by
  unfold p1p2
  rw [Finset.card_union_of_disjoint (disjoint_p1_p2 p)]
  rw [p1Set, Finset.card_image_of_injOn (p1Elem_injOn p), Finset.card_range]
  rw [p2Set, Finset.card_image_of_injOn (p2Elem_injOn p), Finset.card_range]
  omega

theorem p1p2_subset_bound (p : ℕ) : ∀ a ∈ p1p2 p, a < 4 * p * p := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha1 | ha2
  · rcases Finset.mem_image.mp ha1 with ⟨x, hx, rfl⟩
    exact p1Elem_lt p x (Finset.mem_range.mp hx)
  · rcases Finset.mem_image.mp ha2 with ⟨x, hx, rfl⟩
    exact p2Elem_lt p x (Finset.mem_range.mp hx)

/-! ### Elementary `ZMod p` uniqueness helpers -/

lemma two_ne_zero_zmod {p : ℕ} (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by omega) h'
  omega

lemma three_ne_zero_zmod {p : ℕ} (hp3 : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by omega) h'
  omega

lemma zmod_cast_eq_of_lt {p x y : ℕ} (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this

lemma pair_eq_of_sum_and_sq_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {x₁ y₁ x₂ y₂ : ZMod p}
    (hs : x₁ + y₁ = x₂ + y₂) (hq : x₁ ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2) :
    x₁ = x₂ ∨ x₁ = y₂ := by
  have h2 := two_ne_zero_zmod hp3
  have hprod : (2 : ZMod p) * (x₁ * y₁ - x₂ * y₂) = 0 := by
    have hsq : (x₁ + y₁) ^ 2 = (x₂ + y₂) ^ 2 := by rw [hs]
    linear_combination hsq - hq
  have hxy : x₁ * y₁ = x₂ * y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h2)
  have hfac : (x₁ - x₂) * (x₁ - y₂) = 0 := by
    linear_combination x₁ * hs - hxy
  rcases mul_eq_zero.mp hfac with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact sub_eq_zero.mp h

lemma quad_at_most_two_roots {p : ℕ} [Fact p.Prime] {a b c x₁ x₂ x₃ : ZMod p}
    (ha : a ≠ 0)
    (h1 : a * x₁ ^ 2 + b * x₁ + c = 0)
    (h2 : a * x₂ ^ 2 + b * x₂ + c = 0)
    (h3 : a * x₃ ^ 2 + b * x₃ + c = 0) :
    x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  by_contra h
  push Not at h
  rcases h with ⟨h12, h13, h23⟩
  have d12 : (x₁ - x₂) * (a * (x₁ + x₂) + b) = 0 := by linear_combination h1 - h2
  have d13 : (x₁ - x₃) * (a * (x₁ + x₃) + b) = 0 := by linear_combination h1 - h3
  have e12 : a * (x₁ + x₂) + b = 0 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
  have e13 : a * (x₁ + x₃) + b = 0 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
  have e23 : a * (x₂ - x₃) = 0 := by linear_combination e12 - e13
  exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp e23).resolve_left ha))

/-! ### `B_2[2]` proof for `p1p2 p` -/

lemma sum_decode_p1_p1 {p x y : ℕ} (hx : x < p) (hy : y < p) :
    (p1Elem p x + p1Elem p y) % (4 * p) = 2 * (x + y) ∧
    (p1Elem p x + p1Elem p y) / (4 * p) = (x * x) % p + (y * y) % p := by
  unfold p1Elem
  have h1 : 2 * x + 4 * p * ((x * x) % p) + (2 * y + 4 * p * ((y * y) % p)) =
      2 * (x + y) + 4 * p * ((x * x) % p + (y * y) % p) := by ring
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  exact ⟨rfl, rfl⟩

lemma sum_decode_p2_p2 {p x y : ℕ} (hx : x < p) (hy : y < p) :
    (p2Elem p x + p2Elem p y) % (4 * p) = 2 + 2 * (x + y) ∧
    (p2Elem p x + p2Elem p y) / (4 * p) = (2 * x * x) % p + (2 * y * y) % p := by
  unfold p2Elem
  have h1 : 1 + 2 * x + 4 * p * ((2 * x * x) % p) + (1 + 2 * y + 4 * p * ((2 * y * y) % p)) =
      (2 + 2 * (x + y)) + 4 * p * ((2 * x * x) % p + (2 * y * y) % p) := by ring
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  exact ⟨rfl, rfl⟩

lemma sum_decode_p1_p2 {p x y : ℕ} (hx : x < p) (hy : y < p) :
    (p1Elem p x + p2Elem p y) % (4 * p) = 1 + 2 * (x + y) ∧
    (p1Elem p x + p2Elem p y) / (4 * p) = (x * x) % p + (2 * y * y) % p := by
  unfold p1Elem p2Elem
  have h1 : 2 * x + 4 * p * ((x * x) % p) + (1 + 2 * y + 4 * p * ((2 * y * y) % p)) =
      (1 + 2 * (x + y)) + 4 * p * ((x * x) % p + (2 * y * y) % p) := by ring
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  exact ⟨rfl, rfl⟩

theorem p1p2_is_b22 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (s : ℕ) :
    (unorderedSumReps (p1p2 p) s).card ≤ 2 := by
  by_cases hs : s % 2 = 0
  · let R := unorderedSumReps (p1p2 p) s
    let R1 := R.filter (fun ab => ab.1 ∈ p1Set p ∧ ab.2 ∈ p1Set p)
    let R2 := R.filter (fun ab => ab.1 ∈ p2Set p ∧ ab.2 ∈ p2Set p)
    have hsub : R ⊆ R1 ∪ R2 := by
      intro ab hab
      have hmem := (Finset.mem_filter.mp hab)
      have ha := (Finset.mem_product.mp hmem.1).1
      have hb := (Finset.mem_product.mp hmem.1).2
      have hsum : ab.1 + ab.2 = s := hmem.2.2
      rw [Finset.mem_union]
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · left; exact Finset.mem_filter.mpr ⟨hab, ha1, hb1⟩
      · exfalso
        rcases Finset.mem_image.mp ha1 with ⟨x, _, hax⟩
        rcases Finset.mem_image.mp hb2 with ⟨y, _, hby⟩
        have h1 := p1Elem_even p x; have h2 := p2Elem_odd p y; omega
      · exfalso
        rcases Finset.mem_image.mp ha2 with ⟨x, _, hax⟩
        rcases Finset.mem_image.mp hb1 with ⟨y, _, hby⟩
        have h1 := p2Elem_odd p x; have h2 := p1Elem_even p y; omega
      · right; exact Finset.mem_filter.mpr ⟨hab, ha2, hb2⟩
    have hR1 : R1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      rcases Finset.mem_filter.mp hu with ⟨huR, hu1, hu2⟩
      rcases Finset.mem_filter.mp hv with ⟨hvR, hv1, hv2⟩
      have hu_le := (Finset.mem_filter.mp huR).2.1
      have hu_sum := (Finset.mem_filter.mp huR).2.2
      have hv_le := (Finset.mem_filter.mp hvR).2.1
      have hv_sum := (Finset.mem_filter.mp hvR).2.2
      rcases Finset.mem_image.mp hu1 with ⟨x₁, hx₁, hux₁⟩
      rcases Finset.mem_image.mp hu2 with ⟨y₁, hy₁, huy₁⟩
      rcases Finset.mem_image.mp hv1 with ⟨x₂, hx₂, hvx₂⟩
      rcases Finset.mem_image.mp hv2 with ⟨y₂, hy₂, hvy₂⟩
      have hx₁' := Finset.mem_range.mp hx₁
      have hy₁' := Finset.mem_range.mp hy₁
      have hx₂' := Finset.mem_range.mp hx₂
      have hy₂' := Finset.mem_range.mp hy₂
      have hdec1 := sum_decode_p1_p1 hx₁' hy₁'
      have hdec2 := sum_decode_p1_p1 hx₂' hy₂'
      rw [hux₁, huy₁, hu_sum] at hdec1
      rw [hvx₂, hvy₂, hv_sum] at hdec2
      have hsum_nat : x₁ + y₁ = x₂ + y₂ := by omega
      have hsq_nat : (x₁ * x₁) % p + (y₁ * y₁) % p = (x₂ * x₂) % p + (y₂ * y₂) % p := by omega
      have hsum_z : (x₁ : ZMod p) + y₁ = x₂ + y₂ := by
        simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod p)) hsum_nat
      have hsq_z : (x₁ : ZMod p) ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2 := by
        have hcast : (((x₁ * x₁) % p + (y₁ * y₁) % p : ℕ) : ZMod p) =
            (((x₂ * x₂) % p + (y₂ * y₂) % p : ℕ) : ZMod p) := congrArg Nat.cast hsq_nat
        simpa [Nat.cast_add, ZMod.natCast_mod, sq] using hcast
      rcases pair_eq_of_sum_and_sq_eq hp3 hsum_z hsq_z with heq | heq
      · have hx : x₁ = x₂ := zmod_cast_eq_of_lt hx₁' hx₂' heq
        have hy : y₁ = y₂ := by omega
        exact Prod.ext (by rw [← hux₁, ← hvx₂, hx]) (by rw [← huy₁, ← hvy₂, hy])
      · have hxy : x₁ = y₂ := zmod_cast_eq_of_lt hx₁' hy₂' heq
        have hyx : y₁ = x₂ := by omega
        have h1 : u.1 = v.2 := by rw [← hux₁, ← hvy₂, hxy]
        have h2 : u.2 = v.1 := by rw [← huy₁, ← hvx₂, hyx]
        exact Prod.ext (by omega) (by omega)
    have hR2 : R2.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      rcases Finset.mem_filter.mp hu with ⟨huR, hu1, hu2⟩
      rcases Finset.mem_filter.mp hv with ⟨hvR, hv1, hv2⟩
      have hu_le := (Finset.mem_filter.mp huR).2.1
      have hu_sum := (Finset.mem_filter.mp huR).2.2
      have hv_le := (Finset.mem_filter.mp hvR).2.1
      have hv_sum := (Finset.mem_filter.mp hvR).2.2
      rcases Finset.mem_image.mp hu1 with ⟨x₁, hx₁, hux₁⟩
      rcases Finset.mem_image.mp hu2 with ⟨y₁, hy₁, huy₁⟩
      rcases Finset.mem_image.mp hv1 with ⟨x₂, hx₂, hvx₂⟩
      rcases Finset.mem_image.mp hv2 with ⟨y₂, hy₂, hvy₂⟩
      have hx₁' := Finset.mem_range.mp hx₁
      have hy₁' := Finset.mem_range.mp hy₁
      have hx₂' := Finset.mem_range.mp hx₂
      have hy₂' := Finset.mem_range.mp hy₂
      have hdec1 := sum_decode_p2_p2 hx₁' hy₁'
      have hdec2 := sum_decode_p2_p2 hx₂' hy₂'
      rw [hux₁, huy₁, hu_sum] at hdec1
      rw [hvx₂, hvy₂, hv_sum] at hdec2
      have hsum_nat : x₁ + y₁ = x₂ + y₂ := by omega
      have hsq_nat : (2 * x₁ * x₁) % p + (2 * y₁ * y₁) % p =
          (2 * x₂ * x₂) % p + (2 * y₂ * y₂) % p := by omega
      have hsum_z : (x₁ : ZMod p) + y₁ = x₂ + y₂ := by
        simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod p)) hsum_nat
      have hsq2_z : (2 : ZMod p) * ((x₁ : ZMod p) ^ 2 + y₁ ^ 2 - (x₂ ^ 2 + y₂ ^ 2)) = 0 := by
        have hcast : (((2 * x₁ * x₁) % p + (2 * y₁ * y₁) % p : ℕ) : ZMod p) =
            (((2 * x₂ * x₂) % p + (2 * y₂ * y₂) % p : ℕ) : ZMod p) := congrArg Nat.cast hsq_nat
        simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat] at hcast
        linear_combination hcast
      have hsq_z : (x₁ : ZMod p) ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsq2_z).resolve_left (two_ne_zero_zmod hp3))
      rcases pair_eq_of_sum_and_sq_eq hp3 hsum_z hsq_z with heq | heq
      · have hx : x₁ = x₂ := zmod_cast_eq_of_lt hx₁' hx₂' heq
        have hy : y₁ = y₂ := by omega
        exact Prod.ext (by rw [← hux₁, ← hvx₂, hx]) (by rw [← huy₁, ← hvy₂, hy])
      · have hxy : x₁ = y₂ := zmod_cast_eq_of_lt hx₁' hy₂' heq
        have hyx : y₁ = x₂ := by omega
        have h1 : u.1 = v.2 := by rw [← hux₁, ← hvy₂, hxy]
        have h2 : u.2 = v.1 := by rw [← huy₁, ← hvx₂, hyx]
        exact Prod.ext (by omega) (by omega)
    calc R.card ≤ (R1 ∪ R2).card := Finset.card_le_card hsub
      _ ≤ R1.card + R2.card := Finset.card_union_le R1 R2
      _ ≤ 1 + 1 := add_le_add hR1 hR2
      _ = 2 := rfl
  · by_contra hgt
    push Not at hgt
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    have extract : ∀ u ∈ unorderedSumReps (p1p2 p) s,
        ∃ x y, x < p ∧ y < p ∧
          ((u.1 = p1Elem p x ∧ u.2 = p2Elem p y) ∨ (u.1 = p2Elem p y ∧ u.2 = p1Elem p x)) ∧
          2 * (x + y) + 1 = s % (4 * p) ∧
          (x * x) % p + (2 * y * y) % p = s / (4 * p) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hprod, _, hsum⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exfalso
        rcases Finset.mem_image.mp ha1 with ⟨x, _, hax⟩
        rcases Finset.mem_image.mp hb1 with ⟨y, _, hby⟩
        have h1 := p1Elem_even p x; have h2 := p1Elem_even p y; omega
      · rcases Finset.mem_image.mp ha1 with ⟨x, hx, hax⟩
        rcases Finset.mem_image.mp hb2 with ⟨y, hy, hby⟩
        have hdec := sum_decode_p1_p2 (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
        rw [hax, hby, hsum] at hdec
        exact ⟨x, y, Finset.mem_range.mp hx, Finset.mem_range.mp hy,
          Or.inl ⟨hax.symm, hby.symm⟩, by omega, hdec.2.symm⟩
      · rcases Finset.mem_image.mp ha2 with ⟨y, hy, hay⟩
        rcases Finset.mem_image.mp hb1 with ⟨x, hx, hbx⟩
        have hdec := sum_decode_p1_p2 (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
        rw [hbx, hay, add_comm, hsum] at hdec
        exact ⟨x, y, Finset.mem_range.mp hx, Finset.mem_range.mp hy,
          Or.inr ⟨hay.symm, hbx.symm⟩, by omega, hdec.2.symm⟩
      · exfalso
        rcases Finset.mem_image.mp ha2 with ⟨x, _, hax⟩
        rcases Finset.mem_image.mp hb2 with ⟨y, _, hby⟩
        have h1 := p2Elem_odd p x; have h2 := p2Elem_odd p y; omega
    obtain ⟨x₁, y₁, hx₁, hy₁, hpair₁, hs₁, hq₁⟩ := extract u₁ hu₁
    obtain ⟨x₂, y₂, hx₂, hy₂, hpair₂, hs₂, hq₂⟩ := extract u₂ hu₂
    obtain ⟨x₃, y₃, hx₃, hy₃, hpair₃, hs₃, hq₃⟩ := extract u₃ hu₃
    set S : ZMod p := ((x₁ + y₁ : ℕ) : ZMod p)
    set T : ZMod p := (((s / (4 * p)) : ℕ) : ZMod p)
    have mk_quad : ∀ x y : ℕ, 2 * (x + y) + 1 = s % (4 * p) →
        (x * x) % p + (2 * y * y) % p = s / (4 * p) →
        (3 : ZMod p) * (x : ZMod p) ^ 2 + (-4 * S) * (x : ZMod p) + (2 * S ^ 2 - T) = 0 := by
      intro x y hxy hq
      have hxy_nat : x + y = x₁ + y₁ := by omega
      have hy_z : (y : ZMod p) = S - (x : ZMod p) := by
        have hcast : ((x + y : ℕ) : ZMod p) = S := congrArg Nat.cast hxy_nat
        rw [Nat.cast_add] at hcast
        linear_combination hcast
      have hq_z : (x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2 = T := by
        have hcast : (((x * x) % p + (2 * y * y) % p : ℕ) : ZMod p) = T := congrArg Nat.cast hq
        simpa [Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, sq] using hcast
      linear_combination hq_z - (2 * (y : ZMod p) + 2 * (S - (x : ZMod p))) * hy_z
    have hroots := quad_at_most_two_roots (three_ne_zero_zmod hp3)
      (mk_quad x₁ y₁ hs₁ hq₁) (mk_quad x₂ y₂ hs₂ hq₂) (mk_quad x₃ y₃ hs₃ hq₃)
    have eq_of_x : ∀ {u v : ℕ × ℕ} {x y x' y' : ℕ},
        u ∈ unorderedSumReps (p1p2 p) s → v ∈ unorderedSumReps (p1p2 p) s →
        ((u.1 = p1Elem p x ∧ u.2 = p2Elem p y) ∨ (u.1 = p2Elem p y ∧ u.2 = p1Elem p x)) →
        ((v.1 = p1Elem p x' ∧ v.2 = p2Elem p y') ∨ (v.1 = p2Elem p y' ∧ v.2 = p1Elem p x')) →
        x < p → x' < p → x + y = x' + y' → (x : ZMod p) = (x' : ZMod p) → u = v := by
      intro u v x y x' y' hu hv hp_u hp_v hx hx' hxy hxz
      have hxx : x = x' := zmod_cast_eq_of_lt hx hx' hxz
      have hyy : y = y' := by omega
      subst hxx; subst hyy
      have hu_le := (Finset.mem_filter.mp hu).2.1
      have hv_le := (Finset.mem_filter.mp hv).2.1
      rcases hp_u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp_v with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Prod.ext (by rw [h1, h3]) (by rw [h2, h4])
      · exact Prod.ext (by omega) (by omega)
      · exact Prod.ext (by omega) (by omega)
      · exact Prod.ext (by rw [h1, h3]) (by rw [h2, h4])
    rcases hroots with h | h | h
    · exact h12 (eq_of_x hu₁ hu₂ hpair₁ hpair₂ hx₁ hx₂ (by omega) h)
    · exact h13 (eq_of_x hu₁ hu₃ hpair₁ hpair₃ hx₁ hx₃ (by omega) h)
    · exact h23 (eq_of_x hu₂ hu₃ hpair₂ hpair₃ hx₂ hx₃ (by omega) h)

/-! ### Uniformly bounded difference fibers: `diffCount (p1p2 p) d ≤ 4` for all `d ≥ 1` -/

lemma diff_decode {p a_lo b_lo a_hi b_hi d : ℕ}
    (ha : a_lo < 2 * p) (hb : b_lo < 2 * p)
    (heq : a_lo + 4 * p * a_hi + d = b_lo + 4 * p * b_hi) :
    ((b_lo : ℤ) - a_lo = ((d % (4 * p) : ℕ) : ℤ) ∧ (b_hi : ℤ) - a_hi = ((d / (4 * p) : ℕ) : ℤ)) ∨
    ((b_lo : ℤ) - a_lo = ((d % (4 * p) : ℕ) : ℤ) - 4 * p ∧ (b_hi : ℤ) - a_hi = ((d / (4 * p) : ℕ) : ℤ) + 1) := by
  have hp : 0 < 4 * p := by omega
  have hdiv : d = d % (4 * p) + 4 * p * (d / (4 * p)) := by
    have := Nat.mod_add_div d (4 * p); omega
  by_cases hle : a_lo ≤ b_lo
  · left
    have h1 : (b_lo - a_lo) + 4 * p * b_hi = d % (4 * p) + 4 * p * (a_hi + d / (4 * p)) := by
      have : 4 * p * (a_hi + d / (4 * p)) = 4 * p * a_hi + 4 * p * (d / (4 * p)) := by ring
      omega
    have hmod := congrArg (· % (4 * p)) h1
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (Nat.mod_lt d hp)] at hmod
    have hhi_mul : 4 * p * b_hi = 4 * p * (a_hi + d / (4 * p)) := by omega
    have hhi : b_hi = a_hi + d / (4 * p) := Nat.mul_left_cancel hp hhi_mul
    exact ⟨by rw [← hmod]; omega, by rw [hhi]; omega⟩
  · right
    have h1 : (4 * p + b_lo - a_lo) + 4 * p * b_hi =
        d % (4 * p) + 4 * p * (a_hi + d / (4 * p) + 1) := by
      have : 4 * p * (a_hi + d / (4 * p) + 1) = 4 * p * a_hi + 4 * p * (d / (4 * p)) + 4 * p := by ring
      omega
    have hmod := congrArg (· % (4 * p)) h1
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (Nat.mod_lt d hp)] at hmod
    have hhi_mul : 4 * p * b_hi = 4 * p * (a_hi + d / (4 * p) + 1) := by omega
    have hhi : b_hi = a_hi + d / (4 * p) + 1 := Nat.mul_left_cancel hp hhi_mul
    exact ⟨by rw [← hmod]; omega, by rw [hhi]; omega⟩

theorem p1p2_diffFiber_le_four {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) {d : ℕ} (hd : 1 ≤ d) :
    (diffFiber (p1p2 p) d).card ≤ 4 := by
  let F := diffFiber (p1p2 p) d
  let F11 := F.filter (fun ab => ab.1 ∈ p1Set p ∧ ab.2 ∈ p1Set p)
  let F22 := F.filter (fun ab => ab.1 ∈ p2Set p ∧ ab.2 ∈ p2Set p)
  let F12 := F.filter (fun ab => ab.1 ∈ p1Set p ∧ ab.2 ∈ p2Set p)
  let F21 := F.filter (fun ab => ab.1 ∈ p2Set p ∧ ab.2 ∈ p1Set p)
  have hcover : F ⊆ (F11 ∪ F22) ∪ (F12 ∪ F21) := by
    intro ab hab
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hab).1 with ⟨ha, hb⟩
    simp only [Finset.mem_union, Finset.mem_filter, F11, F22, F12, F21]
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact Or.inl (Or.inl ⟨hab, ha1, hb1⟩)
    · exact Or.inr (Or.inl ⟨hab, ha1, hb2⟩)
    · exact Or.inr (Or.inr ⟨hab, ha2, hb1⟩)
    · exact Or.inl (Or.inr ⟨hab, ha2, hb2⟩)
  have branch_unique : ∀ {a_lo b_lo a_hi b_hi a_lo' b_lo' a_hi' b_hi' : ℕ},
      a_lo < 2 * p → b_lo < 2 * p → a_lo' < 2 * p → b_lo' < 2 * p →
      a_lo + 4 * p * a_hi + d = b_lo + 4 * p * b_hi →
      a_lo' + 4 * p * a_hi' + d = b_lo' + 4 * p * b_hi' →
      (b_lo : ℤ) - a_lo = (b_lo' : ℤ) - a_lo' ∧ (b_hi : ℤ) - a_hi = (b_hi' : ℤ) - a_hi' := by
    intro a_lo b_lo a_hi b_hi a_lo' b_lo' a_hi' b_hi' ha hb ha' hb' heq heq'
    rcases diff_decode ha hb heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases diff_decode ha' hb' heq' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
    omega
  by_cases hde : d % 2 = 0
  · have h12 : F12 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hF, ha, hb⟩
      have heq := (Finset.mem_filter.mp hF).2
      rcases Finset.mem_image.mp ha with ⟨x, _, hax⟩
      rcases Finset.mem_image.mp hb with ⟨y, _, hby⟩
      have h1 := p1Elem_even p x; have h2 := p2Elem_odd p y; omega
    have h21 : F21 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hF, ha, hb⟩
      have heq := (Finset.mem_filter.mp hF).2
      rcases Finset.mem_image.mp ha with ⟨x, _, hax⟩
      rcases Finset.mem_image.mp hb with ⟨y, _, hby⟩
      have h1 := p2Elem_odd p x; have h2 := p1Elem_even p y; omega
    have h11 : F11.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      rcases Finset.mem_filter.mp hu with ⟨huF, hu1, hu2⟩
      rcases Finset.mem_filter.mp hv with ⟨hvF, hv1, hv2⟩
      have hequ := (Finset.mem_filter.mp huF).2
      have heqv := (Finset.mem_filter.mp hvF).2
      rcases Finset.mem_image.mp hu1 with ⟨x₁, hx₁, hux₁⟩
      rcases Finset.mem_image.mp hu2 with ⟨y₁, hy₁, huy₁⟩
      rcases Finset.mem_image.mp hv1 with ⟨x₂, hx₂, hvx₂⟩
      rcases Finset.mem_image.mp hv2 with ⟨y₂, hy₂, hvy₂⟩
      have hx₁' := Finset.mem_range.mp hx₁; have hy₁' := Finset.mem_range.mp hy₁
      have hx₂' := Finset.mem_range.mp hx₂; have hy₂' := Finset.mem_range.mp hy₂
      rw [← hux₁, ← huy₁] at hequ; rw [← hvx₂, ← hvy₂] at heqv
      obtain ⟨hlo, hhi⟩ := branch_unique (by omega) (by omega) (by omega) (by omega) hequ heqv
      have hdx : (y₁ : ZMod p) - x₁ = (y₂ : ZMod p) - x₂ := by
        have h : (y₁ : ℤ) - x₁ = (y₂ : ℤ) - x₂ := by omega
        simpa [Int.cast_sub, Int.cast_natCast] using congrArg (Int.cast (R := ZMod p)) h
      have hsq : (y₁ : ZMod p) ^ 2 - x₁ ^ 2 = (y₂ : ZMod p) ^ 2 - x₂ ^ 2 := by
        have hcast := congrArg (Int.cast (R := ZMod p)) hhi
        simpa [Int.cast_sub, Int.cast_natCast, ZMod.natCast_mod, sq] using hcast
      have hne : (y₁ : ZMod p) - x₁ ≠ 0 := by
        intro hz
        have hxy : y₁ = x₁ := zmod_cast_eq_of_lt hy₁' hx₁' (sub_eq_zero.mp hz)
        rw [hxy] at hequ; omega
      have hsum : (y₁ : ZMod p) + x₁ = y₂ + x₂ := by
        have hfac : ((y₁ : ZMod p) - x₁) * (((y₁ : ZMod p) + x₁) - (y₂ + x₂)) = 0 := by
          linear_combination hsq - (y₂ + x₂) * hdx
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
      have hx_z : (x₁ : ZMod p) = x₂ := by
        have h2x : (2 : ZMod p) * ((x₁ : ZMod p) - x₂) = 0 := by linear_combination hsum - hdx
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2x).resolve_left (two_ne_zero_zmod hp3))
      have hx : x₁ = x₂ := zmod_cast_eq_of_lt hx₁' hx₂' hx_z
      have hy : y₁ = y₂ := by omega
      exact Prod.ext (by rw [← hux₁, ← hvx₂, hx]) (by rw [← huy₁, ← hvy₂, hy])
    have h22 : F22.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      rcases Finset.mem_filter.mp hu with ⟨huF, hu1, hu2⟩
      rcases Finset.mem_filter.mp hv with ⟨hvF, hv1, hv2⟩
      have hequ := (Finset.mem_filter.mp huF).2
      have heqv := (Finset.mem_filter.mp hvF).2
      rcases Finset.mem_image.mp hu1 with ⟨x₁, hx₁, hux₁⟩
      rcases Finset.mem_image.mp hu2 with ⟨y₁, hy₁, huy₁⟩
      rcases Finset.mem_image.mp hv1 with ⟨x₂, hx₂, hvx₂⟩
      rcases Finset.mem_image.mp hv2 with ⟨y₂, hy₂, hvy₂⟩
      have hx₁' := Finset.mem_range.mp hx₁; have hy₁' := Finset.mem_range.mp hy₁
      have hx₂' := Finset.mem_range.mp hx₂; have hy₂' := Finset.mem_range.mp hy₂
      rw [← hux₁, ← huy₁] at hequ; rw [← hvx₂, ← hvy₂] at heqv
      obtain ⟨hlo, hhi⟩ := branch_unique (by omega) (by omega) (by omega) (by omega) hequ heqv
      have hdx : (y₁ : ZMod p) - x₁ = (y₂ : ZMod p) - x₂ := by
        have h : (y₁ : ℤ) - x₁ = (y₂ : ℤ) - x₂ := by omega
        simpa [Int.cast_sub, Int.cast_natCast] using congrArg (Int.cast (R := ZMod p)) h
      have hsq2 : (2 : ZMod p) * ((y₁ : ZMod p) ^ 2 - x₁ ^ 2 - (y₂ ^ 2 - x₂ ^ 2)) = 0 := by
        have hcast := congrArg (Int.cast (R := ZMod p)) hhi
        simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_mul,
          Nat.cast_ofNat] at hcast
        linear_combination hcast
      have hsq : (y₁ : ZMod p) ^ 2 - x₁ ^ 2 = y₂ ^ 2 - x₂ ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsq2).resolve_left (two_ne_zero_zmod hp3))
      have hne : (y₁ : ZMod p) - x₁ ≠ 0 := by
        intro hz
        have hxy : y₁ = x₁ := zmod_cast_eq_of_lt hy₁' hx₁' (sub_eq_zero.mp hz)
        rw [hxy] at hequ; omega
      have hsum : (y₁ : ZMod p) + x₁ = y₂ + x₂ := by
        have hfac : ((y₁ : ZMod p) - x₁) * (((y₁ : ZMod p) + x₁) - (y₂ + x₂)) = 0 := by
          linear_combination hsq - (y₂ + x₂) * hdx
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
      have hx_z : (x₁ : ZMod p) = x₂ := by
        have h2x : (2 : ZMod p) * ((x₁ : ZMod p) - x₂) = 0 := by linear_combination hsum - hdx
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2x).resolve_left (two_ne_zero_zmod hp3))
      have hx : x₁ = x₂ := zmod_cast_eq_of_lt hx₁' hx₂' hx_z
      have hy : y₁ = y₂ := by omega
      exact Prod.ext (by rw [← hux₁, ← hvx₂, hx]) (by rw [← huy₁, ← hvy₂, hy])
    calc F.card ≤ ((F11 ∪ F22) ∪ (F12 ∪ F21)).card := Finset.card_le_card hcover
      _ = (F11 ∪ F22).card := by rw [h12, h21, Finset.union_empty, Finset.union_empty]
      _ ≤ F11.card + F22.card := Finset.card_union_le F11 F22
      _ ≤ 4 := by omega
  · have h11 : F11 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hF, ha, hb⟩
      have heq := (Finset.mem_filter.mp hF).2
      rcases Finset.mem_image.mp ha with ⟨x, _, hax⟩
      rcases Finset.mem_image.mp hb with ⟨y, _, hby⟩
      have h1 := p1Elem_even p x; have h2 := p1Elem_even p y; omega
    have h22 : F22 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hF, ha, hb⟩
      have heq := (Finset.mem_filter.mp hF).2
      rcases Finset.mem_image.mp ha with ⟨x, _, hax⟩
      rcases Finset.mem_image.mp hb with ⟨y, _, hby⟩
      have h1 := p2Elem_odd p x; have h2 := p2Elem_odd p y; omega
    have h12 : F12.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12ne, h13ne, h23ne⟩ := Finset.two_lt_card.mp hgt
      have ext12 : ∀ u ∈ F12, ∃ x y, x < p ∧ y < p ∧ u.1 = p1Elem p x ∧ u.2 = p2Elem p y ∧
          p1Elem p x + d = p2Elem p y := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hF, h1, h2⟩
        rcases Finset.mem_image.mp h1 with ⟨x, hx, hux⟩
        rcases Finset.mem_image.mp h2 with ⟨y, hy, huy⟩
        have heq := (Finset.mem_filter.mp hF).2
        rw [← hux, ← huy] at heq
        exact ⟨x, y, Finset.mem_range.mp hx, Finset.mem_range.mp hy, hux.symm, huy.symm, heq⟩
      obtain ⟨x₁, y₁, hx₁, hy₁, hu₁1, hu₁2, heq₁⟩ := ext12 u₁ hu₁
      obtain ⟨x₂, y₂, hx₂, hy₂, hu₂1, hu₂2, heq₂⟩ := ext12 u₂ hu₂
      obtain ⟨x₃, y₃, hx₃, hy₃, hu₃1, hu₃2, heq₃⟩ := ext12 u₃ hu₃
      obtain ⟨hlo12, hhi12⟩ := branch_unique (by omega) (by omega) (by omega) (by omega) heq₁ heq₂
      obtain ⟨hlo13, hhi13⟩ := branch_unique (by omega) (by omega) (by omega) (by omega) heq₁ heq₃
      set Δ : ZMod p := (y₁ : ZMod p) - x₁
      set H : ZMod p := Int.cast ((((2 * y₁ * y₁) % p : ℕ) : ℤ) - (((x₁ * x₁) % p : ℕ) : ℤ))
      have mk_q : ∀ x y : ℕ, ((1 + 2 * y : ℤ) - (2 * x : ℤ) = (1 + 2 * y₁ : ℤ) - (2 * x₁ : ℤ)) →
          (((2 * y * y) % p : ℤ) - ((x * x) % p : ℤ) = ((2 * y₁ * y₁) % p : ℤ) - ((x₁ * x₁) % p : ℤ)) →
          (1 : ZMod p) * (x : ZMod p) ^ 2 + (4 * Δ) * (x : ZMod p) + (2 * Δ ^ 2 - H) = 0 := by
        intro x y hlo hhi
        have hy_z : (y : ZMod p) = (x : ZMod p) + Δ := by
          have h : (y : ℤ) - x = (y₁ : ℤ) - x₁ := by omega
          have hz : (y : ZMod p) - x = Δ := by
            simpa [Δ, Int.cast_sub, Int.cast_natCast] using congrArg (Int.cast (R := ZMod p)) h
          linear_combination hz
        have hhi_z : 2 * (y : ZMod p) ^ 2 - (x : ZMod p) ^ 2 = H := by
          have hcast := congrArg (Int.cast (R := ZMod p)) hhi
          simpa [H, Int.cast_sub, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_mul,
            Nat.cast_ofNat, mul_assoc, sq] using hcast
        linear_combination hhi_z - (2 * (y : ZMod p) + 2 * ((x : ZMod p) + Δ)) * hy_z
      have hr := quad_at_most_two_roots (one_ne_zero (α := ZMod p))
        (mk_q x₁ y₁ rfl rfl) (mk_q x₂ y₂ hlo12.symm hhi12.symm) (mk_q x₃ y₃ hlo13.symm hhi13.symm)
      rcases hr with h | h | h
      · have hx := zmod_cast_eq_of_lt hx₁ hx₂ h
        have hy : y₁ = y₂ := by omega
        exact h12ne (Prod.ext (by rw [hu₁1, hu₂1, hx]) (by rw [hu₁2, hu₂2, hy]))
      · have hx := zmod_cast_eq_of_lt hx₁ hx₃ h
        have hy : y₁ = y₃ := by omega
        exact h13ne (Prod.ext (by rw [hu₁1, hu₃1, hx]) (by rw [hu₁2, hu₃2, hy]))
      · have hx := zmod_cast_eq_of_lt hx₂ hx₃ h
        have hy : y₂ = y₃ := by omega
        exact h23ne (Prod.ext (by rw [hu₂1, hu₃1, hx]) (by rw [hu₂2, hu₃2, hy]))
    have h21 : F21.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12ne, h13ne, h23ne⟩ := Finset.two_lt_card.mp hgt
      have ext21 : ∀ u ∈ F21, ∃ x y, x < p ∧ y < p ∧ u.1 = p2Elem p x ∧ u.2 = p1Elem p y ∧
          p2Elem p x + d = p1Elem p y := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hF, h1, h2⟩
        rcases Finset.mem_image.mp h1 with ⟨x, hx, hux⟩
        rcases Finset.mem_image.mp h2 with ⟨y, hy, huy⟩
        have heq := (Finset.mem_filter.mp hF).2
        rw [← hux, ← huy] at heq
        exact ⟨x, y, Finset.mem_range.mp hx, Finset.mem_range.mp hy, hux.symm, huy.symm, heq⟩
      obtain ⟨x₁, y₁, hx₁, hy₁, hu₁1, hu₁2, heq₁⟩ := ext21 u₁ hu₁
      obtain ⟨x₂, y₂, hx₂, hy₂, hu₂1, hu₂2, heq₂⟩ := ext21 u₂ hu₂
      obtain ⟨x₃, y₃, hx₃, hy₃, hu₃1, hu₃2, heq₃⟩ := ext21 u₃ hu₃
      obtain ⟨hlo12, hhi12⟩ := branch_unique (by omega) (by omega) (by omega) (by omega) heq₁ heq₂
      obtain ⟨hlo13, hhi13⟩ := branch_unique (by omega) (by omega) (by omega) (by omega) heq₁ heq₃
      set Δ : ZMod p := (y₁ : ZMod p) - x₁
      set H : ZMod p := Int.cast ((((y₁ * y₁) % p : ℕ) : ℤ) - (((2 * x₁ * x₁) % p : ℕ) : ℤ))
      have mk_q : ∀ x y : ℕ, ((2 * y : ℤ) - (1 + 2 * x : ℤ) = (2 * y₁ : ℤ) - (1 + 2 * x₁ : ℤ)) →
          (((y * y) % p : ℤ) - ((2 * x * x) % p : ℤ) = ((y₁ * y₁) % p : ℤ) - ((2 * x₁ * x₁) % p : ℤ)) →
          (-1 : ZMod p) * (x : ZMod p) ^ 2 + (2 * Δ) * (x : ZMod p) + (Δ ^ 2 - H) = 0 := by
        intro x y hlo hhi
        have hy_z : (y : ZMod p) = (x : ZMod p) + Δ := by
          have h : (y : ℤ) - x = (y₁ : ℤ) - x₁ := by omega
          have hz : (y : ZMod p) - x = Δ := by
            simpa [Δ, Int.cast_sub, Int.cast_natCast] using congrArg (Int.cast (R := ZMod p)) h
          linear_combination hz
        have hhi_z : (y : ZMod p) ^ 2 - 2 * (x : ZMod p) ^ 2 = H := by
          have hcast := congrArg (Int.cast (R := ZMod p)) hhi
          simpa [H, Int.cast_sub, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_mul,
            Nat.cast_ofNat, mul_assoc, sq] using hcast
        linear_combination hhi_z - ((y : ZMod p) + ((x : ZMod p) + Δ)) * hy_z
      have hneg1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hr := quad_at_most_two_roots hneg1
        (mk_q x₁ y₁ rfl rfl) (mk_q x₂ y₂ hlo12.symm hhi12.symm) (mk_q x₃ y₃ hlo13.symm hhi13.symm)
      rcases hr with h | h | h
      · have hx := zmod_cast_eq_of_lt hx₁ hx₂ h
        have hy : y₁ = y₂ := by omega
        exact h12ne (Prod.ext (by rw [hu₁1, hu₂1, hx]) (by rw [hu₁2, hu₂2, hy]))
      · have hx := zmod_cast_eq_of_lt hx₁ hx₃ h
        have hy : y₁ = y₃ := by omega
        exact h13ne (Prod.ext (by rw [hu₁1, hu₃1, hx]) (by rw [hu₁2, hu₃2, hy]))
      · have hx := zmod_cast_eq_of_lt hx₂ hx₃ h
        have hy : y₂ = y₃ := by omega
        exact h23ne (Prod.ext (by rw [hu₂1, hu₃1, hx]) (by rw [hu₂2, hu₃2, hy]))
    calc F.card ≤ ((F11 ∪ F22) ∪ (F12 ∪ F21)).card := Finset.card_le_card hcover
      _ = (F12 ∪ F21).card := by rw [h11, h22, Finset.union_empty, Finset.empty_union]
      _ ≤ F12.card + F21.card := Finset.card_union_le F12 F21
      _ ≤ 4 := by omega

end Erdos158P1P2
