import Mathlib

/-!
# Erdős Problem #158 — Companion Lean 4 Formalization (`Erdos158Extensions.lean`)

Zero-`sorry` Lean 4 / Mathlib formalizations extending `Erdos158Fibers.lean`:
- **Theorem 6** (`product_multi_spike_sidon_partition_lb`): Exact Sidon partition-number
  lower bound for `mB + H`: if `B.card > (h - 1) * h.choose 2`, no coloring of `mB + H`
  with `k ≤ h - 1` colors makes every color class a Sidon (`B₂[1]`) set.
- **Theorem 7 (finite lower bound)** (`product_multi_spike_epair_lb`): Cleared-denominator
  lower bound `2 * ∑_{1 ≤ d < N} (N - d) * diffReps(mB + H, d) ≥ N * h.choose 2 * B.card`
  whenever `H ⊆ [0, m)` and `2 * m ≤ N`.
- **Theorem 5 (finite shift-averaged block-energy lemmas)** (`sidon_shift_energy_le` and
  `union_sidon_shift_energy_le`): For any finite Sidon set `B`, the shift-averaged block
  pair energy over `M` blocks of length `N` is bounded by `N * (N - 1)`, and for a union
  of `t` finite Sidon sets, the shift-averaged squared block count is bounded by
  `t^2 * N * (N - 1) + t * ∑_{i, t₀, ℓ} F_{i,ℓ}(t₀)`.
  (The full asymptotic `liminf` deduction via Abel summation and integral estimation
  in Theorem 5 remains on paper in `README.md`.)
-/

open Finset
open scoped BigOperators

namespace Erdos158Extensions

/-- Ordered non-decreasing sum representations `(a, b) ∈ A × A` with `a ≤ b` and `a + b = s`. -/
def sumReps (A : Finset ℤ) (s : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = s

/-- A finite set `A ⊆ ℤ` is Sidon (`B₂[1]`) if every sum has at most one representation. -/
def IsSidon (A : Finset ℤ) : Prop :=
  ∀ s : ℤ, (sumReps A s).card ≤ 1

/-- Ordered pairs `(a, b) ∈ A × A` with `b - a = d`. -/
def diffReps (A : Finset ℤ) (d : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun p => p.2 - p.1 = d

/-- Product set `mB + H = {m * b + h | b ∈ B, h ∈ H}`. -/
def prodSet (m : ℤ) (B H : Finset ℤ) : Finset ℤ :=
  (B ×ˢ H).image fun p => m * p.1 + p.2

/-- Number of elements of `A` in the half-open block `[t₀ + ℓ*N, t₀ + (ℓ+1)*N)`. -/
def blockCount (A : Finset ℤ) (N : ℕ) (t₀ ℓ : ℕ) : ℕ :=
  (A.filter fun a =>
    (t₀ : ℤ) + (ℓ : ℤ) * (N : ℤ) ≤ a ∧ a < (t₀ : ℤ) + ((ℓ : ℤ) + 1) * (N : ℤ)).card

/-! ### Theorem 6: Exact Sidon Partition Number Lower Bound for `mB + H` -/

/-- **Theorem 6 (Lower Bound):** If `m ≥ 1`, `H ⊆ [0, m)` has size `h`, and
    `B.card > (h - 1) * h.choose 2`, then no coloring `c : ℤ → Fin k` with `k ≤ h - 1`
    makes every color class of `prodSet m B H` a Sidon (`B₂[1]`) set. -/
theorem product_multi_spike_sidon_partition_lb
    {m : ℤ} (hm : 0 < m)
    {B H : Finset ℤ}
    (hH_range : ∀ h ∈ H, 0 ≤ h ∧ h < m)
    (hH_pos : 0 < H.card)
    {k : ℕ} (hk : k ≤ H.card - 1)
    (ht : (H.card - 1) * H.card.choose 2 < B.card)
    (c : ℤ → Fin k)
    (hSidon : ∀ i : Fin k, IsSidon ((prodSet m B H).filter fun x => c x = i)) :
    False := by
  -- Helper: two distinct rows cannot both host the same color `i` and column pair `h₁ < h₂`.
  have hcol_inj : ∀ (i : Fin k) (h₁ h₂ : ℤ), h₁ ∈ H → h₂ ∈ H → h₁ < h₂ →
      ∀ (b₁ b₂ : ℤ), b₁ ∈ B → b₂ ∈ B →
        c (m * b₁ + h₁) = i → c (m * b₁ + h₂) = i →
        c (m * b₂ + h₁) = i → c (m * b₂ + h₂) = i → b₁ = b₂ := by
    intro i h₁ h₂ hh₁ hh₂ hh_lt b₁ b₂ hb₁ hb₂ hc11 hc12 hc21 hc22
    by_contra hne
    have hmem : ∀ b ∈ B, ∀ h ∈ H, c (m * b + h) = i →
        m * b + h ∈ (prodSet m B H).filter fun x => c x = i := by
      intro b hb h hh hcb
      rw [mem_filter]
      exact ⟨mem_image.mpr ⟨(b, h), mem_product.mpr ⟨hb, hh⟩, rfl⟩, hcb⟩
    have hm11 := hmem b₁ hb₁ h₁ hh₁ hc11
    have hm12 := hmem b₁ hb₁ h₂ hh₂ hc12
    have hm21 := hmem b₂ hb₂ h₁ hh₁ hc21
    have hm22 := hmem b₂ hb₂ h₂ hh₂ hc22
    have hneq_elem : m * b₁ + h₁ ≠ m * b₂ + h₁ := by
      intro heq; apply hne; nlinarith
    have hmin_eq : ∀ u v : ℤ, u ∈ (prodSet m B H).filter (fun x => c x = i) →
        v ∈ (prodSet m B H).filter (fun x => c x = i) →
        (min u v, max u v) ∈ sumReps ((prodSet m B H).filter fun x => c x = i) (u + v) := by
      intro u v hu hv
      simp only [sumReps, mem_filter, mem_product]
      refine ⟨⟨?_, ?_⟩, min_le_max, by rw [min_add_max]⟩
      · rcases min_cases u v with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; exact mem_filter.mp hu
        · rw [h]; exact mem_filter.mp hv
      · rcases max_cases u v with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; exact mem_filter.mp hu
        · rw [h]; exact mem_filter.mp hv
    have hs_eq : (m * b₁ + h₁) + (m * b₂ + h₂) = (m * b₁ + h₂) + (m * b₂ + h₁) := by ring
    have hp1 := hmin_eq (m * b₁ + h₁) (m * b₂ + h₂) hm11 hm22
    have hp2 := hmin_eq (m * b₁ + h₂) (m * b₂ + h₁) hm12 hm21
    rw [← hs_eq] at hp2
    have hpair := card_le_one.mp (hSidon i _) _ hp1 _ hp2
    have hmin_eq_val := congrArg Prod.fst hpair
    have hr1 := hH_range h₁ hh₁
    have hr2 := hH_range h₂ hh₂
    rcases lt_or_gt_of_ne hne with hblt | hbgt
    · -- m*b₁ + h₁ < m*b₂ + h₁ < m*b₂ + h₂ and m*b₁ + h₁ < m*b₁ + h₂ < m*b₂ + h₁
      have h1 : m * b₁ + h₁ ≤ m * b₂ + h₂ := by nlinarith
      have h2 : m * b₁ + h₂ ≤ m * b₂ + h₁ := by nlinarith
      rw [min_eq_left h1, min_eq_left h2] at hmin_eq_val
      linarith
    · have h1 : m * b₂ + h₂ ≤ m * b₁ + h₁ := by nlinarith
      have h2 : m * b₂ + h₁ ≤ m * b₁ + h₂ := by nlinarith
      rw [min_eq_right h1, min_eq_right h2] at hmin_eq_val
      linarith
  -- Ordered pairs of distinct elements of H: `Hpairs` has size `H.card.choose 2`.
  let Hpairs : Finset (ℤ × ℤ) := (H ×ˢ H).filter fun p => p.1 < p.2
  have hHpairs_card : Hpairs.card = H.card.choose 2 := by
    have hbi : Hpairs.card = (H.powersetCard 2).card := by
      apply Finset.card_bij (fun p _ => ({p.1, p.2} : Finset ℤ))
      · intro p hp
        simp only [Hpairs, mem_filter, mem_product] at hp
        rw [mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> tauto
        · exact card_pair (ne_of_lt hp.2)
      · intro p hp q hq heq
        simp only [Hpairs, mem_filter, mem_product] at hp hq
        have hp1 : p.1 ∈ ({q.1, q.2} : Finset ℤ) := heq ▸ by simp
        have hp2 : p.2 ∈ ({q.1, q.2} : Finset ℤ) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hp1 hp2
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · exfalso; linarith
        · exact Prod.ext h1 h2
        · exfalso; linarith
        · exfalso; linarith
      · intro s hs
        rw [mem_powersetCard] at hs
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hs.2
        have hx : x ∈ H := hs.1 (by simp)
        have hy : y ∈ H := hs.1 (by simp)
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), by simp [Hpairs, hx, hy, hlt], rfl⟩
        · exact ⟨(y, x), by simp [Hpairs, hx, hy, hgt], by rw [pair_comm]⟩
    rw [hbi, card_powersetCard]
  -- Define bad rows: rows `b ∈ B` containing two distinct columns of the same color.
  let badRows : Finset ℤ :=
    B.filter fun b => ∃ p ∈ Hpairs, c (m * b + p.1) = c (m * b + p.2)
  have hbad_card : badRows.card ≤ k * Hpairs.card := by
    let T : Finset (Fin k × (ℤ × ℤ)) := univ ×ˢ Hpairs
    have hT_card : T.card = k * Hpairs.card := by
      simp [T, card_product]
    rw [← hT_card]
    -- Map each bad row `b` to a witness `(c (m*b+p.1), p)` in `T`.
    have hchoose : ∀ b ∈ badRows, ∃ t ∈ T, c (m * b + t.2.1) = t.1 ∧ c (m * b + t.2.2) = t.1 := by
      intro b hb
      simp only [badRows, mem_filter] at hb
      obtain ⟨p, hp, hceq⟩ := hb.2
      exact ⟨(c (m * b + p.1), p), by simp [T, hp], rfl, hceq.symm⟩
    classical
    -- Use `card_le_card_of_injOn` directly; handle `k = 0` separately.
    by_cases hk0 : k = 0
    · subst hk0
      have hbad_empty : badRows = ∅ := by
        ext b; simp only [badRows, mem_filter, notMem_empty, iff_false]
        intro ⟨_, p, _, _⟩
        exact Fin.elim0 (c (m * b + p.1))
      simp [hbad_empty]
    · refine Finset.card_le_card_of_injOn
        (fun b => if h : b ∈ badRows then (hchoose b h).choose else (⟨0, Nat.pos_of_ne_zero hk0⟩, (0, 0)))
        ?_ ?_
      · intro b hb
        simp only [mem_coe] at hb ⊢
        rw [dite_eq_left hb]
        exact (hchoose b hb).choose_spec.1
      · intro b₁ hb₁ b₂ hb₂ heq
        simp only [mem_coe] at hb₁ hb₂
        simp only [hb₁, hb₂, ↓reduceDIte] at heq
        have h1 := (hchoose b₁ hb₁).choose_spec
        have h2 := (hchoose b₂ hb₂).choose_spec
        have hp_mem : (hchoose b₁ hb₁).choose.2 ∈ Hpairs := (mem_product.mp h1.1).2
        simp only [Hpairs, mem_filter, mem_product] at hp_mem
        have hb1B : b₁ ∈ B := (mem_filter.mp hb₁).1
        have hb2B : b₂ ∈ B := (mem_filter.mp hb₂).1
        have hpair_eq : (hchoose b₁ hb₁).choose.2 = (hchoose b₂ hb₂).choose.2 := congrArg Prod.snd heq
        have hcol_eq : (hchoose b₁ hb₁).choose.1 = (hchoose b₂ hb₂).choose.1 := congrArg Prod.fst heq
        exact hcol_inj (hchoose b₁ hb₁).choose.1
          (hchoose b₁ hb₁).choose.2.1 (hchoose b₁ hb₁).choose.2.2
          hp_mem.1.1 hp_mem.1.2 hp_mem.2
          b₁ b₂ hb1B hb2B
          h1.2.1 h1.2.2
          (by rw [hpair_eq, h2.2.1, ← hcol_eq])
          (by rw [hpair_eq, h2.2.2, ← hcol_eq])
  -- Since `badRows.card ≤ k * C(h,2) ≤ (h-1)*C(h,2) < B.card`, some row `b*` is rainbow.
  have hlt : badRows.card < B.card := by
    calc badRows.card ≤ k * Hpairs.card := hbad_card
      _ = k * H.card.choose 2 := by rw [hHpairs_card]
      _ ≤ (H.card - 1) * H.card.choose 2 := Nat.mul_le_mul_right _ hk
      _ < B.card := ht
  have hne_sdiff : (B \ badRows).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hempty
    have hsub : B ⊆ badRows := sdiff_eq_empty_iff_subset.mp hempty
    exact absurd (card_le_card hsub) (not_le_of_gt hlt)
  obtain ⟨bstar, hbstar⟩ := hne_sdiff
  rw [mem_sdiff] at hbstar
  have hno_dup : ∀ h₁ ∈ H, ∀ h₂ ∈ H, c (m * bstar + h₁) = c (m * bstar + h₂) → h₁ = h₂ := by
    intro h₁ hh₁ h₂ hh₂ hceq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · apply hbstar.2
      exact mem_filter.mpr ⟨hbstar.1, (h₁, h₂), by simp [Hpairs, hh₁, hh₂, hlt'], hceq⟩
    · apply hbstar.2
      exact mem_filter.mpr ⟨hbstar.1, (h₂, h₁), by simp [Hpairs, hh₁, hh₂, hgt'], hceq.symm⟩
  -- Injectivity of `h ↦ c (m * bstar + h)` on `H` gives `H.card ≤ k`, contradicting `hk`.
  have hH_le_k : H.card ≤ k := by
    have := Finset.card_le_card_of_injOn (fun h => c (m * bstar + h))
      (fun _ _ => mem_univ _)
      (fun h₁ hh₁ h₂ hh₂ heq => hno_dup h₁ hh₁ h₂ hh₂ heq)
    simpa [Fintype.card_fin] using this
  omega

/-! ### Theorem 7: Exact Finite Lower Bound on `E_pair(N, M)` for `mB + H` -/

/-- **Theorem 7 (Exact Finite Lower Bound):** For `m ≥ 1`, `B : Finset ℤ`, `H ⊆ [0, m)`,
    and `2 * m ≤ N`, the cleared-denominator O'Bryant pair energy of `prodSet m B H` satisfies
    `2 * ∑_{1 ≤ d < N} (N - d) * (diffReps (prodSet m B H) d).card ≥ N * H.card.choose 2 * B.card`. -/
theorem product_multi_spike_epair_lb
    {m : ℤ} (hm : 0 < m)
    {B H : Finset ℤ}
    (hH_range : ∀ h ∈ H, 0 ≤ h ∧ h < m)
    {N : ℕ} (hN : 2 * m ≤ (N : ℤ)) :
    (N : ℤ) * (H.card.choose 2 : ℤ) * (B.card : ℤ) ≤
      2 * ∑ d ∈ Ico (1 : ℤ) (N : ℤ),
        ((N : ℤ) - d) * ((diffReps (prodSet m B H) d).card : ℤ) := by
  let Hpairs : Finset (ℤ × ℤ) := (H ×ˢ H).filter fun p => p.1 < p.2
  have hHpairs_card : Hpairs.card = H.card.choose 2 := by
    have hbi : Hpairs.card = (H.powersetCard 2).card := by
      apply Finset.card_bij (fun p _ => ({p.1, p.2} : Finset ℤ))
      · intro p hp
        simp only [Hpairs, mem_filter, mem_product] at hp
        rw [mem_powersetCard]
        refine ⟨?_, card_pair (ne_of_lt hp.2)⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> tauto
      · intro p hp q hq heq
        simp only [Hpairs, mem_filter, mem_product] at hp hq
        have hp1 : p.1 ∈ ({q.1, q.2} : Finset ℤ) := heq ▸ by simp
        have hp2 : p.2 ∈ ({q.1, q.2} : Finset ℤ) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hp1 hp2
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · exfalso; linarith
        · exact Prod.ext h1 h2
        · exfalso; linarith
        · exfalso; linarith
      · intro s hs
        rw [mem_powersetCard] at hs
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hs.2
        have hx : x ∈ H := hs.1 (by simp)
        have hy : y ∈ H := hs.1 (by simp)
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), by simp [Hpairs, hx, hy, hlt], rfl⟩
        · exact ⟨(y, x), by simp [Hpairs, hx, hy, hgt], by rw [pair_comm]⟩
    rw [hbi, card_powersetCard]
  -- Rewrite the RHS as a sum over all pairs `(x, y) ∈ prodSet × prodSet` with `1 ≤ y - x < N`.
  let W : Finset (ℤ × ℤ) := (prodSet m B H ×ˢ prodSet m B H).filter fun p =>
    1 ≤ p.2 - p.1 ∧ p.2 - p.1 < (N : ℤ)
  have hsum_eq :
      ∑ d ∈ Ico (1 : ℤ) (N : ℤ), ((N : ℤ) - d) * ((diffReps (prodSet m B H) d).card : ℤ) =
        ∑ p ∈ W, ((N : ℤ) - (p.2 - p.1)) := by
    have hinner : ∀ d ∈ Ico (1 : ℤ) (N : ℤ),
        ((N : ℤ) - d) * ((diffReps (prodSet m B H) d).card : ℤ) =
          ∑ p ∈ diffReps (prodSet m B H) d, ((N : ℤ) - (p.2 - p.1)) := by
      intro d _
      calc ((N : ℤ) - d) * ((diffReps (prodSet m B H) d).card : ℤ)
          = ∑ _p ∈ diffReps (prodSet m B H) d, ((N : ℤ) - d) := by
              simp [mul_comm, sub_mul]
        _ = ∑ p ∈ diffReps (prodSet m B H) d, ((N : ℤ) - (p.2 - p.1)) := by
              apply sum_congr rfl
              intro p hp
              have hd : p.2 - p.1 = d := (mem_filter.mp hp).2
              rw [hd]
    rw [sum_congr rfl hinner]
    rw [← sum_biUnion]
    · apply sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [W, diffReps, mem_biUnion, mem_Ico, mem_filter, mem_product]
      constructor
      · rintro ⟨d, ⟨hd1, hd2⟩, ⟨hp1, hp2⟩, rfl⟩
        exact ⟨⟨hp1, hp2⟩, hd1, hd2⟩
      · rintro ⟨⟨hp1, hp2⟩, hd1, hd2⟩
        exact ⟨p.2 - p.1, ⟨hd1, hd2⟩, ⟨hp1, hp2⟩, rfl⟩
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  rw [hsum_eq]
  -- Embed `B ×ˢ Hpairs` into `W` via `(b, (h₁, h₂)) ↦ (m*b + h₁, m*b + h₂)`.
  let intra : Finset (ℤ × ℤ) := (B ×ˢ Hpairs).image fun q => (m * q.1 + q.2.1, m * q.1 + q.2.2)
  have hintra_sub : intra ⊆ W := by
    intro p hp
    simp only [intra, mem_image, mem_product, Hpairs, mem_filter] at hp
    rcases hp with ⟨⟨b, ⟨h₁, h₂⟩⟩, ⟨hb, ⟨hh₁, hh₂⟩, hhlt⟩, rfl⟩
    have hr1 := hH_range h₁ hh₁
    have hr2 := hH_range h₂ hh₂
    simp only [W, mem_filter, mem_product]
    refine ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
    · exact mem_image.mpr ⟨(b, h₁), mem_product.mpr ⟨hb, hh₁⟩, rfl⟩
    · exact mem_image.mpr ⟨(b, h₂), mem_product.mpr ⟨hb, hh₂⟩, rfl⟩
  have hnonneg : ∀ p ∈ W, (0 : ℤ) ≤ (N : ℤ) - (p.2 - p.1) := by
    intro p hp
    have := (mem_filter.mp hp).2.2
    linarith
  have hge_intra : ∑ p ∈ intra, ((N : ℤ) - (p.2 - p.1)) ≤ ∑ p ∈ W, ((N : ℤ) - (p.2 - p.1)) :=
    sum_le_sum_of_subset_of_nonneg hintra_sub (fun p hp _ => hnonneg p hp)
  have hintra_lb : (N : ℤ) * (H.card.choose 2 : ℤ) * (B.card : ℤ) ≤
      2 * ∑ p ∈ intra, ((N : ℤ) - (p.2 - p.1)) := by
    have hcard_intra : intra.card = B.card * Hpairs.card := by
      rw [card_image_of_injOn]
      · simp [card_product]
      · intro x hx y hy heq
        simp only [mem_coe, mem_product, Hpairs, mem_filter] at hx hy
        have h1 : m * x.1 + x.2.1 = m * y.1 + y.2.1 := congrArg Prod.fst heq
        have h2 : m * x.1 + x.2.2 = m * y.1 + y.2.2 := congrArg Prod.snd heq
        have hxr1 := hH_range x.2.1 hx.2.1.1
        have hyr1 := hH_range y.2.1 hy.2.1.1
        have hbx : x.1 = y.1 := by
          have : m * (x.1 - y.1) = y.2.1 - x.2.1 := by linarith
          nlinarith
        have hh1 : x.2.1 = y.2.1 := by nlinarith
        have hh2 : x.2.2 = y.2.2 := by nlinarith
        exact Prod.ext hbx (Prod.ext hh1 hh2)
    have hterm : ∀ p ∈ intra, (N : ℤ) ≤ 2 * ((N : ℤ) - (p.2 - p.1)) := by
      intro p hp
      simp only [intra, mem_image, mem_product, Hpairs, mem_filter] at hp
      rcases hp with ⟨⟨b, ⟨h₁, h₂⟩⟩, ⟨_, ⟨hh₁, hh₂⟩, _⟩, rfl⟩
      have hr1 := hH_range h₁ hh₁
      have hr2 := hH_range h₂ hh₂
      linarith
    calc (N : ℤ) * (H.card.choose 2 : ℤ) * (B.card : ℤ)
        = (intra.card : ℤ) * (N : ℤ) := by
            rw [hcard_intra, hHpairs_card]; push_cast; ring
      _ = ∑ _p ∈ intra, (N : ℤ) := by simp
      _ ≤ ∑ p ∈ intra, 2 * ((N : ℤ) - (p.2 - p.1)) := sum_le_sum hterm
      _ = 2 * ∑ p ∈ intra, ((N : ℤ) - (p.2 - p.1)) := by rw [← mul_sum]
  linarith

/-! ### Theorem 5 (Finite Core): Shift-Averaged Block Energy Bounds -/

/-- Exact counting bound for a single positive difference `d ∈ [1, N)`:
    for a fixed pair `a < b` with `b - a = d`, the number of shift/block indices
    `(t₀, ℓ) ∈ range N × range M` placing both `a` and `b` in `[t₀ + ℓ*N, t₀ + (ℓ+1)*N)`
    is at most `N - d`. -/
lemma pair_in_same_block_card_le
    {N M : ℕ} {a b : ℤ} (hab : a < b) (hdiff : b - a < (N : ℤ)) :
    ((range N ×ˢ range M).filter fun p =>
      (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) ≤ a ∧
      b < (p.1 : ℤ) + ((p.2 : ℤ) + 1) * (N : ℤ)).card ≤ N - (b - a).toNat := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by linarith
  -- For any valid `(t₀, ℓ)`, the residue `r = (a - (t₀ + ℓ*N))` lies in `[0, N - (b-a))`
  -- and uniquely determines `(t₀, ℓ)` via `a - r = t₀ + ℓ*N` (Euclidean division by `N`).
  let f : ℕ × ℕ → ℤ := fun p => a - ((p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ))
  have hsub : ((range N ×ˢ range M).filter fun p =>
      (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) ≤ a ∧
      b < (p.1 : ℤ) + ((p.2 : ℤ) + 1) * (N : ℤ)).image f ⊆ Ico (0 : ℤ) ((N : ℤ) - (b - a)) := by
    intro r hr
    simp only [mem_image, mem_filter, mem_product, mem_range, f] at hr
    rcases hr with ⟨⟨t₀, ℓ⟩, ⟨_, ha, hb⟩, rfl⟩
    simp only [mem_Ico]
    constructor <;> linarith
  have hinj : Set.InjOn f ↑((range N ×ˢ range M).filter fun p =>
      (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) ≤ a ∧
      b < (p.1 : ℤ) + ((p.2 : ℤ) + 1) * (N : ℤ)) := by
    intro p hp q hq heq
    simp only [mem_coe, mem_filter, mem_product, mem_range] at hp hq
    simp only [f] at heq
    have hsum : (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) = (q.1 : ℤ) + (q.2 : ℤ) * (N : ℤ) := by linarith
    have hp1_lt : (p.1 : ℤ) < (N : ℤ) := by exact_mod_cast hp.1.1
    have hq1_lt : (q.1 : ℤ) < (N : ℤ) := by exact_mod_cast hq.1.1
    have hp1_nn : (0 : ℤ) ≤ (p.1 : ℤ) := by positivity
    have hq1_nn : (0 : ℤ) ≤ (q.1 : ℤ) := by positivity
    have hℓ_eq : (p.2 : ℤ) = (q.2 : ℤ) := by nlinarith
    have ht_eq : (p.1 : ℤ) = (q.1 : ℤ) := by nlinarith
    exact Prod.ext (by exact_mod_cast ht_eq) (by exact_mod_cast hℓ_eq)
  have hle := card_le_card hsub
  rw [card_image_of_injOn hinj] at hle
  have hIco : (Ico (0 : ℤ) ((N : ℤ) - (b - a))).card = N - (b - a).toNat := by
    rw [Int.card_Ico]
    omega
  rw [hIco] at hle
  exact hle

/-- **Theorem 5 (Single-Sidon Shift-Averaged Pair Energy Bound):**
    For any finite Sidon set `B ⊆ ℤ` and any `N, M : ℕ`,
    `∑_{t₀ < N} ∑_{ℓ < M} F_ℓ(t₀) * (F_ℓ(t₀) - 1) ≤ N * (N - 1)`. -/
theorem sidon_shift_energy_le
    {B : Finset ℤ} (hB : IsSidon B) (N M : ℕ) :
    ∑ t₀ ∈ range N, ∑ ℓ ∈ range M,
      blockCount B N t₀ ℓ * (blockCount B N t₀ ℓ - 1) ≤ N * (N - 1) := by
  -- For a Sidon set, each positive difference `d` has at most 1 ordered pair `a < b` with `b - a = d`.
  have hdiff_le_one : ∀ d : ℤ, 0 < d → (diffReps B d).card ≤ 1 := by
    intro d hd
    rw [card_le_one]
    intro p hp q hq
    simp only [diffReps, mem_filter, mem_product] at hp hq
    have hpa : p.1 ∈ B := hp.1.1
    have hpb : p.2 ∈ B := hp.1.2
    have hqa : q.1 ∈ B := hq.1.1
    have hqb : q.2 ∈ B := hq.1.2
    have hp_d : p.2 - p.1 = d := hp.2
    have hq_d : q.2 - q.1 = d := hq.2
    have hs : p.1 + q.2 = q.1 + p.2 := by linarith
    have hmin_in : ∀ u v : ℤ, u ∈ B → v ∈ B → (min u v, max u v) ∈ sumReps B (u + v) := by
      intro u v hu hv
      simp only [sumReps, mem_filter, mem_product]
      refine ⟨⟨?_, ?_⟩, min_le_max, by rw [min_add_max]⟩
      · rcases min_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu, hv]
      · rcases max_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hu, hv]
    have h1 := hmin_in p.1 q.2 hpa hqb
    have h2 := hmin_in q.1 p.2 hqa hpb
    rw [← hs] at h2
    have hpair := card_le_one.mp (hB _) _ h1 _ h2
    have hfst := congrArg Prod.fst hpair
    rcases le_total p.1 q.2 with h1 | h1 <;> rcases le_total q.1 p.2 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2] at hfst; exact Prod.ext hfst (by linarith)
    · rw [min_eq_left h1, min_eq_right h2] at hfst; linarith
    · rw [min_eq_right h1, min_eq_left h2] at hfst; linarith
    · linarith
  -- Express `F*(F-1)` as the number of ordered distinct pairs in the same block.
  let blockSet (t₀ ℓ : ℕ) : Finset ℤ :=
    B.filter fun a => (t₀ : ℤ) + (ℓ : ℤ) * (N : ℤ) ≤ a ∧ a < (t₀ : ℤ) + ((ℓ : ℤ) + 1) * (N : ℤ)
  have hF_pairs : ∀ t₀ ℓ : ℕ,
      blockCount B N t₀ ℓ * (blockCount B N t₀ ℓ - 1) =
        2 * (((blockSet t₀ ℓ) ×ˢ (blockSet t₀ ℓ)).filter fun q => q.1 < q.2).card := by
    intro t₀ ℓ
    let S := blockSet t₀ ℓ
    change S.card * (S.card - 1) = 2 * ((S ×ˢ S).filter fun q => q.1 < q.2).card
    have hsplit : (S.offDiag).card =
        ((S ×ˢ S).filter fun q => q.1 < q.2).card +
        ((S ×ˢ S).filter fun q => q.2 < q.1).card := by
      have hunion : S.offDiag =
          ((S ×ˢ S).filter fun q => q.1 < q.2) ∪ ((S ×ˢ S).filter fun q => q.2 < q.1) := by
        ext q
        simp only [mem_offDiag, mem_union, mem_filter, mem_product]
        constructor
        · rintro ⟨h1, h2, hne⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
          · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
        · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hgt⟩)
          · exact ⟨h1, h2, ne_of_lt hlt⟩
          · exact ⟨h1, h2, ne_of_gt hgt⟩
      rw [hunion, card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro q h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      linarith
    have hsymm : ((S ×ˢ S).filter fun q => q.2 < q.1).card =
        ((S ×ˢ S).filter fun q => q.1 < q.2).card := by
      apply Finset.card_bij (fun q _ => (q.2, q.1))
      · intro q hq; simp only [mem_filter, mem_product] at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
      · intro p _ q _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro q hq; simp only [mem_filter, mem_product] at hq
        exact ⟨(q.2, q.1), by simp [hq.1.2, hq.1.1, hq.2], rfl⟩
    have hoff : S.offDiag.card = S.card * (S.card - 1) := by
      rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    omega
  -- Sum over `(t₀, ℓ)` and swap summation with ordered pairs `(a, b) ∈ B ×ˢ B, 1 ≤ b - a < N`.
  let P : Finset (ℤ × ℤ) := (B ×ˢ B).filter fun q => 1 ≤ q.2 - q.1 ∧ q.2 - q.1 < (N : ℤ)
  have hswap :
      ∑ t₀ ∈ range N, ∑ ℓ ∈ range M,
          (((blockSet t₀ ℓ) ×ˢ (blockSet t₀ ℓ)).filter fun q => q.1 < q.2).card =
        ∑ q ∈ P, ((range N ×ˢ range M).filter fun p =>
          (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) ≤ q.1 ∧
          q.2 < (p.1 : ℤ) + ((p.2 : ℤ) + 1) * (N : ℤ)).card := by
    rw [← sum_product']
    simp_rw [card_eq_sum_ones]
    trans ∑ p ∈ range N ×ˢ range M, ∑ q ∈ P,
        if (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) ≤ q.1 ∧
           q.2 < (p.1 : ℤ) + ((p.2 : ℤ) + 1) * (N : ℤ)
        then 1 else 0
    · apply sum_congr rfl
      intro p _
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext q
      simp only [blockSet, P, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hq1B, hq1l, hq1u⟩, ⟨hq2B, hq2l, hq2u⟩⟩, hlt⟩
        exact ⟨⟨⟨hq1B, hq2B⟩, by linarith, by nlinarith⟩, hq1l, hq2u⟩
      · rintro ⟨⟨⟨hq1B, hq2B⟩, h1, _⟩, hq1l, hq2u⟩
        exact ⟨⟨⟨hq1B, hq1l, by nlinarith⟩, ⟨hq2B, by nlinarith, hq2u⟩⟩, by linarith⟩
    · rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [← sum_filter]
  have hcalc : ∑ t₀ ∈ range N, ∑ ℓ ∈ range M,
        blockCount B N t₀ ℓ * (blockCount B N t₀ ℓ - 1) =
      2 * ∑ q ∈ P, ((range N ×ˢ range M).filter fun p =>
        (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) ≤ q.1 ∧
        q.2 < (p.1 : ℤ) + ((p.2 : ℤ) + 1) * (N : ℤ)).card := by
    simp_rw [hF_pairs, ← mul_sum]
    rw [hswap]
  rw [hcalc]
  -- Bound each pair `q` by `N - (q.2 - q.1).toNat` and use injectivity of `q ↦ q.2 - q.1` on `P`.
  have hbound_pairs :
      ∑ q ∈ P, ((range N ×ˢ range M).filter fun p =>
        (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) ≤ q.1 ∧
        q.2 < (p.1 : ℤ) + ((p.2 : ℤ) + 1) * (N : ℤ)).card ≤
      ∑ d ∈ Ico (1 : ℤ) (N : ℤ), (N - d.toNat) := by
    have hstep1 :
        ∑ q ∈ P, ((range N ×ˢ range M).filter fun p =>
          (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) ≤ q.1 ∧
          q.2 < (p.1 : ℤ) + ((p.2 : ℤ) + 1) * (N : ℤ)).card ≤
        ∑ q ∈ P, (N - (q.2 - q.1).toNat) := by
      apply sum_le_sum
      intro q hq
      have hq' := (mem_filter.mp hq).2
      exact pair_in_same_block_card_le (by linarith) hq'.2
    refine le_trans hstep1 ?_
    have hsub_img : P.image (fun q => q.2 - q.1) ⊆ Ico (1 : ℤ) (N : ℤ) := by
      intro d hd
      simp only [mem_image, P, mem_filter] at hd
      rcases hd with ⟨q, ⟨_, h1, h2⟩, rfl⟩
      exact mem_Ico.mpr ⟨h1, h2⟩
    have hinj_d : Set.InjOn (fun q : ℤ × ℤ => q.2 - q.1) ↑P := by
      intro p hp q hq heq
      simp only [mem_coe, P, mem_filter, mem_product] at hp hq
      have hpos : 0 < p.2 - p.1 := by linarith
      have hp_d : p ∈ diffReps B (p.2 - p.1) := by
        simp only [diffReps, mem_filter, mem_product]; exact ⟨hp.1, trivial⟩
      have hq_d : q ∈ diffReps B (p.2 - p.1) := by
        simp only [diffReps, mem_filter, mem_product]; exact ⟨hq.1, heq.symm⟩
      exact card_le_one.mp (hdiff_le_one _ hpos) p hp_d q hq_d
    have heq_sum : ∑ q ∈ P, (N - (q.2 - q.1).toNat) =
        ∑ d ∈ P.image (fun q => q.2 - q.1), (N - d.toNat) := by
      rw [sum_image hinj_d]
    rw [heq_sum]
    exact sum_le_sum_of_subset hsub_img
  -- Evaluate `2 * ∑_{d=1}^{N-1} (N - d) = N * (N - 1)`.
  have htri : 2 * ∑ d ∈ Ico (1 : ℤ) (N : ℤ), (N - d.toNat) = N * (N - 1) := by
    cases N with
    | zero => simp
    | succ n =>
      have hbij : ∑ d ∈ Ico (1 : ℤ) ((n + 1 : ℕ) : ℤ), ((n + 1) - d.toNat) =
          ∑ k ∈ range n, (k + 1) := by
        apply Finset.sum_bij (fun d _ => n - d.toNat)
        · intro d hd; simp only [mem_Ico] at hd; simp only [mem_range]; omega
        · intro d₁ hd₁ d₂ hd₂ heq; simp only [mem_Ico] at hd₁ hd₂; omega
        · intro k hk; simp only [mem_range] at hk
          exact ⟨(n - k : ℤ), by simp only [mem_Ico]; omega, by omega⟩
        · intro d hd; simp only [mem_Ico] at hd; omega
      rw [hbij]
      have hgauss := Finset.sum_range_id_mul_two (n + 1)
      rw [Finset.sum_range_succ'] at hgauss
      simpa [mul_comm] using hgauss
  calc 2 * ∑ q ∈ P, ((range N ×ˢ range M).filter fun p =>
          (p.1 : ℤ) + (p.2 : ℤ) * (N : ℤ) ≤ q.1 ∧
          q.2 < (p.1 : ℤ) + ((p.2 : ℤ) + 1) * (N : ℤ)).card
      ≤ 2 * ∑ d ∈ Ico (1 : ℤ) (N : ℤ), (N - d.toNat) := Nat.mul_le_mul_left 2 hbound_pairs
    _ = N * (N - 1) := htri

/-- **Theorem 5 (Finite-Union Shift-Averaged Squared Block Count Bound):**
    If `A = ⋃_{i : Fin t} B_i` is a union of `t` finite Sidon sets, then
    `∑_{t₀ < N} ∑_{ℓ < M} (blockCount A N t₀ ℓ)^2 ≤ t^2 * N * (N - 1) + t * ∑_{i, t₀, ℓ} blockCount (B_i) N t₀ ℓ`. -/
theorem union_sidon_shift_energy_le
    {t : ℕ} (B : Fin t → Finset ℤ)
    (hB : ∀ i : Fin t, IsSidon (B i)) (N M : ℕ) :
    ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, (blockCount (univ.biUnion B) N t₀ ℓ) ^ 2 ≤
      t ^ 2 * (N * (N - 1)) +
        t * ∑ i : Fin t, ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, blockCount (B i) N t₀ ℓ := by
  have hsq_le : ∀ t₀ ℓ : ℕ,
      (blockCount (univ.biUnion B) N t₀ ℓ) ^ 2 ≤
        t * ∑ i : Fin t, (blockCount (B i) N t₀ ℓ) ^ 2 := by
    intro t₀ ℓ
    have hsub : blockCount (univ.biUnion B) N t₀ ℓ ≤ ∑ i : Fin t, blockCount (B i) N t₀ ℓ := by
      unfold blockCount
      have hfilt : (univ.biUnion B).filter (fun a =>
          (t₀ : ℤ) + (ℓ : ℤ) * (N : ℤ) ≤ a ∧ a < (t₀ : ℤ) + ((ℓ : ℤ) + 1) * (N : ℤ)) =
        univ.biUnion fun i => (B i).filter (fun a =>
          (t₀ : ℤ) + (ℓ : ℤ) * (N : ℤ) ≤ a ∧ a < (t₀ : ℤ) + ((ℓ : ℤ) + 1) * (N : ℤ)) := by
        ext a; simp [mem_filter, mem_biUnion]
      rw [hfilt]
      exact card_biUnion_le
    have hcs : (∑ i : Fin t, blockCount (B i) N t₀ ℓ) ^ 2 ≤
        t * ∑ i : Fin t, (blockCount (B i) N t₀ ℓ) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin t)))
        (f := fun i => blockCount (B i) N t₀ ℓ)
      simpa [Fintype.card_fin] using this
    exact le_trans (Nat.pow_le_pow_left hsub 2) hcs
  have hstep1 :
      ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, (blockCount (univ.biUnion B) N t₀ ℓ) ^ 2 ≤
        t * ∑ i : Fin t, ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, (blockCount (B i) N t₀ ℓ) ^ 2 := by
    calc ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, (blockCount (univ.biUnion B) N t₀ ℓ) ^ 2
        ≤ ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, t * ∑ i : Fin t, (blockCount (B i) N t₀ ℓ) ^ 2 := by
            apply sum_le_sum; intro t₀ _; apply sum_le_sum; intro ℓ _; exact hsq_le t₀ ℓ
      _ = t * ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, ∑ i : Fin t, (blockCount (B i) N t₀ ℓ) ^ 2 := by
            simp_rw [← mul_sum]
      _ = t * ∑ i : Fin t, ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, (blockCount (B i) N t₀ ℓ) ^ 2 := by
            congr 1
            calc ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, ∑ i : Fin t, (blockCount (B i) N t₀ ℓ) ^ 2
                = ∑ t₀ ∈ range N, ∑ i : Fin t, ∑ ℓ ∈ range M, (blockCount (B i) N t₀ ℓ) ^ 2 := by
                    apply sum_congr rfl; intro t₀ _; rw [sum_comm]
              _ = ∑ i : Fin t, ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, (blockCount (B i) N t₀ ℓ) ^ 2 := by
                    rw [sum_comm]
  have hsplit_sq : ∀ x : ℕ, x ^ 2 = x * (x - 1) + x := by
    intro x; cases x with | zero => simp | succ n => simp [pow_two]; ring
  have hcomp : ∀ i : Fin t,
      ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, (blockCount (B i) N t₀ ℓ) ^ 2 ≤
        N * (N - 1) + ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, blockCount (B i) N t₀ ℓ := by
    intro i
    simp_rw [hsplit_sq, sum_add_distrib]
    exact Nat.add_le_add_right (sidon_shift_energy_le (hB i) N M) _
  calc ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, (blockCount (univ.biUnion B) N t₀ ℓ) ^ 2
      ≤ t * ∑ i : Fin t, ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, (blockCount (B i) N t₀ ℓ) ^ 2 := hstep1
    _ ≤ t * ∑ i : Fin t, (N * (N - 1) + ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, blockCount (B i) N t₀ ℓ) := by
          apply Nat.mul_le_mul_left; exact sum_le_sum fun i _ => hcomp i
    _ = t ^ 2 * (N * (N - 1)) +
          t * ∑ i : Fin t, ∑ t₀ ∈ range N, ∑ ℓ ∈ range M, blockCount (B i) N t₀ ℓ := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_add]
          ring

/-! ### Theorem 9: Sublinear Maximum Sidon Subset Bound for `mB + H` -/

/-- **Theorem 9 (Maximum Sidon Subset Upper Bound):** For `m > 0`, `H ⊆ [0, m)`,
    and any Sidon (`B₂[1]`) subset `S ⊆ prodSet m B H`, we have the exact
    cleared-denominator bound
    `(S.card - B.card) ^ 2 ≤ B.card * H.card * (H.card - 1)`.
    Taking square roots yields `|S| ≤ |B| + |H| * √|B|`. -/
theorem product_multi_spike_sidon_subset_ub
    {m : ℤ} (hm : 0 < m)
    {B H S : Finset ℤ}
    (hH_range : ∀ h ∈ H, 0 ≤ h ∧ h < m)
    (hS_sub : S ⊆ prodSet m B H)
    (hS_sidon : IsSidon S) :
    (S.card - B.card) ^ 2 ≤ B.card * H.card * (H.card - 1) := by
  let rowCount : ℤ → ℕ := fun b => (H.filter fun h => m * b + h ∈ S).card
  let Hpairs : Finset (ℤ × ℤ) := (H ×ˢ H).filter fun p => p.1 < p.2
  have hHpairs_card : Hpairs.card = H.card.choose 2 := by
    have hbi : Hpairs.card = (H.powersetCard 2).card := by
      apply Finset.card_bij (fun p _ => ({p.1, p.2} : Finset ℤ))
      · intro p hp
        simp only [Hpairs, mem_filter, mem_product] at hp
        rw [mem_powersetCard]
        refine ⟨?_, card_pair (ne_of_lt hp.2)⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> tauto
      · intro p hp q hq heq
        simp only [Hpairs, mem_filter, mem_product] at hp hq
        have hp1 : p.1 ∈ ({q.1, q.2} : Finset ℤ) := heq ▸ by simp
        have hp2 : p.2 ∈ ({q.1, q.2} : Finset ℤ) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hp1 hp2
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · exfalso; linarith
        · exact Prod.ext h1 h2
        · exfalso; linarith
        · exfalso; linarith
      · intro s hs
        rw [mem_powersetCard] at hs
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hs.2
        have hx : x ∈ H := hs.1 (by simp)
        have hy : y ∈ H := hs.1 (by simp)
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), by simp [Hpairs, hx, hy, hlt], rfl⟩
        · exact ⟨(y, x), by simp [Hpairs, hx, hy, hgt], by rw [pair_comm]⟩
    rw [hbi, card_powersetCard]
  -- 1. `S.card = ∑ b ∈ B, rowCount b`
  have hScard : S.card = ∑ b ∈ B, rowCount b := by
    have hEq : S = B.biUnion fun b => (H.filter fun h => m * b + h ∈ S).image (fun h => m * b + h) := by
      ext x
      simp only [mem_biUnion, mem_image, mem_filter]
      constructor
      · intro hx
        have hxp := hS_sub hx
        simp only [prodSet, mem_image, mem_product] at hxp
        rcases hxp with ⟨⟨b, h⟩, ⟨hb, hh⟩, rfl⟩
        exact ⟨b, hb, h, ⟨hh, hx⟩, rfl⟩
      · rintro ⟨b, _, h, ⟨_, hx⟩, rfl⟩
        exact hx
    conv_lhs => rw [hEq]
    rw [card_biUnion]
    · apply sum_congr rfl
      intro b _
      rw [card_image_of_injective _ (fun _ _ heq => by linarith)]
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_image, mem_filter] at hx1 hx2
      rcases hx1 with ⟨h1, ⟨hh1, _⟩, rfl⟩
      rcases hx2 with ⟨h2, ⟨hh2, _⟩, heq⟩
      have hr1 := hH_range h1 hh1
      have hr2 := hH_range h2 hh2
      have : b₁ = b₂ := by nlinarith
      exact hne this
  -- 2. Rectangle uniqueness: two distinct rows cannot both host the same pair `h₁ < h₂` in `S`.
  have hrow_unique : ∀ (p : ℤ × ℤ), p ∈ Hpairs →
      ∀ b₁ ∈ B, ∀ b₂ ∈ B,
        m * b₁ + p.1 ∈ S → m * b₁ + p.2 ∈ S →
        m * b₂ + p.1 ∈ S → m * b₂ + p.2 ∈ S → b₁ = b₂ := by
    intro p hp b₁ _ b₂ _ hm11 hm12 hm21 hm22
    simp only [Hpairs, mem_filter, mem_product] at hp
    by_contra hne
    have hmin_in : ∀ u v : ℤ, u ∈ S → v ∈ S → (min u v, max u v) ∈ sumReps S (u + v) := by
      intro u v hu hv
      simp only [sumReps, mem_filter, mem_product]
      refine ⟨⟨?_, ?_⟩, min_le_max, by rw [min_add_max]⟩
      · rcases min_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> [rw [h]; rw [h]] <;> assumption
      · rcases max_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> [rw [h]; rw [h]] <;> assumption
    have hs_eq : (m * b₁ + p.1) + (m * b₂ + p.2) = (m * b₁ + p.2) + (m * b₂ + p.1) := by ring
    have hp1 := hmin_in (m * b₁ + p.1) (m * b₂ + p.2) hm11 hm22
    have hp2 := hmin_in (m * b₁ + p.2) (m * b₂ + p.1) hm12 hm21
    rw [← hs_eq] at hp2
    have hfst := congrArg Prod.fst (card_le_one.mp (hS_sidon _) _ hp1 _ hp2)
    have hr1 := hH_range p.1 hp.1.1
    have hr2 := hH_range p.2 hp.1.2
    rcases lt_or_gt_of_ne hne with hblt | hbgt
    · have h1 : m * b₁ + p.1 ≤ m * b₂ + p.2 := by nlinarith
      have h2 : m * b₁ + p.2 ≤ m * b₂ + p.1 := by nlinarith
      rw [min_eq_left h1, min_eq_left h2] at hfst
      linarith
    · have h1 : m * b₂ + p.2 ≤ m * b₁ + p.1 := by nlinarith
      have h2 : m * b₂ + p.1 ≤ m * b₁ + p.2 := by nlinarith
      rw [min_eq_right h1, min_eq_right h2] at hfst
      linarith
  -- 3. `∑ b ∈ B, rowCount b * (rowCount b - 1) ≤ H.card * (H.card - 1)`
  let rowPairs : ℤ → Finset (ℤ × ℤ) := fun b =>
    let R := H.filter fun h => m * b + h ∈ S
    (R ×ˢ R).filter fun p => p.1 < p.2
  have hrow_card : ∀ b : ℤ,
      rowCount b * (rowCount b - 1) = 2 * (rowPairs b).card := by
    intro b
    let R := H.filter fun h => m * b + h ∈ S
    change R.card * (R.card - 1) = 2 * ((R ×ˢ R).filter fun p => p.1 < p.2).card
    have hsplit : R.offDiag.card =
        ((R ×ˢ R).filter fun p => p.1 < p.2).card +
        ((R ×ˢ R).filter fun p => p.2 < p.1).card := by
      have hunion : R.offDiag =
          ((R ×ˢ R).filter fun p => p.1 < p.2) ∪ ((R ×ˢ R).filter fun p => p.2 < p.1) := by
        ext q
        simp only [mem_offDiag, mem_union, mem_filter, mem_product]
        constructor
        · rintro ⟨h1, h2, hne⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
          · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
        · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hgt⟩)
          · exact ⟨h1, h2, ne_of_lt hlt⟩
          · exact ⟨h1, h2, ne_of_gt hgt⟩
      rw [hunion, card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro q h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      linarith
    have hsymm : ((R ×ˢ R).filter fun p => p.2 < p.1).card =
        ((R ×ˢ R).filter fun p => p.1 < p.2).card := by
      apply Finset.card_bij (fun q _ => (q.2, q.1))
      · intro q hq; simp only [mem_filter, mem_product] at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
      · intro p _ q _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro q hq; simp only [mem_filter, mem_product] at hq
        exact ⟨(q.2, q.1), by simp [hq.1.2, hq.1.1, hq.2], rfl⟩
    have hoff : R.offDiag.card = R.card * (R.card - 1) := by
      rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    omega
  have hsum_pairs_le : ∑ b ∈ B, (rowPairs b).card ≤ Hpairs.card := by
    let allP : Finset (ℤ × (ℤ × ℤ)) := B.sigma rowPairs |>.image fun x => (x.1, x.2)
    have hcard_all : (B.sigma rowPairs).card = ∑ b ∈ B, (rowPairs b).card := card_sigma B rowPairs
    rw [← hcard_all]
    refine Finset.card_le_card_of_injOn (fun x => x.2) ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_sigma] at hx
      have hp := hx.2
      simp only [rowPairs, mem_filter, mem_product] at hp
      simp only [mem_coe, Hpairs, mem_filter, mem_product]
      exact ⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2⟩
    · intro x hx y hy heq
      simp only [mem_coe, mem_sigma] at hx hy
      have hxp := hx.2; have hyp := hy.2
      simp only [rowPairs, mem_filter, mem_product] at hxp hyp
      have hmemH : x.2 ∈ Hpairs := by
        simp only [Hpairs, mem_filter, mem_product]
        exact ⟨⟨hxp.1.1.1, hxp.1.2.1⟩, hxp.2⟩
      have heq' : x.2 = y.2 := heq
      have hb_eq : x.1 = y.1 :=
        hrow_unique x.2 hmemH x.1 hx.1 y.1 hy.1
          hxp.1.1.2 hxp.1.2.2
          (by rw [heq']; exact hyp.1.1.2)
          (by rw [heq']; exact hyp.1.2.2)
      exact Sigma.ext hb_eq (heq_of_eq heq)
  have hsum_choose : ∑ b ∈ B, rowCount b * (rowCount b - 1) ≤ H.card * (H.card - 1) := by
    calc ∑ b ∈ B, rowCount b * (rowCount b - 1)
        = 2 * ∑ b ∈ B, (rowPairs b).card := by simp_rw [hrow_card, ← mul_sum]
      _ ≤ 2 * Hpairs.card := Nat.mul_le_mul_left 2 hsum_pairs_le
      _ = 2 * H.card.choose 2 := by rw [hHpairs_card]
      _ = H.card * (H.card - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self H.card).two_dvd]
  -- 4. Cauchy–Schwarz on `u b = rowCount b - 1`
  let u : ℤ → ℕ := fun b => rowCount b - 1
  have hsub_le : S.card - B.card ≤ ∑ b ∈ B, u b := by
    have hsum_le : S.card ≤ (∑ b ∈ B, u b) + B.card := by
      rw [hScard]
      calc ∑ b ∈ B, rowCount b
          ≤ ∑ b ∈ B, (u b + 1) := sum_le_sum fun b _ => by dsimp [u]; omega
        _ = (∑ b ∈ B, u b) + B.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    omega
  have hu_sq : ∀ b : ℤ, (u b) ^ 2 ≤ rowCount b * (rowCount b - 1) := by
    intro b
    dsimp [u]
    cases rowCount b with
    | zero => simp
    | succ n => simp [pow_two]; nlinarith
  calc (S.card - B.card) ^ 2
      ≤ (∑ b ∈ B, u b) ^ 2 := Nat.pow_le_pow_left hsub_le 2
    _ ≤ B.card * ∑ b ∈ B, (u b) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ B.card * ∑ b ∈ B, rowCount b * (rowCount b - 1) :=
          Nat.mul_le_mul_left _ (sum_le_sum fun b _ => hu_sq b)
    _ ≤ B.card * (H.card * (H.card - 1)) := Nat.mul_le_mul_left _ hsum_choose
    _ = B.card * H.card * (H.card - 1) := by ring

end Erdos158Extensions
