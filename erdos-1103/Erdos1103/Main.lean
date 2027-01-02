import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Erdos1103.Defs
import Erdos1103.GreedyStep

namespace Erdos1103

def ValidSet (C : ℝ) (k : ℕ) (A : Finset ℕ) : Prop :=
  A.card = k ∧
  HasSquarefreeSums A ∧
  (∀ a ∈ A, a % 4 = 1) ∧
  (∀ a ∈ A, (a : ℝ) ≤ Real.exp (C * Real.sqrt (k : ℝ)))

def StepExists (C : ℝ) : Prop :=
  ∀ (k : ℕ) (A : Finset ℕ), 1 ≤ k → ValidSet C k A →
    ∃ x : ℕ, x ∉ A ∧ x % 4 = 1 ∧
      (x : ℝ) ≤ Real.exp (C * Real.sqrt ((k + 1 : ℕ) : ℝ)) ∧
      HasSquarefreeSums (insert x A)

theorem asymptoticLogSq_of_subExpSqrt {f : ℕ → ℕ}
    (hinj : Function.Injective f) (hgr : SubExpSqrtGrowth f) :
    AsymptoticLogSq f := by
  rcases hgr with ⟨C, hC, hbound⟩
  refine ⟨1 / (2 * C ^ 2), by positivity, Nat.ceil (Real.exp (Real.sqrt 2 * C)) + 1, ?_⟩
  intro N hN
  have hN_ge_exp : Real.exp (Real.sqrt 2 * C) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (Real.sqrt 2 * C)) ≤ N := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hlog_ge : Real.sqrt 2 * C ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (Real.sqrt 2 * C)]
    exact Real.log_le_log (Real.exp_pos _) hN_ge_exp
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := le_trans (by positivity) hlog_ge
  set k : ℕ := Nat.floor ((Real.log (N : ℝ) / C) ^ 2)
  have hsub :
      (Finset.range k).image f ⊆
        (Finset.range (N + 1)).filter (fun n => ∃ i, f i = n) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    have hi_le : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hi)
    have hk_le : (k : ℝ) ≤ (Real.log (N : ℝ) / C) ^ 2 := Nat.floor_le (sq_nonneg _)
    have hsqrt_le : Real.sqrt (i : ℝ) ≤ Real.log (N : ℝ) / C := by
      calc Real.sqrt (i : ℝ)
          ≤ Real.sqrt ((Real.log (N : ℝ) / C) ^ 2) := Real.sqrt_le_sqrt (le_trans hi_le hk_le)
        _ = Real.log (N : ℝ) / C := Real.sqrt_sq (div_nonneg hlog_nonneg hC.le)
    have hfi_le : (f i : ℝ) ≤ (N : ℝ) := by
      calc (f i : ℝ)
          ≤ Real.exp (C * Real.sqrt (i : ℝ)) := hbound i
        _ ≤ Real.exp (C * (Real.log (N : ℝ) / C)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt_le hC.le)
        _ = Real.exp (Real.log (N : ℝ)) := by congr 1; field_simp [hC.ne']
        _ = (N : ℝ) := Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hN_ge_exp)
    have hfi_nat : f i ≤ N := by exact_mod_cast hfi_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hfi_nat), ⟨i, rfl⟩⟩
  have hcard_ge : k ≤ ((Finset.range (N + 1)).filter (fun n => ∃ i, f i = n)).card := by
    calc k = (Finset.range k).card := (Finset.card_range k).symm
      _ = ((Finset.range k).image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hk_lower : (Real.log (N : ℝ) / C) ^ 2 - 1 ≤ (k : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
  have hsq_ge_two : 2 ≤ (Real.log (N : ℝ) / C) ^ 2 := by
    have h1 : Real.sqrt 2 ≤ Real.log (N : ℝ) / C := by rw [le_div_iff₀ hC]; exact hlog_ge
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hgoal : (1 / (2 * C ^ 2)) * (Real.log (N : ℝ)) ^ 2 ≤ (k : ℝ) := by
    have hdiv : (Real.log (N : ℝ) / C) ^ 2 = (Real.log (N : ℝ)) ^ 2 / C ^ 2 := div_pow _ _ 2
    have hhalf : (1 / (2 * C ^ 2)) * (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ) / C) ^ 2 / 2 := by rw [hdiv]; ring
    rw [hhalf]; linarith
  exact le_trans hgoal (by exact_mod_cast hcard_ge)

lemma validSet_singleton_one {C : ℝ} (hC : 0 < C) : ValidSet C 1 {1} := by
  refine ⟨by simp, hasSquarefreeSums_singleton_one, ?_, ?_⟩
  · intro a ha; simp at ha; subst ha; norm_num
  · intro a ha; simp at ha; subst ha
    have h : (0 : ℝ) ≤ C * Real.sqrt ((1 : ℕ) : ℝ) := by positivity
    simpa using Real.one_le_exp h

noncomputable def chainStep {C : ℝ} (hC : 0 < C) (hstep : StepExists C) :
    (k : ℕ) → { p : Finset ℕ × ℕ // ValidSet C (k + 1) p.1 }
  | 0 => ⟨({1}, 1), validSet_singleton_one hC⟩
  | k + 1 =>
    let prev := (chainStep hC hstep k).1.1
    let hprev := (chainStep hC hstep k).2
    let hEx := hstep (k + 1) prev (Nat.succ_pos k) hprev
    let x := Classical.choose hEx
    let hx := Classical.choose_spec hEx
    ⟨(insert x prev, x), by
      refine ⟨?_, hx.2.2.2, ?_, ?_⟩
      · rw [Finset.card_insert_of_not_mem hx.1, hprev.1]
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hx.2.1
        · exact hprev.2.2.1 a ha
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hx.2.2.1
        · refine le_trans (hprev.2.2.2 a ha) ?_
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (k + 1))⟩

noncomputable def chainSeq {C : ℝ} (hC : 0 < C) (hstep : StepExists C) (k : ℕ) : ℕ :=
  (chainStep hC hstep k).1.2

lemma chainSeq_mem {C : ℝ} (hC : 0 < C) (hstep : StepExists C) :
    ∀ {i k : ℕ}, i ≤ k → chainSeq hC hstep i ∈ (chainStep hC hstep k).1.1 := by
  intro i k hik
  induction k with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hik
    subst hi; simp [chainSeq, chainStep]
  | succ k ih =>
    by_cases h : i = k + 1
    · subst h; simp [chainSeq, chainStep]
    · exact Finset.mem_insert_of_mem (ih (Nat.le_of_lt_succ (lt_of_le_of_ne hik h)))

lemma chainSeq_injective {C : ℝ} (hC : 0 < C) (hstep : StepExists C) :
    Function.Injective (chainSeq hC hstep) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : chainSeq hC hstep i ∈ (chainStep hC hstep (j - 1)).1.1 :=
      chainSeq_mem hC hstep (Nat.le_sub_one_of_lt hlt)
    have hj : j = (j - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_gt hlt)).symm
    have hnot : chainSeq hC hstep ((j - 1) + 1) ∉ (chainStep hC hstep (j - 1)).1.1 := by
      simpa [chainSeq, chainStep] using
        (Classical.choose_spec
          (hstep (j - 1 + 1) (chainStep hC hstep (j - 1)).1.1 (Nat.succ_pos _)
            (chainStep hC hstep (j - 1)).2)).1
    rw [← hj] at hnot; exact hnot (hij ▸ hmem)
  · have hmem : chainSeq hC hstep j ∈ (chainStep hC hstep (i - 1)).1.1 :=
      chainSeq_mem hC hstep (Nat.le_sub_one_of_lt hgt)
    have hi : i = (i - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_gt hgt)).symm
    have hnot : chainSeq hC hstep ((i - 1) + 1) ∉ (chainStep hC hstep (i - 1)).1.1 := by
      simpa [chainSeq, chainStep] using
        (Classical.choose_spec
          (hstep (i - 1 + 1) (chainStep hC hstep (i - 1)).1.1 (Nat.succ_pos _)
            (chainStep hC hstep (i - 1)).2)).1
    rw [← hi] at hnot; exact hnot (hij.symm ▸ hmem)

theorem exists_infinite_logSq_of_step {C : ℝ} (hC : 0 < C) (hstep : StepExists C) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ HasSquarefreeSumsSeq f ∧
      SubExpSqrtGrowth f ∧ AsymptoticLogSq f := by
  let f := chainSeq hC hstep
  have hinj : Function.Injective f := chainSeq_injective hC hstep
  have hsq : HasSquarefreeSumsSeq f := by
    intro i j
    let m := max i j
    exact (chainStep hC hstep m).2.2.1 (f i) (chainSeq_mem hC hstep (le_max_left i j)) (f j) (chainSeq_mem hC hstep (le_max_right i j))
  have hgr : SubExpSqrtGrowth f := by
    refine ⟨2 * C, by linarith, ?_⟩
    intro j
    have h1 : (f j : ℝ) ≤ Real.exp (C * Real.sqrt ((j + 1 : ℕ) : ℝ)) :=
      (chainStep hC hstep j).2.2.2.2 (f j) (chainSeq_mem hC hstep le_rfl)
    cases j with
    | zero => simp [f, chainSeq, chainStep]
    | succ j =>
      refine le_trans h1 ?_
      apply Real.exp_le_exp.mpr
      have hle : ((j + 1 + 1 : ℕ) : ℝ) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsqle : Real.sqrt ((j + 1 + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) := by
        calc Real.sqrt ((j + 1 + 1 : ℕ) : ℝ)
            ≤ Real.sqrt (4 * ((j + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hle
          _ = Real.sqrt 4 * Real.sqrt ((j + 1 : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) := by norm_num
      nlinarith
  exact ⟨f, hinj, hsq, hgr, asymptoticLogSq_of_subExpSqrt hinj hgr⟩

end Erdos1103
