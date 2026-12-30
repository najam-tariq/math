import Mathlib

open Set Finset
open scoped BigOperators

namespace Newman
noncomputable section

abbrev Chance := Set.Icc (0 : ℝ) 1

def zeroChance : Chance := ⟨0, le_rfl, zero_le_one⟩

def oneChance : Chance := ⟨1, zero_le_one, le_rfl⟩

/-- At least one success among n independent forward branches, given a
success probability x for each branch. -/
def success (n : ℕ) (x : ℝ) : ℝ := 1 - (1 - x)^n

lemma success_mem (n : ℕ) (x : Chance) : success n x ∈ Icc (0:ℝ) 1 := by
  have ha : 0 ≤ 1-(x:ℝ) := sub_nonneg.mpr x.2.2
  have hb : 1-(x:ℝ) ≤ 1 := sub_le_self _ x.2.1
  constructor
  · unfold success
    exact sub_nonneg.mpr (pow_le_one₀ ha hb)
  · exact sub_le_self _ (pow_nonneg ha _)

lemma success_mono (n : ℕ) {x y : Chance} (h : x ≤ y) : success n x ≤ success n y := by
  unfold success
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr y.2.2) (sub_le_sub_left (show (x:ℝ) ≤ (y:ℝ) from h) (1:ℝ)) _) _

lemma success_upper (n : ℕ) (x : Chance) : success n x ≤ (n:ℝ)*x := by
  have h : (-2:ℝ) ≤ -(x:ℝ) := by linarith [x.2.2]
  have hh := one_add_mul_le_pow h n
  simp only [mul_neg, ← sub_eq_add_neg] at hh
  unfold success
  linarith

lemma success_pos {n : ℕ} (hn : n ≠ 0) {x : Chance} (hx : 0 < (x:ℝ)) :
    0 < success n x := by
  unfold success
  apply sub_pos.mpr
  exact pow_lt_one₀ (sub_nonneg.mpr x.2.2) (sub_lt_self 1 hx) hn

@[simp] lemma success_zero_arg (n : ℕ) : success n 0 = 0 := by simp [success]
@[simp] lemma success_zero_degree (x : ℝ) : success 0 x = 0 := by simp [success]

/-- Type of the stub we start from is the row, and type of its
prospective endpoint is the column. -/
structure Kernel (I : Type*) [Fintype I] where
  entry : I → I → ℝ
  entry_nonneg : ∀ i j, 0 ≤ entry i j
  row_sum : ∀ i, ∑ j, entry i j = 1

namespace Kernel

variable {I : Type*} [Fintype I]

def response (P : Kernel I) (k : I→ℕ) (s : I→Chance) (x : I→Chance) (i : I) : ℝ :=
  ∑ j, P.entry i j * (s j : ℝ) * success (k j) (x j)

lemma response_mem (P : Kernel I) (k : I→ℕ) (s x : I→Chance) (i : I) :
    P.response k s x i ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (P.entry_nonneg i j) (s j).2.1) (success_mem _ _).1
  · unfold response
    rw [← P.row_sum i]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ P.entry i j * (s j : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (success_mem _ _).2 (mul_nonneg (P.entry_nonneg i j) (s j).2.1)
      _ ≤ P.entry i j := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (s j).2.2 (P.entry_nonneg i j))

def step (P : Kernel I) (k : I→ℕ) (s : I→Chance) : (I→Chance) →o (I→Chance) where
  toFun x i := ⟨P.response k s x i, P.response_mem k s x i⟩
  monotone' := by
    intro x y h i
    change P.response k s x i ≤ P.response k s y i
    unfold response
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (success_mono _ (h j))
      (mul_nonneg (P.entry_nonneg i j) (s j).2.1)

/-- Greatest solution: infinite-horizon forward survival, rather than
the always-available extinction solution x=0. -/
def survival (P : Kernel I) (k : I→ℕ) (s : I→Chance) : I→Chance :=
  (P.step k s).gfp

lemma survival_eq (P : Kernel I) (k : I→ℕ) (s : I→Chance) (i : I) :
    (P.survival k s i : ℝ) = P.response k s (P.survival k s) i := by
  exact (congrArg (fun x : I→Chance => (x i:ℝ)) (P.step k s).map_gfp).symm

lemma le_survival (P : Kernel I) (k : I→ℕ) (s x : I→Chance)
    (h : ∀ i, (x i:ℝ) ≤ P.response k s x i) : x ≤ P.survival k s :=
  (P.step k s).le_gfp h

lemma step_mono_retention (P : Kernel I) (k : I→ℕ) {s t : I→Chance}
    (h : s ≤ t) (x : I→Chance) (i : I) : P.response k s x i ≤ P.response k t x i := by
  unfold response
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h j) (P.entry_nonneg i j))
      (success_mem _ _).1

lemma survival_mono_retention (P : Kernel I) (k : I→ℕ) {s t : I→Chance}
    (h : s ≤ t) : P.survival k s ≤ P.survival k t := by
  apply P.le_survival
  intro i
  rw [P.survival_eq k s i]
  exact P.step_mono_retention k h _ i

def rowMean (P : Kernel I) (k : I→ℕ) (s : I→Chance) (i : I) : ℝ :=
  ∑ j, P.entry i j * (s j : ℝ) * (k j : ℝ)

/-- If the rows on the nonterminal types have mean less than one,
all forward branches die. A terminal type (k=0) need not itself
satisfy the row bound because it cannot reappear as a child. -/
lemma survival_eq_zero_of_rows (P : Kernel I) (k : I→ℕ) (s : I→Chance)
    (h : ∀ i, k i ≠ 0 → P.rowMean k s i < 1) :
    ∀ i, (P.survival k s i : ℝ) = 0 := by
  classical
  let x := P.survival k s
  let A := Finset.univ.filter (fun i => k i ≠ 0)
  suffices hA : ∀ i, k i ≠ 0 → (x i : ℝ) = 0 by
    intro i
    rw [P.survival_eq]
    unfold response
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : k j = 0
    · simp [hj]
    · simp [show (P.survival k s j:ℝ)=0 from hA j hj]
  by_contra! hn
  obtain ⟨i,hi,hi0⟩ := hn
  have hiA : i∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  obtain ⟨m,hm,hmx⟩ := A.exists_max_image (fun j => (x j:ℝ)) ⟨i,hiA⟩
  have hm0 : 0 < (x m:ℝ) := (lt_of_le_of_ne (x i).2.1 (Ne.symm hi0)).trans_le (hmx _ hiA)
  have hkm := (Finset.mem_filter.mp hm).2
  have hcomp : P.response k s x m ≤ P.rowMean k s m * (x m:ℝ) := by
    unfold response rowMean
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : k j = 0
    · simp [hj]
    · have hjx : (x j:ℝ) ≤ x m := hmx _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
      calc
        _ ≤ P.entry m j * (s j:ℝ) * ((k j:ℝ)*(x m:ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((success_upper _ _).trans (mul_le_mul_of_nonneg_left hjx (Nat.cast_nonneg _)))
            (mul_nonneg (P.entry_nonneg m j) (s j).2.1)
        _ = _ := (mul_assoc _ _ _).symm
  have hv : (x m:ℝ)=P.response k s x m := P.survival_eq k s m
  have hlt := mul_lt_mul_of_pos_right (h m hkm) hm0
  rw [one_mul] at hlt
  exact (not_lt_of_ge (hv.le.trans hcomp)) hlt

/-- A strictly viable one-coordinate trial suffices for survival of that type. -/
lemma diagonal_trial (P : Kernel I) (k : I→ℕ) (s : I→Chance) [DecidableEq I]
    (i : I) (a : Chance) (ha : (a:ℝ) ≤ P.entry i i * (s i:ℝ) * success (k i) a) :
    (a:ℝ) ≤ P.survival k s i := by
  let x (j : I) := if j=i then a else zeroChance
  have hx : x ≤ P.survival k s := by
    apply P.le_survival
    intro j
    by_cases hj : j=i
    · subst j
      change (x i:ℝ) ≤ _
      have he : x i=a := if_pos rfl
      rw [he]
      exact ha.trans (by
        unfold response
        have h₁ := Finset.single_le_sum (s := Finset.univ)
          (f := fun j => P.entry i j * (s j:ℝ) * success (k j) (x j))
          (fun j _ => mul_nonneg (mul_nonneg (P.entry_nonneg i j) (s j).2.1) (success_mem _ _).1)
          (Finset.mem_univ i)
        change P.entry i i * (s i:ℝ) * success (k i) (x i) ≤ _ at h₁
        rwa [he] at h₁)
    · simpa only [x, if_neg hj, zeroChance] using (P.response_mem k s x j).1
  exact show (a:ℝ) ≤ _ from by simpa only [x,if_pos rfl] using hx i

end Kernel

end
end Newman
