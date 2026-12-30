import NT.NetworkScience.DeletionOrdering.Branching
import NT.NetworkScience.DeletionOrdering.Tables

open Set Finset
open scoped BigOperators

namespace Newman
noncomputable section

def mixingKernel (E : Table) (hE : jointLaw E) : Kernel Type3 where
  entry i j := E i j / marginal i
  entry_nonneg i j := div_nonneg (hE.2.1 i j).le (marginal_pos i).le
  row_sum i := by
    rw [← Finset.sum_div, hE.2.2 i, div_self (marginal_pos i).ne']

def minusKernel : Kernel Type3 := mixingKernel disassortative disassortative_law
def plusKernel : Kernel Type3 := mixingKernel assortative assortative_law

def giantMass (P : Kernel Type3) (s : Type3 → Chance) : ℝ :=
  ∑ i, vertex i * (s i : ℝ) * success (degree i) (P.survival excess s i)

lemma giantMass_mono (P : Kernel Type3) : Monotone (giantMass P) := by
  intro s t h
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h i) (vertex_pos i).le)
    (success_mono _ (P.survival_mono_retention excess h i))
    (success_mem _ _).1 (mul_nonneg (vertex_pos i).le (t i).2.1)

lemma giantMass_eq_zero_of_rows (P : Kernel Type3) (s : Type3 → Chance)
    (h : ∀ i, excess i ≠ 0 → P.rowMean excess s i < 1) :
    giantMass P s = 0 := by
  simp [giantMass,P.survival_eq_zero_of_rows excess s h]

lemma giantMass_pos_of_trial (P : Kernel Type3) (s : Type3 → Chance) (i : Type3)
    (hs : 0 < (s i:ℝ)) (a : Chance) (ha : 0 < (a:ℝ))
    (hh : (a:ℝ) ≤ P.entry i i * (s i:ℝ) * success (excess i) a) :
    0 < giantMass P s := by
  have hi : 0 < (P.survival excess s i : ℝ) :=
    ha.trans_le (P.diagonal_trial excess s i a hh)
  have hpos : 0 < vertex i * (s i:ℝ) * success (degree i) (P.survival excess s i) :=
    mul_pos (mul_pos (vertex_pos i) hs) (success_pos (by simp [degree]) hi)
  exact hpos.trans_le (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => vertex j * (s j:ℝ) * success (degree j) (P.survival excess s j))
    (fun j _ => mul_nonneg (mul_nonneg (vertex_pos j).le (s j).2.1) (success_mem _ _).1)
    (Finset.mem_univ i))

def uniform (r : Chance) (_ : Type3) : Chance :=
  ⟨1-(r:ℝ),sub_nonneg.mpr r.2.2,sub_le_self _ r.2.1⟩

def clampChance (x : ℝ) : Chance :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp_mono : Monotone clampChance := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

def above : Type3 → ℝ := ![58/178,3/178,0]

lemma above_is_higher (i : Type3) : above i = ∑ j ∈ Finset.univ.filter (i < ·), vertex j := by
  fin_cases i <;> simp [above,vertex,Fin.sum_univ_three,Finset.sum_filter,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num

/-- Original degree ranking, with partial removal only inside one
degree class. The parameter is the total mass removed. -/
def targeted (r : Chance) (i : Type3) : Chance :=
  clampChance ((above i + vertex i - (r:ℝ))/vertex i)

lemma uniform_anti : Antitone uniform := by
  intro r s hrs i
  change 1-(s:ℝ) ≤ 1-(r:ℝ)
  exact sub_le_sub_left (show (r:ℝ) ≤ (s:ℝ) from hrs) 1

lemma targeted_anti : Antitone targeted := by
  intro r s h i
  exact clamp_mono
    (div_le_div_of_nonneg_right (sub_le_sub_left (show (r:ℝ) ≤ (s:ℝ) from h) _) (vertex_pos i).le)

lemma targeted_removed (r : Chance) : ∑ i, vertex i*(1-(targeted r i:ℝ)) = (r:ℝ) := by
  have h0 := r.2.1
  have h1 := r.2.2
  simp only [Fin.sum_univ_three,targeted,clampChance,above,vertex, Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]
  by_cases ha : (r:ℝ)≤3/178
  · have hu : 1 ≤ (58/178+120/178-(r:ℝ))/(120/178) := by linarith
    have hv : 1 ≤ (3/178+55/178-(r:ℝ))/(55/178) := by linarith
    have hx : 0 ≤ (0+3/178-(r:ℝ))/(3/178) := by linarith
    have hy : (0+3/178-(r:ℝ))/(3/178) ≤ 1 := by linarith
    rw [min_eq_left hu,min_eq_left hv,min_eq_right hy,max_eq_right hx,max_eq_right zero_le_one]
    ring
  · by_cases hb : (r:ℝ)≤58/178
    · have hu : 1 ≤ (58/178+120/178-(r:ℝ))/(120/178) := by linarith
      have hx : 0 ≤ (3/178+55/178-(r:ℝ))/(55/178) := by linarith
      have hy : (3/178+55/178-(r:ℝ))/(55/178) ≤ 1 := by linarith
      have hz : (0+3/178-(r:ℝ))/(3/178) ≤ 0 := by linarith
      rw [min_eq_left hu,min_eq_right hy,max_eq_right hx,
        max_eq_right zero_le_one,min_eq_right (hz.trans zero_le_one),max_eq_left hz]
      ring
    · have hx : 0 ≤ (58/178+120/178-(r:ℝ))/(120/178) := by linarith
      have hy : (58/178+120/178-(r:ℝ))/(120/178) ≤ 1 := by linarith
      have hz : (3/178+55/178-(r:ℝ))/(55/178) ≤ 0 := by linarith
      have hw : (0+3/178-(r:ℝ))/(3/178) ≤ 0 := by linarith
      rw [min_eq_right hy,max_eq_right hx,min_eq_right (hz.trans zero_le_one),max_eq_left hz,
        min_eq_right (hw.trans zero_le_one),max_eq_left hw]
      ring

lemma uniform_removed (r : Chance) : ∑ i, vertex i*(1-(uniform r i:ℝ)) = (r:ℝ) := by
  simp [uniform,sub_sub_cancel,← Finset.sum_mul,vertex_sum]

def feasibleDeletion (P : Kernel Type3) (protocol : Chance → Type3 → Chance) : Set ℝ :=
  {r | ∃ x : Chance, r=(x:ℝ) ∧ 0 < giantMass P (protocol x)}

def lossThreshold (P : Kernel Type3) (protocol : Chance → Type3 → Chance) : ℝ :=
  sSup (insert 0 (feasibleDeletion P protocol))

lemma deletion_bddAbove (P : Kernel Type3) (protocol : Chance → Type3 → Chance) :
    BddAbove (insert 0 (feasibleDeletion P protocol)) := by
  use 1
  rintro r (hr | ⟨x,rfl,_⟩)
  · simpa only [hr] using (zero_le_one : (0:ℝ)≤1)
  · exact x.2.2

lemma le_lossThreshold (P : Kernel Type3) (protocol : Chance → Type3 → Chance)
    (r : Chance) (h : 0 < giantMass P (protocol r)) : (r:ℝ) ≤ lossThreshold P protocol :=
  le_csSup (deletion_bddAbove P protocol) (Or.inr ⟨r,rfl,h⟩)

lemma lossThreshold_le (P : Kernel Type3) (protocol : Chance → Type3 → Chance)
    (hanti : Antitone protocol) (r : Chance) (h : giantMass P (protocol r) ≤ 0) :
    lossThreshold P protocol ≤ (r:ℝ) := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro t (ht | ⟨x,rfl,hx⟩)
  · simpa only [ht] using r.2.1
  · by_contra! hrx
    exact (not_lt_of_ge ((giantMass_mono P (hanti (show r ≤ x from hrx.le))).trans h)) hx

end
end Newman
