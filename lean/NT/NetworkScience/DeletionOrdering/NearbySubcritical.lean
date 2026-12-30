import NT.NetworkScience.DeletionOrdering.TableCutBounds

open Set Filter Finset
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing
open Match

def tableDistance (plus : Bool) (n : ℕ) (M : Counts) : ℝ :=
  ‖normalizedIncidence M (Fintype.card (Stub n))-(fun z => endpointTable plus z.1 z.2)‖

lemma rowRate_marginal (i : Type3) : (rowRate i:ℝ)=300000*marginal i := by
  fin_cases i <;> norm_num [rowRate,marginal]

lemma marginal_lower (i : Type3) : (1:ℝ)/20 ≤ marginal i := by
  fin_cases i <;> norm_num [marginal]

/-- Conditional probabilities at any bounded exposed history differ
from its own table row by at most 1/10000 once n exceeds the history
budget. The bound does not depend on the target incidence matrix. -/
theorem finite_exposure_upper {n B : ℕ} {M : Counts} (hn : B<n)
    (H : History (stubColor (n := n)) M)
    (a : Stub n) (ha : a ∉ H.locked) (hB : H.locked.card ≤ B) (j : Type3) :
    ((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion ≤ (M (stubColor a) j:ℝ)/((rowRate (stubColor a)*n:ℕ):ℝ)+1/10000 := by
  letI : DecidableEq (Stub n) := Classical.decEq _
  let i := stubColor a
  have hfree : a ∈ H.freeType i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,rfl⟩
  have hab := H.conditional_class_error hfree j
  rw [fullType_card] at hab
  have hfree_card := H.freeType_card i
  rw [fullType_card] at hfree_card
  have hd := (H.lockedType_card_le i).trans hB
  have hRN := Nat.mul_le_mul_right n (rowRate_lower i)
  have hlow : (15000:ℝ)*(n:ℝ)-B ≤ ((H.freeType i).card:ℝ) := by
    have hc : 15000*n-B ≤ (H.freeType i).card := by omega
    have hb' : B ≤ 15000*n := by omega
    exact_mod_cast hc
  have hsize : 0 < (15000:ℝ)*(n:ℝ)-B := by
    have hh : (B:ℝ)<(n:ℝ) := Nat.cast_lt.mpr hn
    linarith
  have hquot : ((H.lockedType i).card:ℝ)/(H.freeType i).card ≤ 1/10000 := by
    apply (div_le_iff₀ (hsize.trans_le hlow)).2
    have hd' : ((H.lockedType i).card:ℝ) ≤ (B:ℝ) := Nat.cast_le.mpr hd
    have hn' : (B:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr hn.le
    linarith
  have hab' := (abs_le.mp (hab.trans hquot)).2
  linarith only [hab']

/-- The unexposed conditional row depends continuously on the table;
every source marginal is at least 1/20. -/
lemma table_row_upper (plus : Bool) {n : ℕ} {M : Counts} (hn : 0<n)
    (hM : tableDistance plus n M ≤ 1/50000) (i j : Type3) :
    (M i j:ℝ)/((rowRate i*n:ℕ):ℝ) ≤ endpointTable plus i j/marginal i+1/2500 := by
  have hcell : |(M i j:ℝ)/((300000*n:ℕ):ℝ)-endpointTable plus i j| ≤ 1/50000 := by
    have hh := norm_le_pi_norm (normalizedIncidence M (Fintype.card (Stub n)) -
      (fun z => endpointTable plus z.1 z.2)) (i,j)
    rw [tableDistance] at hM
    simpa only [Real.norm_eq_abs,Pi.sub_apply,normalizedIncidence,stub_population_card] using hh.trans hM
  have he : (M i j:ℝ)/((rowRate i*n:ℕ):ℝ) =
      (((M i j:ℝ)/((300000*n:ℕ):ℝ))/marginal i) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,rowRate_marginal,div_div]
    ring
  rw [he]
  have hc := (abs_le.mp hcell).2
  have hp := marginal_pos i
  have hi := marginal_lower i
  have hd : ((M i j:ℝ)/((300000*n:ℕ):ℝ)) ≤ endpointTable plus i j+ (1/2500:ℝ)*marginal i := by
    linarith only [hc,hi]
  exact (div_le_iff₀ hp).2 (by
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    exact hd)

theorem nearby_subcritical_row (plus : Bool) {n B : ℕ} {M : Counts}
    (hn : B<n) (hM : tableDistance plus n M ≤ 1/50000) :
    TableRowBound (n := n) M (subcriticalRetention plus) B := by
  intro H a hB ha hi
  apply le_trans _ (subcritical_row_slack plus (stubColor a) hi)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (subcriticalRetention plus j).2.1 (Nat.cast_nonneg _))
  have h1 := finite_exposure_upper hn H a ha hB j
  have h2 := table_row_upper plus (Nat.zero_le B |>.trans_lt hn) hM (stubColor a) j
  linarith only [h1,h2]

#print axioms nearby_subcritical_row
end Pairing
end
end Newman
