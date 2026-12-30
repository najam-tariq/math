import NT.NetworkScience.DeletionOrdering.NearbySubcritical

open Finset
open scoped BigOperators Classical
namespace Newman
noncomputable section
namespace Pairing

open Match

variable {A : Type*} [Fintype A]

lemma allType_card_matches_row (color : A→Type3) (i : Type3) :
    (History.allType color i).card=Fintype.card (Row color i) := by
  rw [History.allType,← Fintype.card_subtype]

/-- A close table forces its true row population to be close to the
target row; the conditional neighbor ratio is therefore stable even
when the number of stubs of each color may vary. -/
theorem moving_table_row_ratio (plus : Bool) (color : A→Type3)
    {M : Counts} (p : Full color M) (hN : 0<Fintype.card A)
    (hNear : ‖normalizedIncidence M (Fintype.card A)-
      (fun z => endpointTable plus z.1 z.2)‖≤1/200000) (i j : Type3) :
    (Fintype.card A:ℝ)/25 ≤ ((History.allType color i).card:ℝ) ∧
    (M i j:ℝ)/(History.allType color i).card ≤ endpointTable plus i j/marginal i+1/2000 := by
  let N : ℝ := Fintype.card A
  let r : ℝ := ((History.allType color i).card:ℝ)/N
  let q : ℝ := marginal i
  let Δ : ℝ := 1/200000
  let x (j : Type3) : ℝ := normalizedIncidence M (Fintype.card A) (i,j)
  let e (j : Type3) : ℝ := endpointTable plus i j
  have hN' : 0<N := Nat.cast_pos.mpr hN
  have hE : jointLaw (endpointTable plus) := by
    cases plus <;> first | exact disassortative_law | exact assortative_law
  have hcell (j : Type3) : |x j-e j|≤Δ := by
    simpa only [x,e,Δ,Pi.sub_apply,Real.norm_eq_abs] using
      (norm_le_pi_norm (normalizedIncidence M (Fintype.card A)-
        (fun z => endpointTable plus z.1 z.2)) (i,j)).trans hNear
  have hr : r=∑ j,x j := by
    have he := (feasible_table_constraints color M p).1 i
    unfold r x normalizedIncidence
    rw [← Finset.sum_div,allType_card_matches_row,he,Nat.cast_sum]
  have hq : (∑ j,e j)=q := hE.2.2 i
  have hrow : q-3*Δ≤r := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset Type3)) (fun j _ =>
      (show e j-Δ≤x j by linarith only [(abs_le.mp (hcell j)).1]))
    rwa [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hq,← hr] at hs
  have hrLow : 1/25≤r := by
    dsimp [q,Δ] at hrow
    linarith [marginal_lower i]
  have hq0 : 0<q := marginal_pos i
  have ht0 : 0≤e j/q := div_nonneg (hE.2.1 i j).le hq0.le
  have ht1 : e j/q≤1 := by
    apply (div_le_one hq0).mpr
    rw [← hq]
    exact Finset.single_le_sum (fun k _ => (hE.2.1 i k).le) (Finset.mem_univ j)
  have hratio : (M i j:ℝ)/(History.allType color i).card=x j/r := by
    change (M i j:ℝ)/(History.allType color i).card=((M i j:ℝ)/N)/
      (((History.allType color i).card:ℝ)/N)
    rw [div_div_div_cancel_right₀ hN'.ne']
  constructor
  · have hh := (le_div_iff₀ hN').mp hrLow
    change (1/25:ℝ)*N≤((History.allType color i).card:ℝ) at hh
    change N/25≤((History.allType color i).card:ℝ)
    exact (show N/25=(1/25:ℝ)*N by ring).trans_le hh
  · rw [hratio]
    apply (div_le_iff₀ (show 0<r by linarith)).mpr
    change x j≤(e j/q+1/2000)*r
    have hqgap : q-r≤3*Δ := by linarith only [hrow]
    have hqmul := (mul_le_mul_of_nonneg_left hqgap ht0).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 (show 0≤3*Δ by dsimp [Δ]; positivity))
    have hx := (abs_le.mp (hcell j)).2
    have hEkey : e j/q*q=e j := div_mul_cancel₀ _ hq0.ne'
    have hComp : 4*Δ≤ (1/2000:ℝ)*r := by dsimp [Δ]; linarith
    have htmp : e j-(e j/q)*r≤3*Δ := by
      simpa only [mul_sub,hEkey] using hqmul
    rw [add_mul]
    calc
      x j ≤ Δ+e j := (sub_le_iff_le_add).mp hx
      _ ≤ Δ+(3*Δ+(e j/q)*r) := add_le_add_right ((sub_le_iff_le_add).mp htmp) Δ
      _ = (e j/q)*r+4*Δ := by ring
      _ ≤ _ := add_le_add_right hComp _

/-- Subcritical offspring margin in any feasible near-target table
on a sufficiently large population, allowing every bounded adaptive
history. No fixed initial degree counts enter the bound. -/
theorem moving_subcritical_exposure_row (plus : Bool) (color : A→Type3) {M : Counts} {B : ℕ}
    (hN : 50025*(B+1)≤Fintype.card A)
    (hNear : ‖normalizedIncidence M (Fintype.card A)-
      (fun z => endpointTable plus z.1 z.2)‖≤1/200000)
    (H : History color M) (a : A) (hB : H.locked.card≤B) (ha : a∉H.locked)
    (hi : excess (color a)≠0) :
    (∑ j : Type3, (((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion)*
      ((subcriticalRetention plus j:ℝ)*(excess j:ℝ))) ≤ (9:ℝ)/10 := by
  let i := color a
  have hfree : a∈H.freeType i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,rfl⟩
  have hn : 0<Fintype.card A := by omega
  have hlarge : (50025:ℝ)*((B:ℝ)+1)≤Fintype.card A := by exact_mod_cast hN
  have hL : ((H.lockedType i).card:ℝ)≤B := by exact_mod_cast (H.lockedType_card_le i).trans hB
  have hFreePos : 0<(H.freeType i).card := Finset.card_pos.mpr ⟨a,hfree⟩
  have hfreeSize : (Fintype.card A:ℝ)/25-(B:ℝ)≤((H.freeType i).card:ℝ) := by
    have hrow := (moving_table_row_ratio plus color H.reference hn hNear i i).1
    have he := H.freeType_card i
    have hSub : (H.lockedType i).card≤(History.allType color i).card := by omega
    rw [he,Nat.cast_sub hSub]
    linarith only [hrow,hL]
  have hRem : ((H.lockedType i).card:ℝ)/(H.freeType i).card≤1/2000 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hFreePos)).mpr
    linarith only [hL,hfreeSize,hlarge]
  apply le_trans _ (subcritical_row_slack plus (color a) hi)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (subcriticalRetention plus j).2.1 (Nat.cast_nonneg _))
  have h₁ := (abs_le.mp ((H.conditional_class_error hfree j).trans hRem)).2
  have h₂ := (moving_table_row_ratio plus color H.reference hn hNear i j).2
  change _ ≤ endpointTable plus i j/marginal i+1/1000
  linarith only [h₁,h₂]

#print axioms moving_table_row_ratio
#print axioms moving_subcritical_exposure_row

end Pairing
end
end Newman
