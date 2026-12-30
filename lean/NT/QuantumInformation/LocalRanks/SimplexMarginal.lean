import NT.QuantumInformation.LocalRanks.SimplexVolume
import NT.QuantumInformation.LocalRanks.SpectrumTail

open Finset MeasureTheory Set
open scoped BigOperators ENNReal
namespace SeparableVolume
noncomputable section

/-- A finite-dimensional coordinate simplex, on an arbitrary finite
set of coordinate labels. -/
def coordinateBody (J : Type*) [Fintype J] : Set (J→ℝ) :=
  {x | (∀ i,0≤x i) ∧ (∑ i,x i)≤1}

theorem coordinateBody_volume (J : Type*) [Fintype J] :
    volume (coordinateBody J)=((Fintype.card J).factorial:ℝ≥0∞)⁻¹ := by
  classical
  let f := Fintype.equivFin J
  let e : (J→ℝ) ≃ᵐ (Fin (Fintype.card J)→ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) f
  have hE : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft (fun _ => ℝ) f
  have he : e ⁻¹' simplexBody (Fintype.card J) 1=coordinateBody J := by
    ext x
    have hval (i : Fin (Fintype.card J)) : e x i=x (f.symm i) := by
      simpa only [Equiv.apply_symm_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => ℝ) f x (f.symm i))
    simp only [Set.mem_preimage,simplexBody,coordinateBody,Set.mem_setOf_eq,hval]
    rw [f.symm.sum_comp]
    constructor
    · rintro ⟨h,hs⟩
      exact ⟨fun i => by simpa only [Equiv.symm_apply_apply] using h (f i),hs⟩
    · exact fun ⟨h,hs⟩ => ⟨fun i => h _,hs⟩
  rw [← he,hE.measure_preimage_equiv,simplexBody_volume]

/-- Restrict retained coordinates of the probability simplex to one box.
Dropping the retained mass only enlarges every fiber, whose largest
volume is that of the full complementary simplex. -/
theorem simplexBody_box_volume_le (m : ℕ) (S : Finset (Fin m)) {a b : ℝ} (hab : a≤b) :
    volume (simplexBody m 1 ∩ {x | ∀ i∈S,x i∈Icc a b}) ≤
      (ENNReal.ofReal (b-a))^S.card*((m-S.card).factorial:ℝ≥0∞)⁻¹ := by
  classical
  let p := fun i : Fin m => i∈S
  let J := {i : Fin m // ¬p i}
  let L := {i : Fin m // p i}
  letI : Fintype L := Subtype.fintype p
  letI : Fintype J := Subtype.fintype (fun i => ¬p i)
  let e : (Fin m→ℝ) ≃ᵐ (L→ℝ)×(J→ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p
  have hp : MeasurePreserving e volume
      ((volume : Measure (L→ℝ)).prod (volume : Measure (J→ℝ))) := by
    simpa only [volume_pi,e,L,J] using
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => (volume : Measure ℝ)) p)
  let box : Set (L→ℝ) := Set.pi Set.univ (fun _ : L => Icc a b)
  have hine : simplexBody m 1 ∩ {x | ∀ i∈S,x i∈Icc a b} ⊆ e ⁻¹' (box ×ˢ coordinateBody J) := by
    rintro x ⟨hx,hb⟩
    simp only [Set.mem_preimage,Set.mem_prod,box,Set.mem_pi,Set.mem_univ,true_implies,coordinateBody,
      Set.mem_setOf_eq]
    change (∀ i : L, x i.val∈Icc a b) ∧ (∀ i : J,0≤x i.val) ∧ (∑ i : J,x i.val)≤1
    refine ⟨fun i => hb i.val i.property,fun i => hx.1 i.val,?_⟩
    change (∑ i : {i : Fin m // i∉S},x i.val)≤1
    rw [← Finset.subtype_univ (fun i : Fin m => i∉S),Finset.sum_subtype_eq_sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hx.1 i).trans hx.2
  have hcardL : Fintype.card L=S.card := by
    have h := Fintype.card_subtype p
    rwa [show Finset.univ.filter p=S from by ext i; simp [p]] at h
  have hcardJ : Fintype.card J=m-S.card := by
    exact (Fintype.card_subtype_compl p).trans (by rw [hcardL,Fintype.card_fin])
  refine (measure_mono hine).trans_eq ?_
  rw [hp.measure_preimage_equiv,Measure.prod_prod,coordinateBody_volume,hcardJ]
  have hbvol : volume box=(ENNReal.ofReal (b-a))^S.card := by
    unfold box
    rw [volume_pi_pi]
    simp only [Real.volume_Icc,Finset.prod_const,Finset.card_univ,hcardL]
  rw [hbvol]

/-- Normalized Lebesgue measure in the affine chart of the ordinary
simplex. The chart keeps m of the m+1 eigenvalues. -/
def uniformSimplexChart (m : ℕ) : Measure (Fin m→ℝ) :=
  ((m.factorial:ℝ≥0∞)) • (volume.restrict (simplexBody m 1))

theorem uniformSimplexChart_univ (m : ℕ) :
    uniformSimplexChart m Set.univ=1 := by
  simp only [uniformSimplexChart,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,simplexBody_volume]
  exact ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp)

theorem uniformSimplexChart_box_bound (m : ℕ) (S : Finset (Fin m)) {a b : ℝ} (hab : a≤b) :
    uniformSimplexChart m {x | ∀ i∈S,x i∈Icc a b} ≤
      ((m.factorial:ℝ≥0∞)) *
        ((ENNReal.ofReal (b-a))^S.card*((m-S.card).factorial:ℝ≥0∞)⁻¹) := by
  have hᵢ (i : Fin m) : MeasurableSet {x : Fin m→ℝ | x i∈Icc a b} :=
    measurableSet_Icc.preimage (measurable_pi_apply i)
  have hs : MeasurableSet {x : Fin m→ℝ | ∀ i∈S,x i∈Icc a b} := by
    convert MeasurableSet.biInter (Finset.countable_toSet S) (fun i _ => hᵢ i) using 1
    ext x
    simp
  rw [uniformSimplexChart,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hs,Set.inter_comm]
  exact mul_le_mul_right (simplexBody_box_volume_le m S hab) _

def completedSpectrum {m : ℕ} (v : Fin m→ℝ) : Fin (m+1)→ℝ :=
  Fin.cons (1-∑ i,v i) v

theorem completedSpectrum_simplex {m : ℕ} {v : Fin m→ℝ} (h : v∈simplexBody m 1) :
    completedSpectrum v∈stdSimplex ℝ (Fin (m+1)) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => h.1 j) i
    exact sub_nonneg.mpr h.2
  · rw [Fin.sum_univ_succ]
    change 1-(∑ i,v i)+(∑ i,v i)=1
    ring

#print axioms simplexBody_box_volume_le
#print axioms uniformSimplexChart_box_bound
#print axioms completedSpectrum_simplex
end
end SeparableVolume
