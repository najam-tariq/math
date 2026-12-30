import NT.DynamicalSystems.BasinCrisis.NewtonTopRowKernel
import NT.DynamicalSystems.BasinCrisis.NewtonConstructedResidualRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonTopCoefficientVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option synthInstance.maxHeartbeats 150000

/-- The explicit difference of the two top operators when both
are applied to the same older direction. The only lost width is
needed for the three translations of that older direction. -/
def newtonTopMismatch {R s α β : ℝ} (h : s ≤ R)
    (B C : CoupledNewtonData (NewtonAnalytic R)) (Λ M : NewtonAnalytic R)
    (q : NewtonDirections (NewtonAnalytic R)) :
    NewtonAnalytic s × NewtonAnalytic s × NewtonAnalytic s :=
  let r := newtonRestrict h
  let b := retainedTopDifference B C
  let a := q.2.2.2.1
  let v := q.2.2.2.2
  (r ((Λ-M)*q.1+a • b.fm+v • b.fv)-r (newtonShiftAlg R α q.1-newtonShiftAlg R β q.1),
    r (b.D*q.1+a • b.sm+v • b.sv)-r (newtonShiftAlg R α q.2.1-newtonShiftAlg R β q.2.1),
    r (b.U*q.1+b.T*q.2.1+a • b.tm+v • b.tv)-
      r (newtonShiftAlg R α q.2.2.1-newtonShiftAlg R β q.2.2.1))

set_option maxHeartbeats 950000 in
theorem newtonTopMismatch_eq {R s α β : ℝ} (h : s ≤ R)
    (B C : CoupledNewtonData (NewtonAnalytic R)) (Λ M : NewtonAnalytic R)
    (q : NewtonDirections (NewtonAnalytic R)) :
    let r := newtonRestrict h
    let p := newtonDirectionRestrict h q
    newtonTopMismatch (α:=α) (β:=β) h B C Λ M q =
      newtonTopOutput (B.map r) (newtonFast α (r Λ)) (newtonCohomology s α) p -
      newtonTopOutput (C.map r) (newtonFast β (r M)) (newtonCohomology s β) p := by
  rcases q with ⟨x,y,t,a,v⟩
  let r := newtonRestrict h
  let f (j : ℝ) := newtonShiftAlg R j x
  let g (j : ℝ) := newtonShiftAlg R j y
  let k (j : ℝ) := newtonShiftAlg R j t
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change r ((Λ-M)*x+a • (B.fm-C.fm)+v • (B.fv-C.fv))-r (f α-f β) =
      (r Λ*r x-r (f α)+a • r B.fm+v • r B.fv)-(r M*r x-r (f β)+a • r C.fm+v • r C.fv)
    simp only [sub_mul,smul_sub,map_sub,map_add,map_mul,map_smul]
    abel
  · change r ((B.D-C.D)*x+a • (B.sm-C.sm)+v • (B.sv-C.sv))-r (g α-g β) =
      (r y-r (g α)+r B.D*r x+a • r B.sm+v • r B.sv)-
        (r y-r (g β)+r C.D*r x+a • r C.sm+v • r C.sv)
    simp only [sub_mul,smul_sub,map_sub,map_add,map_mul,map_smul]
    abel
  · change r ((B.U-C.U)*x+(B.T-C.T)*y+a • (B.tm-C.tm)+v • (B.tv-C.tv))-r (k α-k β) =
      (r t-r (k α)+r B.U*r x+r B.T*r y+a • r B.tm+v • r B.tv)-
        (r t-r (k β)+r C.U*r x+r C.T*r y+a • r C.tm+v • r C.tv)
    simp only [sub_mul,smul_sub,map_sub,map_add,map_mul,map_smul]
    abel

/-- Replace only the three retained right-hand sides by the exact
forcing for the difference of two corrections. The new coefficient
matrix and the pivots of the new side are unchanged. -/
def newtonTopDifferenceData {R s α β : ℝ} (h : s ≤ R)
    (B C : CoupledNewtonData (NewtonAnalytic R)) (Λ M : NewtonAnalytic R)
    (q : NewtonDirections (NewtonAnalytic R)) : CoupledNewtonData (NewtonAnalytic s) :=
  let r := newtonRestrict h
  let f := newtonTopMismatch (α:=α) (β:=β) h B C Λ M q
  { B.map r with
    fastRhs := r (B.fastRhs-C.fastRhs)-f.1
    slowRhs := r (B.slowRhs-C.slowRhs)-f.2.1
    tangentRhs := r (B.tangentRhs-C.tangentRhs)-f.2.2 }

theorem newton_top_difference_solves {R s α β : ℝ} (h : s ≤ R)
    (B C : CoupledNewtonData (NewtonAnalytic R)) (Λ M : NewtonAnalytic R)
    (p q : NewtonDirections (NewtonAnalytic R))
    (hp : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology R α) p)
    (hq : C.NewtonTopRows (newtonFast β M) (newtonCohomology R β) q) :
    (newtonTopDifferenceData (α:=α) (β:=β) h B C Λ M q).NewtonTopRows
      (newtonFast α (newtonRestrict h Λ)) (newtonCohomology s α) (newtonDirectionRestrict h (p-q)) := by
  let r := newtonRestrict h
  let F := newtonFast α (r Λ)
  let Q := newtonCohomology s α
  let out := newtonTopOutput (B.map r) F Q
  have hp' := newtonTopOutput_of_rows (newtonTopRows_restrict h hp)
  have hq' := newtonTopOutput_of_rows (newtonTopRows_restrict h hq)
  have hf := newtonTopMismatch_eq (α:=α) (β:=β) h B C Λ M q
  have h : out (newtonDirectionRestrict h (p-q)) =
      (r (B.fastRhs-C.fastRhs)-(newtonTopMismatch (α:=α) (β:=β) h B C Λ M q).1,
        r (B.slowRhs-C.slowRhs)-(newtonTopMismatch (α:=α) (β:=β) h B C Λ M q).2.1,
        r (B.tangentRhs-C.tangentRhs)-(newtonTopMismatch (α:=α) (β:=β) h B C Λ M q).2.2) := by
    unfold out
    rw [newtonDirectionRestrict_difference,newtonTopOutput_sub,hp',hf,hq']
    simp only [CoupledNewtonData.map,map_sub,Prod.fst_sub,Prod.snd_sub]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      dsimp only [r,F,Q,Prod.fst_sub,Prod.snd_sub] <;> abel
  exact ⟨congrArg Prod.fst h,congrArg (fun x => x.2.1) h,congrArg (fun x => x.2.2) h⟩

private theorem coefficient_mul_size {s D P : ℝ} {a b : NewtonAnalytic s}
    (hd : ‖a.val‖ ≤ D) (hp : ‖b.val‖ ≤ P) : ‖(a*b).val‖ ≤ D*P :=
  (norm_mul_le _ _).trans (mul_le_mul hd hp (norm_nonneg _) ((norm_nonneg _).trans hd))

private theorem coefficient_smul_size {s D P : ℝ} {a : NewtonAnalytic s} {b : ℂ}
    (hd : ‖a.val‖ ≤ D) (hp : ‖b‖ ≤ P) : ‖(b • a).val‖ ≤ D*P :=
  ((norm_smul_le _ _).trans (mul_le_mul hp hd (norm_nonneg _) ((norm_nonneg _).trans hp))).trans_eq
    (by ring)

set_option maxHeartbeats 1250000 in
/-- Quantitative right-hand side for the actual correction
difference. Coefficient and angle mismatches both multiply the
size of the older solved direction. -/
theorem newton_top_difference_forcing_bound {R s α β D E P : ℝ}
    (h : s < R) (B C : CoupledNewtonData (NewtonAnalytic R)) (Λ M : NewtonAnalytic R)
    (q : NewtonDirections (NewtonAnalytic R)) (hDiag : ‖(Λ-M).val‖ ≤ D)
    (hD : NewtonColumnsBound (retainedTopDifference B C) D)
    (hE : NewtonResidualsBound (retainedTopDifference B C) E)
    (hP : newtonDirectionSize q ≤ P) :
    NewtonResidualsBound (newtonTopDifferenceData (α:=α) (β:=β) h.le B C Λ M q)
      (E+4*D*P+(P/((R-s)/2))*|α-β|) := by
  let r := newtonRestrict h.le
  let b := retainedTopDifference B C
  let a := q.2.2.2.1
  let v := q.2.2.2.2
  let L := (P/((R-s)/2))*|α-β|
  have hd := (norm_nonneg _).trans hDiag
  have hp := (newtonDirectionSize_nonneg _).trans hP
  have hdp := mul_nonneg hd hp
  obtain ⟨hx,hy,ht,hm,hv⟩ := (newtonDirectionSize_le q P).1 hP
  have shift {u : NewtonAnalytic R} (hu : ‖u.val‖ ≤ P) :
      ‖(r (newtonShiftAlg R α u-newtonShiftAlg R β u)).val‖ ≤ L :=
    (newton_restricted_shift_variation h α β u).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hu (half_pos (sub_pos.mpr h)).le) (abs_nonneg _))
  have fact {u v w : NewtonAnalytic R} (hu : ‖u.val‖ ≤ D*P)
      (hv : ‖v.val‖ ≤ D*P) (hw : ‖w.val‖ ≤ D*P) : ‖(u+v+w).val‖ ≤ 3*D*P :=
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hu hv)) hw)).trans_eq (by ring)
  have hfast := fact (coefficient_mul_size hDiag hx) (coefficient_smul_size hD.fm hm)
    (coefficient_smul_size hD.fv hv)
  have hslow := fact (coefficient_mul_size hD.D hx) (coefficient_smul_size hD.sm hm)
    (coefficient_smul_size hD.sv hv)
  have htangent : ‖(b.U*q.1+b.T*q.2.1+a • b.tm+v • b.tv).val‖ ≤ 4*D*P :=
    ((norm_add_le _ _).trans (add_le_add (fact (coefficient_mul_size hD.U hx)
      (coefficient_mul_size hD.T hy) (coefficient_smul_size hD.tm hm))
      (coefficient_smul_size hD.tv hv))).trans_eq (by ring)
  have hF {u v y : NewtonAnalytic R} (hu : ‖u.val‖ ≤ E)
      (hv : ‖v.val‖ ≤ 4*D*P) (hy : ‖y.val‖ ≤ P) :
      ‖(r u-(r v-r (newtonShiftAlg R α y-newtonShiftAlg R β y))).val‖ ≤ E+4*D*P+L :=
    ((norm_sub_le _ _).trans (add_le_add ((newtonRestrict_val_norm_le _ _).trans hu)
      ((norm_sub_le _ _).trans (add_le_add ((newtonRestrict_val_norm_le _ _).trans hv) (shift hy))))).trans_eq
      (by ring)
  exact ⟨hF hE.fast (hfast.trans (by linarith)) hx,
    hF hE.slow (hslow.trans (by linarith)) hy,hF hE.tangent htangent ht⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2600 in
/-- A polynomial loss bound for the exact top forcing when the
retained inputs and the older solved direction have their ordinary
mesh budgets. -/
theorem newton_top_difference_forcing_powers {R s α β K d E e : ℝ}
    (h : s < R) (B C : CoupledNewtonData (NewtonAnalytic R)) (Λ M : NewtonAnalytic R)
    (q : NewtonDirections (NewtonAnalytic R)) (hK : 2 ≤ K) (he : 0 ≤ e)
    (hE : 0 ≤ E) (hd : 0 ≤ d) (hsep : |α-β| ≤ d)
    (hg : 1/((R-s)/2) ≤ K)
    (hDiag : ‖(Λ-M).val‖ ≤ K^21*d)
    (hB : NewtonColumnsBound (retainedTopDifference B C) (K^21*d))
    (hR : NewtonResidualsBound (retainedTopDifference B C) (K^16*(E+e*d)))
    (hP : newtonDirectionSize q ≤ K^46*e) :
    NewtonResidualsBound (newtonTopDifferenceData (α:=α) (β:=β) h.le B C Λ M q) (K^71*(E+e*d)) := by
  let y := E+e*d
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : e*d ≤ y := le_add_of_nonneg_left hE
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have h₂ : (4:ℝ) ≤ K^2 := by nlinarith [sq_nonneg (K-2)]
  have h47 : K^47 ≤ K^69 := pow_le_pow_right₀ hK₁ (by decide)
  have h16 : K^16 ≤ K^69 := pow_le_pow_right₀ hK₁ (by decide)
  have hC := newton_top_difference_forcing_bound (α:=α) (β:=β) h B C Λ M q hDiag hB hR hP
  have hf : 4*(K^21*d)*(K^46*e) ≤ K^69*y := by
    calc
      _ = (4*K^67)*(e*d) := by ring
      _ ≤ (K^2*K^67)*y := mul_le_mul
        (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hK₀ 67)) hy' (by positivity) (by positivity)
      _ = _ := by ring
  have hS : (K^46*e/((R-s)/2))*|α-β| ≤ K^69*y := by
    rw [show (K^46*e/((R-s)/2))*|α-β|=((K^46*e)*(1/((R-s)/2)))*|α-β| by ring]
    calc
      _ ≤ ((K^46*e)*K)*d := mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hsep
        (abs_nonneg _) (by positivity)
      _ = K^47*(e*d) := by ring
      _ ≤ _ := mul_le_mul h47 hy' (by positivity) (by positivity)
  have hb : K^16*y+4*(K^21*d)*(K^46*e)+(K^46*e/((R-s)/2))*|α-β| ≤ K^71*y := by
    have hR₀ := mul_le_mul_of_nonneg_right h16 hy
    calc
      _ ≤ 3*(K^69*y) := by linarith
      _ ≤ (K^2)*(K^69*y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  exact ⟨hC.fast.trans hb,hC.slow.trans hb,hC.tangent.trans hb⟩

#print axioms newtonTopMismatch_eq
#print axioms newton_top_difference_solves
#print axioms newton_top_difference_forcing_bound
#print axioms newton_top_difference_forcing_powers

end
end CoupledNewtonData
end BasinCrisis
