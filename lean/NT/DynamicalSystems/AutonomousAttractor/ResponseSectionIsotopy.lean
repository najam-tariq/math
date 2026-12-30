import NT.DynamicalSystems.AutonomousAttractor.ResponseIsotopyAngle

namespace AutonomousStrange.BaseProjective

open Filter Function Set Topology
open scoped Topology
noncomputable section

open ResponseTriangular

def isoParam (p : Parameter) (s : ℝ) : Small :=
  ⟨sectionCutoff s*(stretchParameter p.2.1).1,by
    rw [abs_mul,abs_of_nonneg (sectionCutoff_mem s).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (sectionCutoff_mem s).2).trans_lt
      (stretchParameter p.2.1).2⟩

def isoScale (i : SmoothResponseChoice) (s : ℝ) : ℝ :=
  1-sectionCutoff s+sectionCutoff s*responseChoiceRho i

theorem isoScale_pos (i : SmoothResponseChoice) (s : ℝ) : 0 < isoScale i s := by
  rcases (sectionCutoff_mem s).1.eq_or_lt with h|h
  · simp [isoScale,← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (sectionCutoff_mem s).2)
      (mul_pos h (responseChoiceRho_pos i))

def isoFiber (p : Parameter) (s : ℝ) : UnitAddCircle ≃ₜ UnitAddCircle :=
  phaseCircle.trans ((mobiusHomeomorph (isoParam p s)).trans phaseCircle.symm)

theorem isoFiber_angle (p : Parameter) (s x : ℝ) :
    (mobiusAngle (isoParam p s).1 x:UnitAddCircle)=isoFiber p s (x:UnitAddCircle) := by
  apply phaseCircle.injective
  rw [mobiusAngle_projects]
  change _=phaseCircle (phaseCircle.symm (mobius (isoParam p s) (phaseCircle (x:UnitAddCircle))))
  rw [phaseCircle.apply_symm_apply]

theorem isoFiber_inv_angle (p : Parameter) (s x : ℝ) :
    (mobiusAngle (-(isoParam p s).1) x:UnitAddCircle)=(isoFiber p s).symm (x:UnitAddCircle) := by
  apply phaseCircle.injective
  change phaseCircle (mobiusAngle (opposite (isoParam p s)).1 x:UnitAddCircle) = _
  rw [mobiusAngle_projects]
  change _=phaseCircle (phaseCircle.symm (mobius (opposite (isoParam p s)) (phaseCircle (x:UnitAddCircle))))
  rw [phaseCircle.apply_symm_apply]

def isotopyForward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ)
    (z : SectionState) : SectionState :=
  let r := sectionCutoff s
  ((z.1.1+((r*p.1:ℝ):UnitAddCircle),z.1.2+((r*β:ℝ):UnitAddCircle)),
    (isoFiber p s z.2.1+((r*(BaseSine.sine z.1.1+p.2.2):ℝ):UnitAddCircle),
      isoScale i s*z.2.2+r*responseChoiceForce i z.1.1 z.2.1))

def isotopyBackward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ)
    (z : SectionState) : SectionState :=
  let r := sectionCutoff s
  let θ := z.1.1-((r*p.1:ℝ):UnitAddCircle)
  let x := (isoFiber p s).symm (z.2.1-((r*(BaseSine.sine θ+p.2.2):ℝ):UnitAddCircle))
  ((θ,z.1.2-((r*β:ℝ):UnitAddCircle)),
    (x,(z.2.2-r*responseChoiceForce i θ x)/isoScale i s))

theorem isotopyBackward_forward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ)
    (z : SectionState) : isotopyBackward p β i s (isotopyForward p β i s z)=z := by
  simp only [isotopyBackward,isotopyForward,add_sub_cancel_right,Homeomorph.symm_apply_apply,
    mul_div_cancel_left₀ _ (isoScale_pos i s).ne',Prod.eta]

theorem isotopyForward_backward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ)
    (z : SectionState) : isotopyForward p β i s (isotopyBackward p β i s z)=z := by
  simp only [isotopyForward,isotopyBackward,sub_add_cancel,Homeomorph.apply_symm_apply,
    mul_div_cancel₀ _ (isoScale_pos i s).ne',Prod.eta]

def isoLiftForward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ) (v : V) : V :=
  let r := sectionCutoff s
  ((v.1.1+r*p.1,v.1.2+r*β),
    (mobiusAngle (isoParam p s).1 v.2.1+r*(BaseSine.sine (v.1.1:UnitAddCircle)+p.2.2),
      isoScale i s*v.2.2+r*forceLift i (v.1.1,v.2.1)))

def isoLiftBackward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ) (v : V) : V :=
  let r := sectionCutoff s
  let θ := v.1.1-r*p.1
  let x := mobiusAngle (-(isoParam p s).1) (v.2.1-r*(BaseSine.sine (θ:UnitAddCircle)+p.2.2))
  ((θ,v.1.2-r*β),(x,(v.2.2-r*forceLift i (θ,x))/isoScale i s))

theorem isoLiftForward_projects (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ) (v : V) :
    reduceSection (isoLiftForward p β i s v)=isotopyForward p β i s (reduceSection v) := by
  apply Prod.ext
  · apply Prod.ext <;> simp only [reduceSection,isoLiftForward,isotopyForward,AddCircle.coe_add]
  · apply Prod.ext
    · simp only [reduceSection,isoLiftForward,isotopyForward,AddCircle.coe_add,isoFiber_angle]
    · rfl

theorem isoLiftBackward_projects (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ) (v : V) :
    reduceSection (isoLiftBackward p β i s v)=isotopyBackward p β i s (reduceSection v) := by
  apply Prod.ext
  · apply Prod.ext <;> simp only [reduceSection,isoLiftBackward,isotopyBackward,AddCircle.coe_sub]
  · apply Prod.ext
    · simp only [reduceSection,isoLiftBackward,isotopyBackward,AddCircle.coe_sub,isoFiber_inv_angle]
    · simp only [reduceSection,isoLiftBackward,isotopyBackward,forceLift,AddCircle.coe_sub,isoFiber_inv_angle]

theorem isoScale_contDiff (i : SmoothResponseChoice) :
    ContDiff ℝ chartSmoothOrder (isoScale i) :=
  (contDiff_const.sub sectionCutoff_smooth).add (sectionCutoff_smooth.mul contDiff_const)

theorem isoLiftForward_contDiff (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) :
    ContDiff ℝ chartSmoothOrder (uncurry (isoLiftForward p β i)) := by
  have hs : ContDiff ℝ chartSmoothOrder (fun z : ℝ×V => sectionCutoff z.1) :=
    sectionCutoff_smooth.comp contDiff_fst
  have hθ : ContDiff ℝ chartSmoothOrder (fun z : ℝ×V => z.2.1.1) := contDiff_snd.fst.fst
  have hφ : ContDiff ℝ chartSmoothOrder (fun z : ℝ×V => z.2.1.2) := contDiff_snd.fst.snd
  have hx : ContDiff ℝ chartSmoothOrder (fun z : ℝ×V => z.2.2.1) := contDiff_snd.snd.fst
  have hu : ContDiff ℝ chartSmoothOrder (fun z : ℝ×V => z.2.2.2) := contDiff_snd.snd.snd
  have ht : ContDiff ℝ chartSmoothOrder (fun z : ℝ×V => (isoParam p z.1).1) :=
    hs.mul contDiff_const
  have hm := mobiusAngle_contDiff_comp ht hx (fun z => (isoParam p z.1).2)
  have hc : ContDiff ℝ chartSmoothOrder (forceLift i) := responseChoiceForce_smooth i
  exact ((hθ.add (hs.mul contDiff_const)).prodMk (hφ.add (hs.mul contDiff_const))).prodMk
    ((hm.add (hs.mul ((sineReal_contDiff.comp hθ).add contDiff_const))).prodMk
      (((isoScale_contDiff i).comp contDiff_fst).mul hu |>.add (hs.mul (hc.comp (hθ.prodMk hx)))))

theorem isoLiftBackward_contDiff (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) :
    ContDiff ℝ chartSmoothOrder (uncurry (isoLiftBackward p β i)) := by
  let θ (z : ℝ×V) := z.2.1.1-sectionCutoff z.1*p.1
  let y (z : ℝ×V) := z.2.2.1-sectionCutoff z.1*(BaseSine.sine (θ z:UnitAddCircle)+p.2.2)
  let x (z : ℝ×V) := mobiusAngle (-(isoParam p z.1).1) (y z)
  have hs : ContDiff ℝ chartSmoothOrder (fun z : ℝ×V => sectionCutoff z.1) :=
    sectionCutoff_smooth.comp contDiff_fst
  have hθ : ContDiff ℝ chartSmoothOrder θ := contDiff_snd.fst.fst.sub (hs.mul contDiff_const)
  have hy : ContDiff ℝ chartSmoothOrder y :=
    contDiff_snd.snd.fst.sub (hs.mul ((sineReal_contDiff.comp hθ).add contDiff_const))
  have ht : ContDiff ℝ chartSmoothOrder (fun z : ℝ×V => -(isoParam p z.1).1) :=
    (hs.mul contDiff_const).neg
  have hx : ContDiff ℝ chartSmoothOrder x :=
    mobiusAngle_contDiff_comp ht hy (fun z => by simpa only [abs_neg] using (isoParam p z.1).2)
  have hc : ContDiff ℝ chartSmoothOrder (forceLift i) := responseChoiceForce_smooth i
  have hu : ContDiff ℝ chartSmoothOrder
      (fun z : ℝ×V => (z.2.2.2-sectionCutoff z.1*forceLift i (θ z,x z))/isoScale i z.1) :=
    (contDiff_snd.snd.snd.sub (hs.mul (hc.comp (hθ.prodMk hx)))).div
      ((isoScale_contDiff i).comp contDiff_fst) (fun z => (isoScale_pos i z.1).ne')
  exact (hθ.prodMk (contDiff_snd.fst.snd.sub (hs.mul contDiff_const))).prodMk (hx.prodMk hu)

theorem reduceSection_openQuotient : IsOpenQuotientMap reduceSection := by
  have hC : IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)) := QuotientAddGroup.isOpenQuotientMap_mk
  have hI : IsOpenQuotientMap (id : ℝ→ℝ) := IsOpenQuotientMap.id
  exact (hC.prodMap hC).prodMap (hC.prodMap hI)

theorem isotopyForward_continuous (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) :
    Continuous (uncurry (isotopyForward p β i)) := by
  have hQ := (IsOpenQuotientMap.id : IsOpenQuotientMap (id : ℝ→ℝ)).prodMap reduceSection_openQuotient
  apply hQ.continuous_comp_iff.mp
  have he : uncurry (isotopyForward p β i) ∘ Prod.map id reduceSection =
      reduceSection ∘ uncurry (isoLiftForward p β i) := by
    funext z
    exact (isoLiftForward_projects p β i z.1 z.2).symm
  rw [he]
  exact reduceSection_openQuotient.continuous.comp (isoLiftForward_contDiff p β i).continuous

theorem isotopyBackward_continuous (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) :
    Continuous (uncurry (isotopyBackward p β i)) := by
  have hQ := (IsOpenQuotientMap.id : IsOpenQuotientMap (id : ℝ→ℝ)).prodMap reduceSection_openQuotient
  apply hQ.continuous_comp_iff.mp
  have he : uncurry (isotopyBackward p β i) ∘ Prod.map id reduceSection =
      reduceSection ∘ uncurry (isoLiftBackward p β i) := by
    funext z
    exact (isoLiftBackward_projects p β i z.1 z.2).symm
  rw [he]
  exact reduceSection_openQuotient.continuous.comp (isoLiftBackward_contDiff p β i).continuous

def sectionIsotopy (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ) :
    SectionState ≃ₜ SectionState where
  toFun := isotopyForward p β i s
  invFun := isotopyBackward p β i s
  left_inv := isotopyBackward_forward p β i s
  right_inv := isotopyForward_backward p β i s
  continuous_toFun := (isotopyForward_continuous p β i).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (isotopyBackward_continuous p β i).comp (continuous_const.prodMk continuous_id)

theorem isoFiber_left (p : Parameter) (s : ℝ) (hs : sectionCutoff s=0) (x : UnitAddCircle) :
    isoFiber p s x=x := by
  change phaseCircle.symm (mobius (isoParam p s) (phaseCircle x))=x
  have h : mobius (isoParam p s) (phaseCircle x)=phaseCircle x := by
    apply Subtype.ext
    simp [mobiusValue,isoParam,hs]
  rw [h,phaseCircle.symm_apply_apply]

theorem sectionIsotopy_left (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) {s : ℝ}
    (hs : s≤1/3) (z : SectionState) : sectionIsotopy p β i s z=z := by
  have h := sectionCutoff_left hs
  change isotopyForward p β i s z=z
  simp [isotopyForward,h,isoScale,isoFiber_left p s h,AddCircle.coe_zero,Prod.eta]

theorem sectionIsotopy_right (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) {s : ℝ}
    (hs : (2/3:ℝ) ≤ s) (z : SectionState) : sectionIsotopy p β i s z=sectionReturn p β i z := by
  have h := sectionCutoff_right hs
  have ht : isoParam p s=stretchParameter p.2.1 :=
    Subtype.ext (by simp [isoParam,h])
  have hf : isoFiber p s=stretch p.2.1 := by rw [isoFiber,stretch,ht]
  change isotopyForward p β i s z=sectionReturn p β i z
  simp [isotopyForward,sectionReturn,baseReturn,runForward,BaseSine.forcing,
    h,isoScale,hf,AddCircle.coe_add,add_assoc]

#print axioms isoLiftForward_projects
#print axioms isoLiftBackward_projects
#print axioms isoLiftForward_contDiff
#print axioms isoLiftBackward_contDiff
#print axioms sectionIsotopy_left
#print axioms sectionIsotopy_right

end
end AutonomousStrange.BaseProjective
