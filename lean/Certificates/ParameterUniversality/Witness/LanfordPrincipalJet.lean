import Witness.LanfordTipQuadratic
import Witness.LanfordJetDoeblin

namespace FeigenbaumTangency
open Set Function
open scoped Topology
noncomputable section

private theorem shapeRealIterated_smooth {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f)
    (n : ℕ) : ContDiff ℝ shapeSmoothOrder (iteratedDeriv n f) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private theorem realReturnFourthPrincipal_smooth {F h : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hh : ContDiff ℝ shapeSmoothOrder h) :
    ContDiff ℝ shapeSmoothOrder (realReturnFourthPrincipal F h) := by
  let U := fun x : ℝ => F 1*x
  let V := F ∘ U
  have hU : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hV : ContDiff ℝ shapeSmoothOrder V := hF.comp hU
  have hUd := (contDiff_infty_iff_deriv.mp hU).2
  have hVd := (contDiff_infty_iff_deriv.mp hV).2
  have hA := ((contDiff_infty_iff_deriv.mp hF).2).comp hV
  have hD := shapeRealIterated_smooth hh 4
  exact contDiff_const.mul (((hVd.pow 4).mul (hD.comp hV)).add
    ((hA.mul (hUd.pow 4)).mul (hD.comp hU)))

private theorem realReturnFourthPrincipal_even {F h : ℝ→ℝ}
    (hF : Function.Even F) (hh : Function.Even h) :
    Function.Even (realReturnFourthPrincipal F h) := by
  let U := fun x : ℝ => F 1*x
  let V := F ∘ U
  have hU (x : ℝ) : U (-x)= -U x := by dsimp [U]; rw [mul_neg]
  have hV : Function.Even V := by
    intro x
    change F (U (-x))=F (U x)
    rw [hU,hF]
  have hUD (x : ℝ) : deriv U x=F 1 := by
    simpa only [U,id_eq,mul_one] using (((hasDerivAt_id x).const_mul (F 1)).deriv)
  have hD : Function.Even (iteratedDeriv 4 h) := by
    intro x
    simpa only [show (-1:ℝ)^4=1 by norm_num,one_mul] using real_even_jet_at_neg hh 4 x
  intro x
  change (F 1)⁻¹*((deriv V (-x))^4*iteratedDeriv 4 h (V (-x))+
      deriv F (V (-x))*(deriv U (-x))^4*iteratedDeriv 4 h (U (-x)))=
    (F 1)⁻¹*((deriv V x)^4*iteratedDeriv 4 h (V x)+
      deriv F (V x)*(deriv U x)^4*iteratedDeriv 4 h (U x))
  rw [even_derivative_odd hV,hV,hUD,hUD,hU,hD]
  ring

private theorem realReturnFourthPrincipal_add (F : ℝ→ℝ) {f g : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g) :
    realReturnFourthPrincipal F (f+g)=
      realReturnFourthPrincipal F f+realReturnFourthPrincipal F g := by
  have h4 : (↑(4:ℕ):WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have h (x : ℝ) : iteratedDeriv 4 (f+g) x=iteratedDeriv 4 f x+iteratedDeriv 4 g x :=
    iteratedDeriv_add (hf.of_le h4).contDiffAt (hg.of_le h4).contDiffAt
  funext x
  simp only [realReturnFourthPrincipal,Pi.add_apply,h]
  ring

private theorem realReturnFourthPrincipal_smul (F : ℝ→ℝ) (r : ℝ) (f : ℝ→ℝ) :
    realReturnFourthPrincipal F (r • f)=r • realReturnFourthPrincipal F f := by
  have h (x : ℝ) : iteratedDeriv 4 (r • f) x=r*iteratedDeriv 4 f x :=
    iteratedDeriv_const_mul_field r f
  funext x
  simp only [realReturnFourthPrincipal,Pi.smul_apply,smul_eq_mul,h]
  ring

def realPrincipalOnDirections {F : ℝ→ℝ} (hF : ContDiff ℝ shapeSmoothOrder F)
    (hEven : Function.Even F) : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections where
  toFun h := ⟨realFlatPrimitive 4 (realReturnFourthPrincipal F h.val),
    realFlatPrimitive_smooth 4 (realReturnFourthPrincipal_smooth hF h.property.1),
    realFlatPrimitive_four_even (realReturnFourthPrincipal_even hEven h.property.2.1),
    realFlatPrimitive_succ_at_tip 3 _⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    change realFlatPrimitive 4 (realReturnFourthPrincipal F (f.val+g.val))=
      realFlatPrimitive 4 (realReturnFourthPrincipal F f.val)+
        realFlatPrimitive 4 (realReturnFourthPrincipal F g.val)
    rw [realReturnFourthPrincipal_add F f.property.1 g.property.1]
    exact realFlatPrimitive_add 4 (realReturnFourthPrincipal_smooth hF f.property.1)
      (realReturnFourthPrincipal_smooth hF g.property.1)
  map_smul' := by
    intro r f
    apply Subtype.ext
    change realFlatPrimitive 4 (realReturnFourthPrincipal F (r • f.val))=
      r • realFlatPrimitive 4 (realReturnFourthPrincipal F f.val)
    rw [realReturnFourthPrincipal_smul,realFlatPrimitive_smul]

private theorem realFlatPrimitive_sub (n : ℕ) {f g : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g) :
    realFlatPrimitive n (f-g)=realFlatPrimitive n f-realFlatPrimitive n g := by
  have h := realFlatPrimitive_add n (hf.sub hg) hg
  change realFlatPrimitive n ((f-g)+g)=realFlatPrimitive n (f-g)+realFlatPrimitive n g at h
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem LanfordBranchSetup.real_principal_on_jets_bound {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    (H : LanfordCoefficientEnclosure u ν) (f : oldSmoothEvenDirections) :
    ‖oldRealJetDense 4 (realPrincipalOnDirections B.branch.smoothF B.chart.evenF f)‖≤
      ((3:ℝ)/5)*‖oldRealJetDense 4 f‖ := by
  let Q := realPrincipalOnDirections B.branch.smoothF B.chart.evenF
  let D := ‖oldRealJetDense 4 f‖
  have hD : 0≤D := norm_nonneg _
  have hFull : FiniteJetBound 4 f.val (Icc (-1:ℝ) 1) D :=
    (oldRealFullJet_norm_iff 4 f.val f.property.1 hD).mp le_rfl
  have hLow : FiniteJetBound 3 f.val (Icc (-1:ℝ) 1) D :=
    fun j hj x hx => hFull j (hj.trans (by decide)) x hx
  obtain ⟨_,_,hBound⟩ := B.normalized_return_fourth_order_split H
  have h := realFlatPrimitive_jet_bound 4 (realReturnFourthPrincipal_smooth B.branch.smoothF f.property.1)
    (show 0≤((3:ℝ)/5)*D by positivity) (fun x hx => (hBound f.val f.property.1 D hD D hD hLow (hFull 4 le_rfl) x hx).1)
  change ‖oldRealFullJet 4 (Q f).val (Q f).property.1‖≤((3:ℝ)/5)*D
  exact (oldRealFullJet_norm_iff _ _ _ (by positivity)).mpr h

/-- On smooth jets the full real return differs from the
reconstructed principal operator by a map bounded in the
lower-jet norm alone. -/
theorem LanfordBranchSetup.real_principal_remainder_weak_bound {u : ℝ} {ν : ℕ→ℝ}
    {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    (H : LanfordCoefficientEnclosure u ν) :
    ∃ C≥0, ∀ f : oldSmoothEvenDirections,
      ‖oldRealJetDense 4 ((normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
        B.branch.critical_value B.real_scale_ne_zero-realPrincipalOnDirections B.branch.smoothF B.chart.evenF) f)‖≤
          C*‖oldRealLowerProjection (oldRealJetDense 4 f)‖ := by
  let A := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero
  let Q := realPrincipalOnDirections B.branch.smoothF B.chart.evenF
  obtain ⟨C,hC,hSplit⟩ := B.normalized_return_fourth_order_split H
  obtain ⟨M,hM,hLow⟩ := normalizedRealReturnTangent_jetBound F B.branch.smoothF
    B.real_tangent_inner_maps.1 B.real_tangent_inner_maps.2 3
  refine ⟨C+M,by linarith only [hC,hM],fun f => ?_⟩
  let E := ‖oldRealLowerProjection (oldRealJetDense 4 f)‖
  let D := ‖oldRealJetDense 4 f‖
  let g := (A f).val
  let w := realReturnFourthPrincipal F f.val
  have hE : 0≤E := norm_nonneg _
  have hD : 0≤D := norm_nonneg _
  have h3 : FiniteJetBound 3 f.val (Icc (-1:ℝ) 1) E := by
    rw [show E=‖oldRealLowerProjection (oldRealJetDense 4 f)‖ from rfl,oldRealLowerProjection_apply_jet]
    exact (oldRealFullJet_norm_iff 3 f.val f.property.1 (norm_nonneg _)).mp le_rfl
  have h4 : FiniteJetBound 4 f.val (Icc (-1:ℝ) 1) D :=
    (oldRealFullJet_norm_iff 4 f.val f.property.1 hD).mp le_rfl
  have hg := (A f).property.1
  have hw := realReturnFourthPrincipal_smooth B.branch.smoothF f.property.1
  have hG : g=realFlatPrimitive 4 (iteratedDeriv 4 g)+realTipQuadratic (iteratedDeriv 2 g 0) :=
    real_normalized_even_flat_decomposition hg (A f).property.2.1 (A f).property.2.2
  have hID : ((A-Q) f).val =
      realFlatPrimitive 4 (iteratedDeriv 4 g-w)+realTipQuadratic (iteratedDeriv 2 g 0) := by
    change g-realFlatPrimitive 4 w=_
    rw [realFlatPrimitive_sub 4 (shapeRealIterated_smooth hg 4) hw]
    nth_rewrite 1 [hG]
    abel
  have hJ := realFlatPrimitive_jet_bound 4 ((shapeRealIterated_smooth hg 4).sub hw)
    (mul_nonneg hC hE) (fun x hx => (hSplit f.val f.property.1 E hE D hD h3 (h4 4 le_rfl) x hx).2)
  have hTip : |iteratedDeriv 2 g 0|≤M*E :=
    hLow f.val f.property.1 E hE h3 2 (by decide) 0 (by norm_num)
  have hQ := realTipQuadratic_jet_bound (mul_nonneg (by linarith only [hM]) hE) hTip
  have hB := FiniteJetBound.add
    (realFlatPrimitive_smooth 4 ((shapeRealIterated_smooth hg 4).sub hw))
    (realTipQuadratic_smooth (iteratedDeriv 2 g 0)) hJ hQ
  change ‖oldRealFullJet 4 ((A-Q) f).val ((A-Q) f).property.1‖ ≤ (C+M)*E
  apply (oldRealFullJet_norm_iff _ _ _ (mul_nonneg (by linarith only [hC,hM]) hE)).mpr
  intro j hj x hx
  rw [hID]
  exact (hB j hj x hx).trans_eq (by ring)

#print axioms LanfordBranchSetup.real_principal_on_jets_bound
#print axioms LanfordBranchSetup.real_principal_remainder_weak_bound

end
end FeigenbaumTangency
