import NT.DynamicalSystems.AutonomousAttractor.ResponseReturnTimeGrowth
import NT.DynamicalSystems.AutonomousAttractor.CosineSuspension

namespace AutonomousStrange.BaseProjective

open Filter Function MeasureTheory Set
open scoped Topology BigOperators
noncomputable section

open ResponseTriangular

def sectionBackward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : SectionState) : SectionState :=
  let f := (baseReturn p).symm (q.1.1,q.2.1)
  ((f.1,q.1.2-(β:UnitAddCircle)),(f.2,
    (q.2.2-responseChoiceForce i f.1 f.2)/responseChoiceRho i))

theorem continuous_choice_force (i : SmoothResponseChoice) :
    Continuous (fun x : Torus => responseChoiceForce i x.1 x.2) := by
  obtain ⟨K,hK⟩ := responseChoiceOn_lipschitz (X := Torus) i LipschitzWith.prod_fst LipschitzWith.prod_snd
  exact hK.continuous

theorem continuous_sectionReturn (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) :
    Continuous (sectionReturn p β i) := by
  let read (q : SectionState) := (q.1.1,q.2.1)
  have hRead : Continuous read := continuous_fst.fst.prodMk continuous_snd.fst
  have hF := (baseReturn p).continuous.comp hRead
  have hφ : Continuous (fun q : SectionState => q.1.2+(β:UnitAddCircle)) :=
    continuous_fst.snd.add continuous_const
  have hu : Continuous (fun q : SectionState =>
      responseChoiceRho i*q.2.2+responseChoiceForce i q.1.1 q.2.1) :=
    (continuous_const.mul continuous_snd.snd).add ((continuous_choice_force i).comp hRead)
  exact (hF.fst.prodMk hφ).prodMk (hF.snd.prodMk hu)

theorem continuous_sectionBackward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) :
    Continuous (sectionBackward p β i) := by
  let read (q : SectionState) := (q.1.1,q.2.1)
  have hRead : Continuous read := continuous_fst.fst.prodMk continuous_snd.fst
  have hF := (baseReturn p).symm.continuous.comp hRead
  have hφ : Continuous (fun q : SectionState => q.1.2-(β:UnitAddCircle)) :=
    continuous_fst.snd.sub continuous_const
  have hu : Continuous (fun q : SectionState =>
      (q.2.2-responseChoiceForce i ((baseReturn p).symm (read q)).1
        ((baseReturn p).symm (read q)).2)/responseChoiceRho i) :=
    (continuous_snd.snd.sub ((continuous_choice_force i).comp hF)).div_const _
  exact (hF.fst.prodMk hφ).prodMk (hF.snd.prodMk hu)

theorem sectionBackward_return (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : SectionState) :
    sectionBackward p β i (sectionReturn p β i q)=q := by
  have hr : responseChoiceRho i ≠ 0 := (responseChoiceRho_pos i).ne'
  simp only [sectionReturn,sectionBackward,Prod.eta,Homeomorph.symm_apply_apply,add_sub_cancel_right,
    add_sub_cancel_right, mul_div_cancel_left₀ _ hr]

theorem sectionReturn_backward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : SectionState) :
    sectionReturn p β i (sectionBackward p β i q)=q := by
  have hr : responseChoiceRho i ≠ 0 := (responseChoiceRho_pos i).ne'
  simp only [sectionReturn,sectionBackward,Prod.eta,Homeomorph.apply_symm_apply,sub_add_cancel,
    mul_div_cancel₀ _ hr]

def sectionHomeomorph (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) : SectionState ≃ₜ SectionState where
  toFun := sectionReturn p β i
  invFun := sectionBackward p β i
  left_inv := sectionBackward_return p β i
  right_inv := sectionReturn_backward p β i
  continuous_toFun := continuous_sectionReturn p β i
  continuous_invFun := continuous_sectionBackward p β i

/-- The suspension clock of the full response return, with the cosine roof
over its second phase. The supplied interval bound is the one in the paper. -/
def responseRoofClock (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ)
    (hRoof : ∀ x, cosineRoof Q c x ∈ Icc (1/2:ℝ) (3/2)) : RoofClock SectionState where
  base := (sectionHomeomorph p β i).toEquiv
  base_measurable := (continuous_sectionReturn p β i).measurable
  base_inv_measurable := (continuous_sectionBackward p β i).measurable
  roof := fun q => circleRoof Q c q.1.2
  roof_measurable := ((continuous_circleRoof hQ c).comp continuous_fst.snd).measurable
  lower := 1/2
  lower_pos := by norm_num
  lower_le := fun q => by
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective q.1.2
    change (1/2:ℝ)≤circleRoof Q c q.1.2
    rw [← hx,circleRoof_coe]
    exact (hRoof x).1

section Clock
variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (hRoof : ∀ x, cosineRoof Q c x ∈ Icc (1/2:ℝ) (3/2))

local notation "C" => responseRoofClock p β i hQ c hRoof

theorem responseClock_iterate_nat (q : SectionState) (n : ℕ) :
    (C).iterate (n:ℤ) q = ((sectionReturn p β i)^[n]) q := by
  simp only [RoofClock.iterate,zpow_natCast,Equiv.Perm.coe_pow]
  rfl

theorem sectionReturn_phase_two_iterate (q : SectionState) (n : ℕ) :
    (((sectionReturn p β i)^[n]) q).1.2=q.1.2+n • (β:UnitAddCircle) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (((sectionReturn p β i)^[n]) q).1.2 + (β:UnitAddCircle)=_
    rw [ih,succ_nsmul,add_left_comm (q.1.2),← add_assoc]
    abel

theorem responseClock_iterate_phi (q : SectionState) (n : ℕ) :
    ((C).iterate (n:ℤ) q).1.2=q.1.2+n • (β:UnitAddCircle) := by
  rw [responseClock_iterate_nat]
  exact sectionReturn_phase_two_iterate p β i q n

/-- The return times of the full response clock are the literal roof sums
used in the derivative calculation. -/
theorem responseClock_height_nat (q : V) (n : ℕ) :
    (C).height (reduceSection q) (n:ℤ)=roofSum Q β c n q.1.2 := by
  induction n with
  | zero => simp [roofSum]
  | succ n ih =>
    rw [Nat.cast_succ,RoofClock.height_succ,ih]
    simp only [roofSum,Finset.sum_range_succ]
    congr 1
    change circleRoof Q c ((C).iterate (n:ℤ) (reduceSection q)).1.2 =
      cosineRoof Q c (q.1.2+(n:ℝ)*β)
    rw [responseClock_iterate_phi]
    change circleRoof Q c ((q.1.2:UnitAddCircle)+n • (β:UnitAddCircle)) = _
    rw [← AddCircle.coe_nsmul,← AddCircle.coe_add,nsmul_eq_mul,circleRoof_coe]

theorem continuous_responseClock_height (n : ℕ) :
    Continuous (fun q : VT => (C).height (reduceSection q.1) (n:ℤ)) := by
  have hR (j : ℕ) : Continuous (fun q : VT => cosineRoof Q c (q.1.1.2+(j:ℝ)*β)) :=
    (cosineRoof_smooth hQ c).continuous.comp (continuous_fst.fst.snd.add continuous_const)
  have he : (fun q : VT => (C).height (reduceSection q.1) (n:ℤ)) =
      fun q : VT => roofSum Q β c n q.1.1.2 := by
    funext q
    exact responseClock_height_nat p β i hQ c hRoof q.1 n
  rw [he]
  exact continuous_finset_sum _ fun j _ => hR j

end Clock

#print axioms sectionHomeomorph
#print axioms responseRoofClock
#print axioms responseClock_height_nat
#print axioms continuous_responseClock_height

end
end AutonomousStrange.BaseProjective
