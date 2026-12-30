import NT.DynamicalSystems.BasinCrisis.ExactNearbyDeck

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

abbrev UpperSheetCenter := Circle × ↥(Icc (0:ℝ) highTop)

def upperSheetPoint (x : Circle) (z : UpperSheetCenter) : State := (x,z.1,z.2.val)

def realAngleRep (x : Circle) : ℝ := Classical.choose (QuotientAddGroup.mk_surjective x)

theorem realAngleRep_coe (x : Circle) : (realAngleRep x : Circle)=x :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective x)

def sheetHorizontal (L : LiftState→LiftState) (x : ℝ) (z : UpperSheetCenter) : ℝ :=
  (L (x,realAngleRep z.1,z.2.val)).1

def sheetCenter (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (x : ℝ) (z : UpperSheetCenter) : UpperSheetCenter :=
  let f := F (upperSheetPoint (x:Circle) z)
  (f.2.1,⟨f.2.2,hIn z.2.property⟩)

def ExactAngleDeck (L : LiftState→LiftState) : Prop :=
  ∀ p : LiftState, ∀ j : ℤ, L (p+deckTranslation 0 j)=L p+deckTranslation 0 j

theorem sheetHorizontal_on_real {L : LiftState→LiftState} (hDeck : ExactAngleDeck L)
    (x θ : ℝ) (z : UpperSheetCenter) (hθ : (θ:Circle)=z.1) :
    sheetHorizontal L x z=(L (x,θ,z.2.val)).1 := by
  have hEq : (((realAngleRep z.1-θ):ℝ):Circle)=0 := by
    rw [AddCircle.coe_sub,realAngleRep_coe,hθ,sub_self]
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp hEq
  have hRep : realAngleRep z.1=θ+(j:ℝ) := by
    rw [zsmul_eq_mul,mul_one] at hj
    linarith only [hj]
  have hPoint : ((x,realAngleRep z.1,z.2.val):LiftState)=(x,θ,z.2.val)+deckTranslation 0 j := by
    simp [deckTranslation,hRep]
  unfold sheetHorizontal
  rw [hPoint,hDeck]
  simp [deckTranslation]

theorem sheetCenter_on_real {L : LiftState→LiftState} {F : State→State}
    (hLift : Semiconj liftProjection L F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    (x θ : ℝ) (z : UpperSheetCenter) (hθ : (θ:Circle)=z.1) :
    ((sheetCenter F hIn x z).1,(sheetCenter F hIn x z).2.val)=
      ((((L (x,θ,z.2.val)).2.1:ℝ):Circle),(L (x,θ,z.2.val)).2.2) := by
  have hh := congrArg Prod.snd (hLift.eq (x,θ,z.2.val)).symm
  simpa only [sheetCenter,upperSheetPoint,liftProjection,hθ] using hh

private theorem projected_center_dist (p q : CenterVector) :
    dist (((p.1:ℝ):Circle),p.2) (((q.1:ℝ):Circle),q.2) ≤ ‖p-q‖ := by
  change max (dist (p.1:Circle) (q.1:Circle)) (dist p.2 q.2) ≤
    max ‖p.1-q.1‖ ‖p.2-q.2‖
  apply max_le_max
  · rw [dist_eq_norm,←AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  · rfl

private theorem repr_center_pair (z z' : UpperSheetCenter) :
    ∃ t t' : ℝ, (t:Circle)=z.1 ∧ (t':Circle)=z'.1 ∧
      ‖((t,z.2.val):CenterVector)-(t',z'.2.val)‖=dist z z' := by
  let t := realAngleRep z.1
  obtain ⟨t',ht',hDist⟩ := nearby_circle_representative t z'.1
  refine ⟨t,t',realAngleRep_coe z.1,ht',?_⟩
  change max ‖t-t'‖ ‖z.2.val-z'.2.val‖=max (dist z.1 z'.1) (dist z.2.val z'.2.val)
  rw [Real.norm_eq_abs,abs_sub_comm t t',hDist,realAngleRep_coe,dist_comm z'.1 z.1]
  rfl

set_option maxHeartbeats 1600000 in
/-- First and second derivative blocks of the real lift give
the genuine metric estimates on the physical center band.
The use of distance-minimizing lifts makes the result global
in the angle coordinate. -/
theorem physical_sheet_bounds {L : LiftState→LiftState} (hL : Differentiable ℝ L)
    (hDeck : ExactAngleDeck L)
    {F : State→State} (hLift : Semiconj liftProjection L F)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    {Λ A B : ℝ}
    (hD : ∀ p : LiftState, p.2.2∈Icc 0 highTop →
      Λ ≤ derivativeBlockA (fderiv ℝ L p) ∧
      ‖derivativeBlockB (fderiv ℝ L p)‖ ≤ A ∧
      ‖derivativeBlockC (fderiv ℝ L p)‖ ≤ B ∧
      ‖derivativeBlockD (fderiv ℝ L p)‖ ≤ B) :
    ExpandingSheetBounds (sheetHorizontal L) (sheetCenter F hIn) Λ A B := by
  have hdh (v : CenterVector) (x : ℝ) :
      HasDerivAt (fun y : ℝ => L (y,v)) (fderiv ℝ L (x,v) (1,0)) x :=
    (hL _).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
  have hdh₁ (v : CenterVector) (x : ℝ) :
      HasDerivAt (fun y : ℝ => (L (y,v)).1) ((fderiv ℝ L (x,v) (1,0)).1) x :=
    ((ContinuousLinearMap.fst ℝ ℝ CenterVector).hasFDerivAt).comp_hasDerivAt _ (hdh v x)
  have hdh₂ (v : CenterVector) (x : ℝ) :
      HasDerivAt (fun y : ℝ => (L (y,v)).2) ((fderiv ℝ L (x,v) (1,0)).2) x :=
    ((ContinuousLinearMap.snd ℝ ℝ CenterVector).hasFDerivAt).comp_hasDerivAt _ (hdh v x)
  have hdcB (x : ℝ) (v : CenterVector) : HasFDerivAt (fun u : CenterVector => (L (x,u)).1)
      (derivativeBlockB (fderiv ℝ L (x,v))) v := by
    have hh := (hL (x,v)).hasFDerivAt.comp v
      (((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)))
    exact hh.fst
  have hdcD (x : ℝ) (v : CenterVector) : HasFDerivAt (fun u : CenterVector => (L (x,u)).2)
      (derivativeBlockD (fderiv ℝ L (x,v))) v := by
    have hh := (hL (x,v)).hasFDerivAt.comp v
      (((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)))
    exact hh.snd
  let K := (univ : Set ℝ) ×ˢ Icc (0:ℝ) highTop
  have hK : Convex ℝ K := convex_univ.prod (convex_Icc _ _)
  constructor
  · intro z x y hxy
    let t := realAngleRep z.1
    have ht : (t:Circle)=z.1 := realAngleRep_coe _
    rw [sheetHorizontal_on_real hDeck x t z ht,sheetHorizontal_on_real hDeck y t z ht]
    apply mul_sub_le_image_sub_of_le_deriv (fun s => (hdh₁ (t,z.2.val) s).differentiableAt) _ hxy
    intro s
    rw [(hdh₁ (t,z.2.val) s).deriv]
    exact (hD (s,t,z.2.val) z.2.property).1
  · intro x z z'
    obtain ⟨t,t',ht,ht',hNorm⟩ := repr_center_pair z z'
    rw [sheetHorizontal_on_real hDeck x t z ht,sheetHorizontal_on_real hDeck x t' z' ht',←hNorm,←Real.norm_eq_abs]
    exact hK.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun v _ => (hdcB x v).hasFDerivWithinAt)
      (fun v hv => (hD (x,v) hv.2).2.1) ⟨mem_univ _,z'.2.property⟩ ⟨mem_univ _,z.2.property⟩
  · intro x y z
    let t := realAngleRep z.1
    have ht : (t:Circle)=z.1 := realAngleRep_coe _
    have hx := sheetCenter_on_real hLift (hIn:=hIn) x t z ht
    have hy := sheetCenter_on_real hLift (hIn:=hIn) y t z ht
    change dist ((sheetCenter F hIn x z).1,(sheetCenter F hIn x z).2.val)
      ((sheetCenter F hIn y z).1,(sheetCenter F hIn y z).2.val) ≤ _
    rw [hx,hy,←Real.norm_eq_abs]
    refine (projected_center_dist _ _).trans ?_
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ => (hdh₂ (t,z.2.val) a).hasDerivWithinAt)
      (fun a _ => (hD (a,t,z.2.val) z.2.property).2.2.1) (mem_univ y) (mem_univ x)
  · intro x z z'
    obtain ⟨t,t',ht,ht',hNorm⟩ := repr_center_pair z z'
    have hx := sheetCenter_on_real hLift (hIn:=hIn) x t z ht
    have hy := sheetCenter_on_real hLift (hIn:=hIn) x t' z' ht'
    change dist ((sheetCenter F hIn x z).1,(sheetCenter F hIn x z).2.val)
      ((sheetCenter F hIn x z').1,(sheetCenter F hIn x z').2.val) ≤ _
    rw [hx,hy,←hNorm]
    exact (projected_center_dist _ _).trans
      (hK.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun v _ => (hdcD x v).hasFDerivWithinAt)
        (fun v hv => (hD (x,v) hv.2).2.2.2) ⟨mem_univ _,z'.2.property⟩ ⟨mem_univ _,z.2.property⟩)
  · intro z
    let t := realAngleRep z.1
    have he : (fun x => sheetHorizontal L x z)=(fun x => (L (x,t,z.2.val)).1) :=
      funext fun x => sheetHorizontal_on_real hDeck x t z (realAngleRep_coe _)
    rw [he]
    exact continuous_iff_continuousAt.mpr (fun x => (hdh₁ (t,z.2.val) x).continuousAt)

#print axioms sheetHorizontal_on_real
#print axioms sheetCenter_on_real
#print axioms physical_sheet_bounds

end
end BasinCrisis
