import NT.DynamicalSystems.BasinCrisis.ActualNormalizedFullLiftTrapping

namespace BasinCrisis

open Set Function Filter Real
open scoped Topology
noncomputable section

def barrierPhysicalHeightRead : PhysicalSheetInput→L[ℝ]ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)).comp
      (ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ))

def barrierPhysicalBaseRead : PhysicalSheetInput→L[ℝ](ℝ×ℝ) :=
  (ContinuousLinearMap.snd ℝ PhysicalSheetCenter ℝ).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)).comp
        (ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ)))

theorem barrierPhysicalHeightRead_norm : ‖barrierPhysicalHeightRead‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖p.1.1.2‖≤1*‖p‖
  rw [one_mul]
  exact (norm_snd_le p.1.1).trans ((norm_fst_le p.1).trans (norm_fst_le p))

theorem barrierPhysicalBaseRead_norm : ‖barrierPhysicalBaseRead‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change max ‖p.2‖ ‖p.1.1.1‖≤1*‖p‖
  rw [one_mul]
  exact max_le (norm_snd_le p) ((norm_fst_le p.1.1).trans ((norm_fst_le p.1).trans (norm_fst_le p)))

abbrev physicalHeightParameterUnit : PhysicalSheetInput := (((0,0),(1,0)),0)
abbrev physicalVerticalUnit : PhysicalSheetInput := (((0,1),(0,0)),0)

def shiftedPhysicalInput (b : ℝ×ℝ→ℝ) (μ ν x θ w : ℝ) : PhysicalSheetInput :=
  (((θ,w+b (x,θ)),(μ,ν)),x)

/-- Shifted height with both physical parameters carried in the
input. The barrier is the critical one, so it is fixed as the
height parameter varies. -/
def shiftedPhysicalHeight (T : PhysicalSheetInput→PhysicalSheetInput) (b : ℝ×ℝ→ℝ)
    (μ ν x θ w : ℝ) : ℝ :=
  let q := T (shiftedPhysicalInput b μ ν x θ w)
  q.1.1.2-b (q.2,q.1.1.1)

theorem shiftedPhysicalHeight_fixed (T : PhysicalSheetInput→PhysicalSheetInput)
    (b : ℝ×ℝ→ℝ) (μ ν x θ w : ℝ) :
    shiftedPhysicalHeight T b μ ν x θ w=shiftedFeedbackHeight (barrierFixedMap (μ,ν) T) b x θ w :=
  rfl

theorem shiftedPhysicalHeight_alongCurve_hasDerivAt
    {T : PhysicalSheetInput→PhysicalSheetInput} {b : ℝ×ℝ→ℝ}
    {q : ℝ→PhysicalSheetInput} {u : PhysicalSheetInput} {t : ℝ}
    {DT : PhysicalSheetInput→L[ℝ]PhysicalSheetInput} {Db : (ℝ×ℝ)→L[ℝ]ℝ}
    (hq : HasDerivAt q u t) (hT : HasFDerivAt T DT (q t))
    (hb : HasFDerivAt b Db (barrierPhysicalBaseRead (T (q t)))) :
    HasDerivAt (fun t => barrierPhysicalHeightRead (T (q t))-b (barrierPhysicalBaseRead (T (q t))))
      (barrierPhysicalHeightRead (DT u)-Db (barrierPhysicalBaseRead (DT u))) t := by
  have h := hT.comp_hasDerivAt t hq
  have h₁ := barrierPhysicalHeightRead.hasFDerivAt.comp_hasDerivAt t h
  have h₂ := barrierPhysicalBaseRead.hasFDerivAt.comp_hasDerivAt t h
  exact h₁.sub (hb.comp_hasDerivAt t h₂)

theorem shiftedPhysicalHeight_parameter_hasDerivAt
    {T : PhysicalSheetInput→PhysicalSheetInput} {b : ℝ×ℝ→ℝ}
    {μ ν x θ w : ℝ} {DT : PhysicalSheetInput→L[ℝ]PhysicalSheetInput} {Db : (ℝ×ℝ)→L[ℝ]ℝ}
    (hT : HasFDerivAt T DT (shiftedPhysicalInput b μ ν x θ w))
    (hb : HasFDerivAt b Db (barrierPhysicalBaseRead (T (shiftedPhysicalInput b μ ν x θ w)))) :
    HasDerivAt (fun μ' => shiftedPhysicalHeight T b μ' ν x θ w)
      (barrierPhysicalHeightRead (DT physicalHeightParameterUnit)-
        Db (barrierPhysicalBaseRead (DT physicalHeightParameterUnit))) μ := by
  have hh : HasDerivAt (fun m => shiftedPhysicalInput b m ν x θ w) physicalHeightParameterUnit μ :=
    ((hasDerivAt_const μ (θ,w+b (x,θ))).prodMk
      ((hasDerivAt_id μ).prodMk (hasDerivAt_const μ ν))).prodMk (hasDerivAt_const μ x)
  exact shiftedPhysicalHeight_alongCurve_hasDerivAt hh hT hb

theorem shiftedPhysicalHeight_vertical_hasDerivAt
    {T : PhysicalSheetInput→PhysicalSheetInput} {b : ℝ×ℝ→ℝ}
    {μ ν x θ w : ℝ} {DT : PhysicalSheetInput→L[ℝ]PhysicalSheetInput} {Db : (ℝ×ℝ)→L[ℝ]ℝ}
    (hT : HasFDerivAt T DT (shiftedPhysicalInput b μ ν x θ w))
    (hb : HasFDerivAt b Db (barrierPhysicalBaseRead (T (shiftedPhysicalInput b μ ν x θ w)))) :
    HasDerivAt (shiftedPhysicalHeight T b μ ν x θ)
      (barrierPhysicalHeightRead (DT physicalVerticalUnit)-
        Db (barrierPhysicalBaseRead (DT physicalVerticalUnit))) w := by
  have hh : HasDerivAt (fun v => shiftedPhysicalInput b μ ν x θ v) physicalVerticalUnit w :=
    (((hasDerivAt_const w θ).prodMk ((hasDerivAt_id w).add_const (b (x,θ)))).prodMk
      (hasDerivAt_const w (μ,ν))).prodMk (hasDerivAt_const w x)
  exact shiftedPhysicalHeight_alongCurve_hasDerivAt hh hT hb

theorem physicalReferenceFamily_height_parameter_column (k : ℕ) (δ ε η : ℝ) (p : PhysicalSheetInput) :
    fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) p physicalHeightParameterUnit =
      (((0,-ε),(1,0)),0) := by
  let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let q (m : ℝ) : PhysicalSheetInput := ((p.1.1,(m,p.1.2.2)),p.2)
  have hh : HasDerivAt q physicalHeightParameterUnit p.1.2.1 :=
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).prodMk
      (hasDerivAt_const _ _)
  have hp : q p.1.2.1=p := by rcases p with ⟨⟨_,_,_⟩,_⟩; rfl
  have hR := (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 1)).differentiable_one
  have h : HasFDerivAt R (fderiv ℝ R p) (q p.1.2.1) := by
    rw [hp]
    exact (hR p).hasFDerivAt
  let C := referenceCenterLift δ p.1.2.2 ε η 0 (p.2,p.1.1)
  have h' : HasDerivAt (fun m => (((C.1,C.2-ε*m),(m,p.1.2.2)),(4*(k:ℝ)+1)*p.2))
      (((0,-ε),(1,0)),0) p.1.2.1 := by
    have hh := (hasDerivAt_const p.1.2.1 C.2).sub ((hasDerivAt_id p.1.2.1).const_mul ε)
    simpa only [zero_sub,mul_one] using
      (((hasDerivAt_const p.1.2.1 C.1).prodMk hh).prodMk
        ((hasDerivAt_id p.1.2.1).prodMk (hasDerivAt_const p.1.2.1 p.1.2.2))).prodMk
          (hasDerivAt_const _ ((4*(k:ℝ)+1)*p.2))
  have e : R ∘ q = fun m => (((C.1,C.2-ε*m),(m,p.1.2.2)),(4*(k:ℝ)+1)*p.2) := by
    funext m
    unfold R q C physicalSheetMap physicalSheetForwardCenter physicalReferenceFamily physicalReferenceCenter
      referenceCenterLift
    simp only [Function.comp_apply]
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · dsimp only
          ring
      · rfl
    · rfl
  rw [← e] at h'
  exact (h.comp_hasDerivAt _ hh).unique h'

theorem physicalReferenceFamily_vertical_column (k : ℕ) (δ ε η : ℝ) (p : PhysicalSheetInput) :
    fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) p physicalVerticalUnit =
      (((0,1-ε*deriv radial p.1.1.2),(0,0)),0) := by
  let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let q (z : ℝ) : PhysicalSheetInput := (((p.1.1.1,z),p.1.2),p.2)
  have hh : HasDerivAt q physicalVerticalUnit p.1.1.2 :=
    (((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)).prodMk (hasDerivAt_const _ _)).prodMk
      (hasDerivAt_const _ _)
  have hp : q p.1.1.2=p := by rcases p with ⟨⟨⟨_,_⟩,_⟩,_⟩; rfl
  have hR := (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 1)).differentiable_one
  have h : HasFDerivAt R (fderiv ℝ R p) (q p.1.1.2) := by
    rw [hp]
    exact (hR p).hasFDerivAt
  let C := referenceCenterLift δ p.1.2.2 ε η p.1.2.1 (p.2,(p.1.1.1,0))
  have h' : HasDerivAt (fun z => (((C.1,z-ε*radial z+C.2),p.1.2),(4*(k:ℝ)+1)*p.2))
      (((0,1-ε*deriv radial p.1.1.2),(0,0)),0) p.1.1.2 := by
    have hr := (radial_contDiff 1).differentiable_one p.1.1.2
    have hv := ((hasDerivAt_id p.1.1.2).sub (hr.hasDerivAt.const_mul ε)).add_const C.2
    exact (((hasDerivAt_const _ C.1).prodMk hv).prodMk (hasDerivAt_const _ p.1.2)).prodMk
      (hasDerivAt_const _ ((4*(k:ℝ)+1)*p.2))
  have e : R ∘ q = fun z => (((C.1,z-ε*radial z+C.2),p.1.2),(4*(k:ℝ)+1)*p.2) := by
    funext z
    unfold R q C physicalSheetMap physicalSheetForwardCenter physicalReferenceFamily physicalReferenceCenter
      referenceCenterLift
    simp only [Function.comp_apply,radial_zero,mul_zero,sub_zero,zero_add]
  rw [← e] at h'
  exact (h.comp_hasDerivAt _ hh).unique h'

/-- Comparison in either unit direction that has zero output base
motion in the reference. The contribution from the moving barrier
costs at most its first derivative bound times the jet error. -/
private theorem shiftedPhysical_direction_estimate
    {v r : PhysicalSheetInput} {e A c : ℝ} (he : ‖v-r‖≤e)
    (hbase : barrierPhysicalBaseRead r=0) (hheight : barrierPhysicalHeightRead r=c)
    (Db : (ℝ×ℝ)→L[ℝ]ℝ) (hDb : ‖Db‖≤A) :
    |(barrierPhysicalHeightRead v-Db (barrierPhysicalBaseRead v))-c|≤e+A*e := by
  have h₁ := ((barrierPhysicalHeightRead.le_opNorm (v-r)).trans
    (mul_le_of_le_one_left (norm_nonneg _) barrierPhysicalHeightRead_norm)).trans he
  have h₂ := ((barrierPhysicalBaseRead.le_opNorm (v-r)).trans
    (mul_le_of_le_one_left (norm_nonneg _) barrierPhysicalBaseRead_norm)).trans he
  rw [map_sub,hheight,Real.norm_eq_abs] at h₁
  rw [map_sub,hbase,sub_zero] at h₂
  have h₃ := (Db.le_opNorm (barrierPhysicalBaseRead v)).trans
    (mul_le_mul hDb h₂ (norm_nonneg _) ((norm_nonneg _).trans hDb))
  rw [Real.norm_eq_abs] at h₃
  rw [show barrierPhysicalHeightRead v-Db (barrierPhysicalBaseRead v)-c =
    (barrierPhysicalHeightRead v-c)-Db (barrierPhysicalBaseRead v) by ring]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

theorem shiftedPhysicalHeight_parameter_error (T : PhysicalSheetInput→PhysicalSheetInput) (k : ℕ)
    (δ ε η μ ν x θ w : ℝ) {l : ℝ→ℝ} {a b e : ℝ}
    (hl : Differentiable ℝ l) (h₀ : ∀ t, |l t|≤a) (h₁ : ∀ t, |deriv l t|≤b)
    (hT : DifferentiableAt ℝ T (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w))
    (hNear : ‖fderiv ℝ T (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w)-
      fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η))
        (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w)‖≤e) :
    DifferentiableAt ℝ (fun m => shiftedPhysicalHeight T (movingBarrierGraph l) m ν x θ w) μ ∧
    |deriv (fun m => shiftedPhysicalHeight T (movingBarrierGraph l) m ν x θ w) μ-(-ε)|≤e+(a+b)*e := by
  let p := shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w
  let v := fderiv ℝ T p physicalHeightParameterUnit
  let r : PhysicalSheetInput := (((0,-ε),(1,0)),0)
  let o := barrierPhysicalBaseRead (T p)
  let Db := fderiv ℝ (movingBarrierGraph l) o
  have hdiff : Differentiable ℝ (movingBarrierGraph l) :=
    (((movingBarrierProfile_contDiff 1).differentiable_one).comp differentiable_fst).mul
      (hl.comp differentiable_snd)
  have hu : ‖physicalHeightParameterUnit‖=1 := by norm_num [physicalHeightParameterUnit,Prod.norm_def]
  have he := ((fderiv ℝ T p-fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) p).le_opNorm
    physicalHeightParameterUnit).trans (mul_le_mul_of_nonneg_right hNear (norm_nonneg _))
  rw [hu,mul_one,ContinuousLinearMap.sub_apply,physicalReferenceFamily_height_parameter_column] at he
  have h := shiftedPhysical_direction_estimate (v:=v) (r:=r) he rfl rfl Db
    (movingBarrierGraph_value_derivative_bounds hl h₀ h₁ o).2
  have hd := shiftedPhysicalHeight_parameter_hasDerivAt hT.hasFDerivAt (hdiff o).hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  exact h

theorem shiftedPhysicalHeight_parameter_upper (T : PhysicalSheetInput→PhysicalSheetInput) (k : ℕ)
    (δ ε η μ ν x θ w : ℝ) {l : ℝ→ℝ} {a b e : ℝ}
    (hl : Differentiable ℝ l) (h₀ : ∀ t, |l t|≤a) (h₁ : ∀ t, |deriv l t|≤b)
    (hT : DifferentiableAt ℝ T (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w))
    (hNear : ‖fderiv ℝ T (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w)-
      fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η))
        (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w)‖≤e) :
    DifferentiableAt ℝ (fun m => shiftedPhysicalHeight T (movingBarrierGraph l) m ν x θ w) μ ∧
    deriv (fun m => shiftedPhysicalHeight T (movingBarrierGraph l) m ν x θ w) μ ≤ -ε+e+(a+b)*e := by
  have h := shiftedPhysicalHeight_parameter_error T k δ ε η μ ν x θ w hl h₀ h₁ hT hNear
  exact ⟨h.1,by linarith only [(abs_le.mp h.2).2]⟩

theorem shiftedPhysicalHeight_vertical_lower (T : PhysicalSheetInput→PhysicalSheetInput) (k : ℕ)
    (δ ε η μ ν x θ w : ℝ) {l : ℝ→ℝ} {a b e : ℝ}
    (hl : Differentiable ℝ l) (h₀ : ∀ t, |l t|≤a) (h₁ : ∀ t, |deriv l t|≤b)
    (hT : DifferentiableAt ℝ T (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w))
    (hNear : ‖fderiv ℝ T (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w)-
      fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η))
        (shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w)‖≤e) :
    DifferentiableAt ℝ (shiftedPhysicalHeight T (movingBarrierGraph l) μ ν x θ) w ∧
    1-ε*deriv radial (w+movingBarrierGraph l (x,θ))-e-(a+b)*e ≤
      deriv (shiftedPhysicalHeight T (movingBarrierGraph l) μ ν x θ) w := by
  let p := shiftedPhysicalInput (movingBarrierGraph l) μ ν x θ w
  let v := fderiv ℝ T p physicalVerticalUnit
  let r : PhysicalSheetInput := (((0,1-ε*deriv radial p.1.1.2),(0,0)),0)
  let o := barrierPhysicalBaseRead (T p)
  let Db := fderiv ℝ (movingBarrierGraph l) o
  have hdiff : Differentiable ℝ (movingBarrierGraph l) :=
    (((movingBarrierProfile_contDiff 1).differentiable_one).comp differentiable_fst).mul
      (hl.comp differentiable_snd)
  have hu : ‖physicalVerticalUnit‖=1 := by norm_num [physicalVerticalUnit,Prod.norm_def]
  have he := ((fderiv ℝ T p-fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) p).le_opNorm
    physicalVerticalUnit).trans (mul_le_mul_of_nonneg_right hNear (norm_nonneg _))
  rw [hu,mul_one,ContinuousLinearMap.sub_apply,physicalReferenceFamily_vertical_column] at he
  have h := shiftedPhysical_direction_estimate (v:=v) (r:=r) he rfl rfl Db
    (movingBarrierGraph_value_derivative_bounds hl h₀ h₁ o).2
  have hd := shiftedPhysicalHeight_vertical_hasDerivAt hT.hasFDerivAt (hdiff o).hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  change 1-ε*deriv radial p.1.1.2-e-(a+b)*e ≤
    barrierPhysicalHeightRead v-Db (barrierPhysicalBaseRead v)
  change |barrierPhysicalHeightRead v-Db (barrierPhysicalBaseRead v)-
    (1-ε*deriv radial p.1.1.2)|≤e+(a+b)*e at h
  linarith only [(abs_le.mp h).1]

#print axioms shiftedPhysicalHeight_parameter_hasDerivAt
#print axioms physicalReferenceFamily_height_parameter_column
#print axioms physicalReferenceFamily_vertical_column
#print axioms shiftedPhysicalHeight_parameter_error
#print axioms shiftedPhysicalHeight_parameter_upper
#print axioms shiftedPhysicalHeight_vertical_lower

end
end BasinCrisis
