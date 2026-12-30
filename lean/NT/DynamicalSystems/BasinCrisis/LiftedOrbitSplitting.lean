import NT.DynamicalSystems.BasinCrisis.AdaptedCenterNorm

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

/-- The two columns are the normalized expanding tangent and
the center graph. They are expressed in the original lift coordinates. -/
def orbitSplitLinear (u : CenterVector) (s : CenterVector→L[ℝ] ℝ) : LiftOperator :=
  let a := ContinuousLinearMap.fst ℝ ℝ CenterVector
  let v := ContinuousLinearMap.snd ℝ ℝ CenterVector
  (a+s.comp v).prod (a.smulRight u+v)

theorem orbitSplitLinear_apply (u : CenterVector) (s : CenterVector→L[ℝ] ℝ) (z : LiftState) :
    orbitSplitLinear u s z=(z.1+s z.2,z.1 • u+z.2) := rfl

theorem orbitSplitLinear_bounds (u : CenterVector) (s : CenterVector→L[ℝ] ℝ)
    (hu : ‖u‖≤1/4) (hs : ‖s‖≤1) (z : LiftState) :
    ‖orbitSplitLinear u s z‖≤2*‖z‖ ∧ ‖z‖≤3*‖orbitSplitLinear u s z‖ := by
  let P := orbitSplitLinear u s
  have hn₁ : ‖z.1‖≤‖z‖ := norm_fst_le z
  have hn₂ : ‖z.2‖≤‖z‖ := norm_snd_le z
  have hS : ‖s z.2‖≤‖z.2‖ := (s.le_opNorm z.2).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (norm_nonneg z.2))
  have hU : ‖z.1 • u‖≤‖z.1‖/4 := by
    rw [norm_smul]
    linarith only [mul_le_mul_of_nonneg_left hu (norm_nonneg z.1)]
  have hF : (P z).1=z.1+s z.2 := rfl
  have hZ : (P z).2=z.1 • u+z.2 := rfl
  constructor
  · change ‖P z‖≤2*‖z‖
    rw [Prod.norm_mk,max_le_iff,hF,hZ]
    refine ⟨?_,?_⟩
    · have := norm_add_le z.1 (s z.2)
      linarith only [this,hS,hn₁,hn₂]
    · have := norm_add_le (z.1 • u) z.2
      linarith only [this,hU,hn₁,hn₂,norm_nonneg z]
  · change ‖z‖≤3*‖P z‖
    have h1 : ‖z.1‖≤‖(P z).1‖+‖s z.2‖ := by
      rw [show z.1=(P z).1-s z.2 by rw [hF,add_sub_cancel_right]]
      exact norm_sub_le _ _
    have h2 : ‖z.2‖≤‖(P z).2‖+‖z.1 • u‖ := by
      calc
        ‖z.2‖ = ‖(P z).2-z.1 • u‖ := congrArg norm (by rw [hZ,add_comm,add_sub_cancel_right])
        _ ≤ _ := norm_sub_le _ _
    have ha := norm_fst_le (P z)
    have hv := norm_snd_le (P z)
    rw [Prod.norm_mk,max_le_iff]
    constructor <;> linarith only [h1,h2,ha,hv,hU,hS,norm_nonneg (P z)]

def orbitSplitEquiv (u : CenterVector) (s : CenterVector→L[ℝ] ℝ)
    (hu : ‖u‖≤1/4) (hs : ‖s‖≤1) : LiftState ≃L[ℝ] LiftState :=
  (LinearEquiv.ofInjectiveEndo (orbitSplitLinear u s).toLinearMap (by
    intro a b hab
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have h := (orbitSplitLinear_bounds u s hu hs (a-b)).2
    change orbitSplitLinear u s a=orbitSplitLinear u s b at hab
    rwa [(orbitSplitLinear u s).map_sub,hab,sub_self,norm_zero,mul_zero] at h)).toContinuousLinearEquiv

theorem orbitSplitEquiv_apply (u : CenterVector) (s : CenterVector→L[ℝ] ℝ)
    (hu : ‖u‖≤1/4) (hs : ‖s‖≤1) (z : LiftState) :
    orbitSplitEquiv u s hu hs z = z.1 • ((1:ℝ),u)+(s z.2,z.2) := by
  apply Prod.ext
  · change z.1+s z.2=z.1*1+s z.2
    rw [mul_one]
  · rfl

/-- A normalized forward expansion line and the contracting
center graph give exact split coordinates with uniform inverse bounds. -/
structure LiftedOrbitSplitting (L : LiftState→LiftState) (p : LiftState)
    (A : ℕ→CenterVector→L[ℝ] CenterVector) (Λ : ℝ) where
  coord : ℕ→LiftState ≃L[ℝ] LiftState
  expand : ℕ→ℝ
  expansion : ∀ j, Λ≤expand j
  initial_center : ∀ z, (coord 0 z).2=z.2
  forward_bound : ∀ j z, ‖coord j z‖≤2*‖z‖
  inverse_bound : ∀ j z, ‖(coord j).symm z‖≤3*‖z‖
  identity : ∀ j z,
    fderiv ℝ L ((L^[j]) p) (coord j z)=coord (j+1) (expand j*z.1,A j z.2)

set_option maxHeartbeats 950000 in
theorem RealizedBandCenterLaw.lifted_orbit_splitting {L : LiftState→LiftState} {F : State→State}
    {lo hi : ℝ} {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn) (hLift : Semiconj liftProjection L F)
    {Λ : ℝ} (hΛ : 1<Λ)
    (hCone : ∀ q : LiftState, q.2.2∈Icc lo hi → ∀ v : CenterVector, ‖v‖≤1 →
      Λ≤(fderiv ℝ L q (1,v)).1 ∧ ‖(fderiv ℝ L q (1,v)).2‖≤(fderiv ℝ L q (1,v)).1/4)
    (p : LiftState) (hp : p.2.2∈Icc lo hi) :
    let G := bandDynamics F lo hi hIn
    let x : BandState lo hi := ⟨liftProjection p,hp⟩
    Nonempty (LiftedOrbitSplitting L p (fun j => D.field ((G^[j]) x)) Λ) := by
  let G := bandDynamics F lo hi hIn
  let x : BandState lo hi := ⟨liftProjection p,hp⟩
  let xj (j : ℕ) := (G^[j]) x
  let pj (j : ℕ) := (L^[j]) p
  have hProj : Semiconj (Subtype.val : BandState lo hi→State) G F := fun _ => rfl
  have hXp (j : ℕ) : (xj j).val=liftProjection (pj j) := by
    dsimp [xj,pj]
    rw [hProj.iterate_right,hLift.iterate_right]
  have hP (j : ℕ) : (pj j).2.2∈Icc lo hi := by
    have h := (xj j).property
    rw [hXp j] at h
    exact h
  let U (j : ℕ) := fderiv ℝ L (pj j)
  let u : ℕ→CenterVector := Nat.rec 0 fun j v => (U j (1,v)).1⁻¹ • (U j (1,v)).2
  let a (j : ℕ) := (U j (1,u j)).1
  have hU (j : ℕ) : ‖u j‖≤1/4 := by
    induction j with
    | zero => exact (norm_zero (E:=CenterVector)).trans_le (by norm_num)
    | succ j ih =>
      have hj := hCone (pj j) (hP j) (u j) (ih.trans (by norm_num))
      have hPos : 0<a j := (zero_lt_one.trans hΛ).trans_le hj.1
      change ‖(a j)⁻¹ • (U j (1,u j)).2‖≤1/4
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hPos.le),←div_eq_inv_mul]
      exact (div_le_iff₀ hPos).mpr (by simpa only [U,a,div_eq_mul_inv,one_mul,mul_comm] using hj.2)
  have ha (j : ℕ) : Λ≤a j := (hCone (pj j) (hP j) (u j) ((hU j).trans (by norm_num))).1
  have hv (j : ℕ) : U j (1,u j)=a j • ((1:ℝ),u (j+1)) := by
    apply Prod.ext
    · change a j=a j*1
      rw [mul_one]
    · change (U j (1,u j)).2=a j • ((a j)⁻¹ • (U j (1,u j)).2)
      rw [smul_smul,mul_inv_cancel₀ ((zero_lt_one.trans hΛ).trans_le (ha j)).ne',one_smul]
  have hs (j : ℕ) : ‖D.slope (xj j)‖≤1 :=
    (D.slope.norm_coe_le_norm _).trans D.slope_norm
  let J j := orbitSplitEquiv (u j) (D.slope (xj j)) (hU j) (hs j)
  let A j := D.field (xj j)
  refine ⟨⟨J,a,ha,?_,(fun j z => (orbitSplitLinear_bounds _ _ (hU j) (hs j) z).1),?_,?_⟩⟩
  · intro z
    change z.1 • u 0+z.2=z.2
    have hu0 : u 0=0 := rfl
    rw [hu0,smul_zero,zero_add]
  · intro j z
    have h := (orbitSplitLinear_bounds _ _ (hU j) (hs j) ((J j).symm z)).2
    change ‖(J j).symm z‖≤3*‖J j ((J j).symm z)‖ at h
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  · intro j z
    have he : (⟨liftProjection (pj j),hP j⟩ : BandState lo hi)=xj j := Subtype.ext (hXp j).symm
    have hCenter (v : CenterVector) : U j (D.slope (xj j) v,v)=
        (D.slope (xj (j+1)) (A j v),A j v) := by
      have he' : bandDynamics F lo hi hIn (xj j)=xj (j+1) := (iterate_succ_apply' G j x).symm
      simpa only [iterate_one,iterate_zero_apply,centerBlockProduct,ContinuousLinearMap.comp_id,
        he,he',U,A] using D.realizes (pj j) (hP j) 1 v
    change U j (J j z)=J (j+1) (a j*z.1,A j z.2)
    simp only [J,orbitSplitEquiv_apply,ContinuousLinearMap.map_add,ContinuousLinearMap.map_smul,
      hv,hCenter,smul_smul,mul_comm z.1 (a j)]

#print axioms orbitSplitLinear_bounds
#print axioms RealizedBandCenterLaw.lifted_orbit_splitting

end
end BasinCrisis
