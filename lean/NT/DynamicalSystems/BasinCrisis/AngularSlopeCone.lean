import NT.DynamicalSystems.BasinCrisis.CirclePlaqueCenter

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology

noncomputable section

/-- The angular block of the literal reference derivative is
bounded by the horizontal forcing plus the angular slope. -/
theorem reference_angular_direction_bound (k : ℕ) {δ : ℝ} (hδ : 0≤δ)
    (ν ε η μ : ℝ) (p : LiftState) (v : ℝ×ℝ) :
    |(fderiv ℝ (referenceRealLift k δ ν ε η μ) p (1,v)).2.1| ≤
      3*δ+(1+2*δ)*|v.1| := by
  let q : LiftState := (1,v)
  let G := referenceCenterLift δ ν ε η μ
  let a : ℝ→LiftState := fun t => p+t • q
  let A (t : ℝ) := (G (a t)).1
  have hLine : HasDerivAt a q 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const q).const_add p
  have hG : HasFDerivAt G (fderiv ℝ G p) (a 0) := by
    rw [show a 0=p by simp [a]]
    exact ((referenceCenterLift_contDiff δ ν ε η μ).differentiable (by norm_num) p).hasFDerivAt
  have hCenter := hG.comp_hasDerivAt 0 hLine
  have hA : HasDerivAt A (fderiv ℝ G p q).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hCenter
  have hx (t : ℝ) : A t=referenceAngleLift δ ν (p.1+t) (p.2.1+t*v.1) := by
    simp only [A,a,G,referenceCenterLift,referenceAngleLift,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,q,smul_eq_mul,mul_one]
  have he (t : ℝ) : |A t-A 0|≤(3*δ+(1+2*δ)*|v.1|)*|t| := by
    rw [hx,hx,add_zero,zero_mul,add_zero]
    have h1 := referenceAngleLift_x_variation hδ ν (p.1+t) p.1 (p.2.1+t*v.1)
    have h2 := referenceAngleLift_phase_variation hδ ν p.1 (p.2.1+t*v.1) p.2.1
    rw [add_sub_cancel_left] at h1 h2
    rw [abs_mul] at h2
    refine (abs_sub_le _ (referenceAngleLift δ ν p.1 (p.2.1+t*v.1)) _).trans ?_
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hh := norm_deriv_le_of_lip' (f:=A) (x₀:=0)
    (show 0≤3*δ+(1+2*δ)*|v.1| by positivity)
    (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs,sub_zero] using he t)
  rw [hA.deriv,Real.norm_eq_abs] at hh
  rw [referenceRealLift_fderiv]
  exact hh

/-- The angular observation preserves its small cone for nearby
lifts with all coordinate couplings allowed. -/
theorem angular_slope_step_of_reference_near {k : ℕ} (hk : 2≤k) {δ : ℝ}
    (hδ : 0≤δ) (hδ' : δ≤1/8) (ν ε η μ : ℝ) (L : LiftState→LiftState)
    (p : LiftState) (v : ℝ×ℝ) (hv : ‖v‖≤1)
    (hNear : ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖≤δ)
    (hSlope : |v.1|≤4*δ/(4*(k:ℝ)-1)) :
    |(fderiv ℝ L p (1,v)).2.1|≤(4*δ/(4*(k:ℝ)-1))*(fderiv ℝ L p (1,v)).1 := by
  let S := 4*δ/(4*(k:ℝ)-1)
  let M := 4*(k:ℝ)+1
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  have hM : 0 < M-2 := by dsimp [M]; linarith
  have hS : 0≤S := by dsimp [S]; exact div_nonneg (by positivity) (by dsimp [M] at hM; linarith only [hM])
  let T := fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p
  let G := fderiv ℝ (referenceRealLift k δ ν ε η μ) p (1,v)
  let V := fderiv ℝ L p (1,v)
  have hT : ‖T (1,v)‖≤δ := by
    have H := T.le_opNorm ((1:ℝ),v)
    have hn : ‖((1:ℝ),v)‖=1 := by rw [Prod.norm_mk,norm_one,max_eq_left hv]
    rw [hn,mul_one] at H
    exact H.trans hNear
  have hx : |V.1-G.1|≤δ := (norm_fst_le (T (1,v))).trans hT
  have hy : |V.2.1-G.2.1|≤δ := ((norm_fst_le (T (1,v)).2).trans (norm_snd_le (T (1,v)))).trans hT
  have hvx : M-δ≤V.1 := by
    have hG : G.1=M := by unfold G M; rw [referenceRealLift_fderiv]; simp
    rw [hG] at hx
    linarith only [(abs_le.mp hx).1]
  have hvy : |V.2.1|≤4*δ+(1+2*δ)*S := by
    have h1 := (reference_angular_direction_bound k hδ ν ε η μ p v).trans
      (add_le_add (show 3*δ≤3*δ from le_rfl)
        (mul_le_mul_of_nonneg_left hSlope (show 0≤1+2*δ by positivity)))
    calc
      _ ≤ |V.2.1-G.2.1|+|G.2.1| := by
        simpa only [sub_add_cancel] using abs_add_le (V.2.1-G.2.1) G.2.1
      _ ≤ δ+(3*δ+(1+2*δ)*S) := add_le_add hy h1
      _ = _ := by ring
  have hId : (M-2)*S=4*δ := by
    dsimp [S,M] at *
    field_simp [show 4*(k:ℝ)-1≠0 by linarith]
    <;> ring
  have hb : 1+2*δ≤2-δ := by linarith only [hδ']
  have hc := mul_le_mul_of_nonneg_right hb hS
  have H : 4*δ+(1+2*δ)*S≤S*(M-δ) := by linarith only [hId,hc]
  exact hvy.trans (H.trans (mul_le_mul_of_nonneg_left hvx hS))

#print axioms reference_angular_direction_bound
#print axioms angular_slope_step_of_reference_near

end
end BasinCrisis
