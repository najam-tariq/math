import NT.DynamicalSystems.BasinCrisis.QuarterSheetPlaqueCrossings

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BasinCrisis

noncomputable section

theorem angle_horizontal_distance_bound {δ : ℝ} (hδ : 0 ≤ δ) (ν x y : ℝ) (θ : Circle) :
    dist (angle δ ν (x:Circle) θ) (angle δ ν (y:Circle) θ) ≤ 3*δ*|x-y| := by
  obtain ⟨t,ht : (t:Circle)=θ⟩ := QuotientAddGroup.mk_surjective θ
  rw [←ht,←referenceAngleLift_projects,←referenceAngleLift_projects,dist_eq_norm,←AddCircle.coe_sub]
  exact (show ‖((referenceAngleLift δ ν x t-referenceAngleLift δ ν y t:ℝ):Circle)‖ ≤
    |referenceAngleLift δ ν x t-referenceAngleLift δ ν y t| by
      rw [←Real.norm_eq_abs]
      exact QuotientAddGroup.norm_mk_le_norm).trans (referenceAngleLift_x_variation hδ ν x y t)

private theorem projected_step_angle_error {k : ℕ} {δ ν ε η μ r : ℝ}
    {L : LiftState→LiftState} {F : State→State} (hLift : Semiconj liftProjection L F)
    (hNear : ∀ p : LiftState, p.2.2∈Icc 0 highTop →
      ‖L p-referenceRealLift k δ ν ε η μ p‖ ≤ r)
    (x : ℝ) (z : UpperSheetCenter) :
    dist (F (upperSheetPoint (x:Circle) z)).2.1 (angle δ ν (x:Circle) z.1) ≤ r := by
  let p : LiftState := (x,realAngleRep z.1,z.2.val)
  have hp : liftProjection p=upperSheetPoint (x:Circle) z := by
    simp only [p,liftProjection,upperSheetPoint,realAngleRep_coe]
  have h := (liftProjection_dist_le (L p) (referenceRealLift k δ ν ε η μ p)).trans
    (by simpa only [dist_eq_norm] using hNear p z.2.property)
  rw [hLift.eq p,(referenceRealLift_semiconj k δ ν ε η μ).eq p,hp] at h
  have hCenter : dist (F (upperSheetPoint (x:Circle) z)).2.1
      ((reference k δ ν ε η μ) (upperSheetPoint (x:Circle) z)).2.1 ≤
        dist (F (upperSheetPoint (x:Circle) z)) ((reference k δ ν ε η μ) (upperSheetPoint (x:Circle) z)) := by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  exact hCenter.trans h

set_option maxHeartbeats 1700000 in
/-- One of the actual crossings is on the invariant sheet,
at time zero or one, and its forward center phase retains
a uniform positive separation from the reference repeller. -/
theorem ContinuedQuarterSheets.crossing_phase_margin
    {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {k : ℕ} {w τ δ ν ε η μ r ρ : ℝ} (S : ContinuedQuarterSheets L F hIn k w τ)
    (hLift : Semiconj liftProjection L F)
    (hδ : 0<δ) (hδ' : δ ≤ 1/8) (hν : δ/(8*π) ≤ ν) (hν' : ν<δ/(4*π))
    (hk : 321 ≤ k) (hOpp : referenceAngleLift δ ν (3/4) ρ=ρ+2*ν)
    (hw : 0<w) (hw' : w ≤ 1/4) (hτ : 0 ≤ τ)
    (hwν : w ≤ ν/16) (hrw : r ≤ w)
    (hNear : ∀ p : LiftState, p.2.2∈Icc 0 highTop →
      ‖L p-referenceRealLift k δ ν ε η μ p‖ ≤ r)
    (a : ℝ) (z : ℝ→UpperSheetCenter) (hZ : ContinuousOn z (Icc a (a+2)))
    (hPhase : ∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2),
      dist (z x).1 (z y).1 ≤ (δ/320)*|x-y|) :
    ∃ x∈Icc (a+1/4) (a+7/4), ∃ c : UpperSheetCenter, ∃ j : ℕ, j ≤ 1 ∧
      (F^[j]) (upperSheetPoint (x:Circle) (z x))=upperSheetPoint (S.stable c:Circle) c ∧
      ν/8 ≤ dist c.1 (ρ:Circle) := by
  obtain ⟨j,l,u,v,hu,hv,hj,hl,hUe,hVe,hU,hV,hOn,hIn'⟩ :=
    S.long_plaque_crossings hLift hw hw' hτ a z hZ
  let u₀ := quarterSheetCenter+(j:ℝ)
  let v₀ := secondQuarterBranch k+(l:ℝ)
  have hν₀ : 0<ν := (div_pos hδ (by positivity)).trans_le hν
  have hv₀ : (v₀:Circle)=(secondQuarterBranch k:Circle) := by
    have h : (((l:ℤ):ℝ):Circle)=0 :=
      (AddCircle.coe_eq_zero_iff _).2 ⟨l,by simp [zsmul_eq_mul]⟩
    dsimp [v₀]
    rw [h,add_zero]
  change u₀∈Ico (a+1/2) (a+3/2) at hj
  change v₀∈Ico (a+1/2) (a+3/2) at hl
  have hj' : u₀∈Icc a (a+2) := ⟨by linarith only [hj.1],by linarith only [hj.2]⟩
  have hl' : v₀∈Icc a (a+2) := ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
  have huRoom : u∈Icc (a+1/4) (a+7/4) :=
    ⟨by linarith only [hj.1,(abs_le.mp hU).1,hw'],
     by linarith only [hj.2,(abs_le.mp hU).2,hw']⟩
  have hvRoom : v∈Icc (a+1/4) (a+7/4) :=
    ⟨by linarith only [hl.1,(abs_le.mp hV).1,hw'],
     by linarith only [hl.2,(abs_le.mp hV).2,hw']⟩
  have hPu : dist (z u).1 (z u₀).1 ≤ w := by
    have h := (hPhase u (Ioo_subset_Icc_self hu) u₀ hj').trans
      (mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ δ/320))
    exact h.trans (by
      have hh := mul_le_mul_of_nonneg_right (show δ/320 ≤ 1 by linarith only [hδ']) hw.le
      simpa only [one_mul] using hh)
  rcases reference_two_branch_phase_margin_on hδ hδ' hν hν' ρ hOpp k hk a
      (fun x => (z x).1) hPhase hj hl hv₀ with h|h
  · change ν/4≤dist (z u₀).1 (ρ:Circle) at h
    refine ⟨u,huRoom,z u,0,by norm_num,hOn,?_⟩
    have ht := dist_triangle (z u₀).1 (z u).1 (ρ:Circle)
    rw [dist_comm (z u₀).1 (z u).1] at ht
    linarith only [h,ht,hPu,hwν,hν₀]
  · let c := sheetCenter F hIn (S.second (z v)) (z v)
    have hCv : c.1=(F (upperSheetPoint (v:Circle) (z v))).2.1 := by
      have hEq := congrArg (fun p : State => p.2.1) hIn'
      exact hEq.symm
    have hPv : dist (z v).1 (z v₀).1 ≤ (δ/320)*w :=
      (hPhase v (Ioo_subset_Icc_self hv) v₀ hl').trans
        (mul_le_mul_of_nonneg_left hV (by positivity))
    have hX := (angle_horizontal_distance_bound hδ.le ν v v₀ (z v).1).trans
      (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 3*δ))
    have hY := (angle_phase_distance_bound hδ.le ν v₀ (z v).1 (z v₀).1).trans
      (mul_le_mul_of_nonneg_left hPv (by positivity : 0 ≤ 1+2*δ))
    have hCX : dist c.1 (angle δ ν (v₀:Circle) (z v₀).1) ≤ 2*w := by
      have hStep := projected_step_angle_error hLift hNear v (z v)
      rw [←hCv] at hStep
      have hErr : (3*δ)+(1+2*δ)*(δ/320) ≤ 1 := by
        have hA : 1+2*δ ≤ (5/4:ℝ) := by linarith only [hδ']
        have hB := mul_le_mul hA (show δ/320 ≤ (1/8:ℝ)/320 by linarith only [hδ'])
          (show 0 ≤ δ/320 by positivity) (by norm_num : 0 ≤ (5/4:ℝ))
        linarith only [hB,hδ']
      have hh := mul_le_mul_of_nonneg_right hErr hw.le
      have hd₁ := dist_triangle c.1 (angle δ ν (v:Circle) (z v).1)
        (angle δ ν (v₀:Circle) (z v₀).1)
      have hd₂ := dist_triangle (angle δ ν (v:Circle) (z v).1)
        (angle δ ν (v₀:Circle) (z v).1) (angle δ ν (v₀:Circle) (z v₀).1)
      linarith only [hd₁,hd₂,hStep,hX,hY,hh,hrw]
    refine ⟨v,hvRoom,c,1,by norm_num,by simpa only [iterate_one] using hIn',?_⟩
    have hh := dist_triangle (angle δ ν (v₀:Circle) (z v₀).1) c.1 (ρ:Circle)
    rw [dist_comm (angle δ ν (v₀:Circle) (z v₀).1) c.1] at hh
    change ν/2 ≤ dist (angle δ ν (v₀:Circle) (z v₀).1) (ρ:Circle) at h
    linarith only [hh,hCX,h,hwν,hν₀]

#print axioms angle_horizontal_distance_bound
#print axioms ContinuedQuarterSheets.crossing_phase_margin

end
end BasinCrisis
