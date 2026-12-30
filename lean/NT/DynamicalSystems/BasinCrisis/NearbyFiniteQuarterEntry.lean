import NT.DynamicalSystems.BasinCrisis.UniformQuarterEntry
import NT.DynamicalSystems.BasinCrisis.ContinuedQuarterSaddle

namespace BasinCrisis

open Real Set Function Filter Finset
open scoped Topology BigOperators BasinCrisis

noncomputable section

/-- A finite orbit comparison with a uniform one-step error,
using the Lipschitz bound of just the comparison map. -/
theorem iterate_error_of_lipschitz_on {E : Type*} [NormedAddCommGroup E]
    (F G : E→E) {S : Set E} (hF : MapsTo F S S) (hG : MapsTo G S S)
    {M r : ℝ} (hM : 0≤M) (hr : 0≤r)
    (hLip : ∀ x∈S, ∀ y∈S, ‖G x-G y‖≤M*‖x-y‖)
    (hNear : ∀ x∈S, ‖F x-G x‖≤r) {p : E} (hp : p∈S) (n : ℕ) :
    ‖(F^[n]) p-(G^[n]) p‖≤r*(∑ j ∈ range n, M^j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hFp : (F^[n]) p∈S := hF.iterate n hp
    have hGp : (G^[n]) p∈S := hG.iterate n hp
    rw [iterate_succ_apply',iterate_succ_apply']
    calc
      _ ≤ ‖F ((F^[n]) p)-G ((F^[n]) p)‖+‖G ((F^[n]) p)-G ((G^[n]) p)‖ := by
        rw [show F ((F^[n]) p)-G ((G^[n]) p)=
          (F ((F^[n]) p)-G ((F^[n]) p))+(G ((F^[n]) p)-G ((G^[n]) p)) by abel]
        exact norm_add_le _ _
      _ ≤ r+M*(r*(∑ j ∈ range n, M^j)) :=
        add_le_add (hNear _ hFp) ((hLip _ hFp _ hGp).trans (mul_le_mul_of_nonneg_left ih hM))
      _ = _ := by
        have he : (∑ j ∈ range (n+1), M^j)=1+M*(∑ j ∈ range n, M^j) := by
          rw [sum_range_succ',mul_sum]
          simp only [pow_zero,pow_succ']
          ring
        rw [he]
        ring

set_option maxHeartbeats 1300000 in
/-- The finite entry time of the reference survives a small
position error of the actual coupled lift. This gives visits
to the saddle neighborhood, without assuming that nearby
visits are on a continued stable sheet. -/
theorem nearby_long_plaque_enters_reference_quarter
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) (k : ℕ) (hk : 321≤k) :
    ∃ s∈openSlab 0 highTop, reference k δ ν ε η μ s=s ∧ ∀ e>0, ∃ (N : ℕ) (r : ℝ), 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State),
        Semiconj liftProjection L F →
        MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop) →
        (∀ p : LiftState, p.2.2∈Icc 0 highTop → ‖L p-referenceRealLift k δ ν ε η μ p‖≤r) →
        ∀ (a : ℝ) (θ : ℝ→Circle) (z : ℝ→ℝ),
        (∀ t∈Icc a (a+2), z t∈Icc 0 highTop) →
        (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2), dist (θ x) (θ y)≤(δ/320)*|x-y|) →
        ∃ u∈Ioo a (a+2), dist ((F^[N]) ((u:Circle),θ u,z u)) s<e := by
  obtain ⟨s,hs,hFix,hUniform⟩ :=
    reference_long_plaque_uniform_quarter_entry P hδ hδ' hν hν' hεB hB₀ hμ hμρ k hk
  refine ⟨s,hs,hFix,fun e he => ?_⟩
  obtain ⟨N,hN⟩ := hUniform (e/2) (half_pos he)
  let R := referenceRealLift k δ ν ε η μ
  let S := liftHeightBand 0 highTop
  have hR := referenceRealLift_contDiff k δ ν ε η μ
  have hRS := referenceRealLift_semiconj k δ ν ε η μ
  obtain ⟨M,H,hM,_,hMBound⟩ := derivative_bounds_on_lift_band R hR
    (fun j l => ⟨_,referenceRealLift_deck k δ ν ε η μ j l⟩) 0 highTop
  let C := ∑ j ∈ range N, M^j
  have hC : 0≤C := sum_nonneg fun _ _ => pow_nonneg hM _
  let r := e/(2*(C+1))
  have hDen : 0<2*(C+1) := by positivity
  have hr : 0<r := div_pos he hDen
  have hErr : r*C≤e/2 := by
    have h : r*(2*(C+1))=e := by dsimp [r]; field_simp [hDen.ne']
    nlinarith only [h,hr]
  refine ⟨N,r,hr,fun L F hLift hIn hNear a θ z hz hSlope => ?_⟩
  obtain ⟨u,hu,huN⟩ := hN a θ z hz hSlope
  obtain ⟨θ₀,_,hθ₀⟩ := AddCircle.eq_coe_Ico (θ u)
  let p : LiftState := (u,θ₀,z u)
  have hp : p∈S := hz u (Ioo_subset_Icc_self hu)
  have hp' : liftProjection p=((u:Circle),θ u,z u) := by simp only [p,liftProjection,hθ₀]
  have hLM : MapsTo L S S := fun q hq => by
    change liftProjection (L q)∈physicalWindow 0 highTop
    rw [hLift.eq q]
    exact hIn hq
  have hRM : MapsTo R S S := fun q hq => by
    change liftProjection (R q)∈physicalWindow 0 highTop
    rw [hRS.eq q]
    exact (reference_precritical_band_forward P hμ hμρ) hq
  have hLip (x : LiftState) (hx : x∈S) (y : LiftState) (hy : y∈S) :
      ‖R x-R y‖≤M*‖x-y‖ := (liftHeightBand_convex 0 highTop).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => hR.differentiable (by norm_num) q) (fun q hq => (hMBound q hq).1) hy hx
  have hTail := iterate_error_of_lipschitz_on L R hLM hRM hM hr.le hLip hNear hp N
  have hDist : dist ((F^[N]) ((u:Circle),θ u,z u))
      (((reference k δ ν ε η μ)^[N]) ((u:Circle),θ u,z u))≤e/2 := by
    rw [←hp',←hLift.iterate_right,←hRS.iterate_right]
    exact (liftProjection_dist_le _ _).trans (by rw [dist_eq_norm]; exact hTail.trans hErr)
  refine ⟨u,hu,?_⟩
  exact (dist_triangle _ (((reference k δ ν ε η μ)^[N]) ((u:Circle),θ u,z u)) s).trans_lt
    (by linarith only [hDist,huN N le_rfl])

#print axioms iterate_error_of_lipschitz_on
#print axioms nearby_long_plaque_enters_reference_quarter

end
end BasinCrisis
