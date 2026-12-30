import NT.DynamicalSystems.BasinCrisis.PostcriticalOuterMargins

namespace BasinCrisis

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

theorem postcritical_outer_margins_descend
    {L : LiftState→LiftState} {F : State→State} (hLift : Semiconj liftProjection L F)
    {r d : ℝ} (M : PostcriticalOuterMargins L r d) :
    MapsTo F (physicalWindow (-2) 2) (physicalWindow (-2) 2) ∧
    MapsTo F (physicalWindow (-2) 2 ∩ belowHeight lowTop) (physicalWindow (-2) 2 ∩ belowHeight lowTop) ∧
    MapsTo F lowBand lowBand ∧
    (∀ p : State, p.2.2∈Icc (-2:ℝ) bottom → p.2.2+d≤(F p).2.2) := by
  have hW : MapsTo F (physicalWindow (-2) 2) (physicalWindow (-2) 2) := by
    intro p hp
    obtain ⟨q,rfl⟩ := liftProjection_openQuotient.surjective p
    rw [← hLift q]
    exact Ioo_subset_Icc_self (M.inward q hp)
  refine ⟨hW,?_,?_,?_⟩
  · intro p hp
    refine ⟨hW hp.1,?_⟩
    obtain ⟨q,rfl⟩ := liftProjection_openQuotient.surjective p
    rw [← hLift q]
    exact M.below_inward q ⟨hp.1.1,hp.2.le⟩
  · intro p hp
    obtain ⟨q,rfl⟩ := liftProjection_openQuotient.surjective p
    rw [← hLift q]
    exact Ioo_subset_Icc_self (M.low_inward q hp)
  · intro p hp
    obtain ⟨q,rfl⟩ := liftProjection_openQuotient.surjective p
    rw [← hLift q]
    exact M.upward q hp

/-- Uniform entry into the low trapping band from the open escape
domain below the cutoff. This argument also covers heights that
overshoot below the lower edge of the low trap. -/
theorem lowBand_uniform_entry_from_below
    (F : State→State) {d : ℝ} (hd : 0< d)
    (hBelow : MapsTo F (physicalWindow (-2) 2 ∩ belowHeight lowTop) (physicalWindow (-2) 2 ∩ belowHeight lowTop))
    (hUp : ∀ p : State, p.2.2∈Icc (-2:ℝ) bottom → p.2.2+d≤(F p).2.2) :
    ∃ N : ℕ, ∀ p∈physicalWindow (-2) 2 ∩ belowHeight lowTop,
      ∃ n≤ N, (F^[n]) p∈lowBand := by
  obtain ⟨N,hN⟩ := sufficient_steps hd (bottom+2)
  refine ⟨N,fun p hp => ?_⟩
  by_contra! h
  let z (n : ℕ) := ((F^[n]) p).2.2
  have hv (n : ℕ) : ((F^[n]) p)∈physicalWindow (-2) 2 ∩ belowHeight lowTop :=
    (hBelow.iterate n) hp
  have hlo (n : ℕ) (hn : n≤ N) : z n< bottom := by
    by_contra! hh
    exact h n hn (show ((F^[n]) p)∈lowBand from ⟨hh,(hv n).2.le⟩)
  have hStep (n : ℕ) (hn : n< N) : -z (n+1)≤ -z n-d := by
    have h := hUp ((F^[n]) p) ⟨(hv n).1.1,(hlo n hn.le).le⟩
    change z n+d ≤ (F ((F^[n]) p)).2.2 at h
    unfold z
    rw [iterate_succ_apply']
    linarith only [h]
  have hh := finite_drift (z:=fun n=> -z n) d hStep
  have h0 : (-2:ℝ)≤ z 0 := (hv 0).1.1
  linarith only [hh,h0,hlo N le_rfl,hN]

theorem postcritical_quotient_sheet_drop {L : LiftState→LiftState} {F : State→State}
    (hLift : Semiconj liftProjection L F)
    {r dOut dIn : ℝ} (M : PostcriticalOuterMargins L r dOut)
    (hSheet : ∀ θ z : ℝ, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    (hInner : ∀ θ z : ℝ, z∈Icc lowTop 2 → |z|≤ r → (L (0,θ,z)).2.2≤ z-dIn) :
    (∀ q∈physicalWindow (-2) 2, q.1=0 → (F q).1=0) ∧
    (∀ q∈physicalWindow (-2) 2, q.1=0 → lowTop≤ q.2.2 →
      (F q).2.2≤ q.2.2-min dIn dOut) := by
  have hRep (q : State) (h0 : q.1=0) :
      ∃ θ : ℝ, liftProjection (0,θ,q.2.2)=q := by
    obtain ⟨θ,_,ht⟩ := AddCircle.eq_coe_Ico q.2.1
    refine ⟨θ,Prod.ext ?_ (Prod.ext ht rfl)⟩
    change (((0:ℝ):Circle))=q.1
    rw [AddCircle.coe_zero,h0]
  refine ⟨?_,?_⟩
  · intro q hq h0
    obtain ⟨θ,ht⟩ := hRep q h0
    rw [← ht,← hLift]
    change (((L (0,θ,q.2.2)).1:ℝ):Circle)=0
    rw [hSheet θ q.2.2 hq,AddCircle.coe_zero]
  · intro q hq h0 hLow
    obtain ⟨θ,ht⟩ := hRep q h0
    have hc : (F q).2.2=(L (0,θ,q.2.2)).2.2 := by
      rw [← ht,← hLift]
      rfl
    rw [hc]
    have hz : q.2.2∈Icc lowTop 2 := ⟨hLow,hq.2⟩
    by_cases h : |q.2.2|≤ r
    · exact (hInner θ _ hz h).trans (sub_le_sub_left (min_le_left _ _) _)
    · exact (M.centre_down θ _ hz (le_of_not_ge h)).trans (sub_le_sub_left (min_le_right _ _) _)

set_option maxHeartbeats 1300000 in
/-- Without an assumption of nonsingular entrance times, every
postcritical initial point in the physical band has almost-sure
eventual low-band capture. The cone and distortion proof applies
on the full forward-invariant band, before the last low-band step. -/
theorem postcritical_lowBand_capture
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L) {degree : ℤ}
    (hDeck : ExactPhysicalDeck L degree) {r dOut dIn : ℝ}
    (hdOut : 0< dOut) (hdIn : 0< dIn) (M : PostcriticalOuterMargins L r dOut)
    (hSheet : ∀ θ z : ℝ, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    (hInner : ∀ θ z : ℝ, z∈Icc lowTop 2 → |z|≤ r → (L (0,θ,z)).2.2≤ z-dIn)
    {Λ A B H : ℝ}
    (hCone : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow (-2:ℝ) 2) Λ A B H) :
    let F := quotientPhysicalLift L
    (∃ N : ℕ, ∃ U : Set Circle, IsOpen U ∧ 0∈U ∧
      ∀ p∈physicalWindow (-2) 2, p.1∈U → ∃ n≤ N, (F^[n]) p∈lowBand) ∧
    (∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow (-2) 2)),
      ∃ N : ℕ, ∀ n≥N, (F^[n]) p∈lowBand) := by
  dsimp only
  let F := quotientPhysicalLift L
  have hF : Continuous F := quotientPhysicalLift_continuous hL.continuous hDeck
  have hLift : Semiconj liftProjection L F := quotientPhysicalLift_semiconj hDeck
  obtain ⟨hIn,hBelow,hLow,hUp⟩ := postcritical_outer_margins_descend hLift M
  obtain ⟨hSh,hDrop⟩ := postcritical_quotient_sheet_drop hLift M hSheet hInner
  have hpos : 0< min dIn dOut := lt_min hdIn hdOut
  obtain ⟨M',hM'⟩ := lowBand_uniform_entry_from_below F hdOut hBelow hUp
  have hJoin {p : State} (hp : p∈physicalWindow (-2) 2) {n : ℕ}
      (hn : (F^[n]) p∈belowHeight lowTop) :
      ∃ j≤ M', (F^[j+n]) p∈lowBand := by
    obtain ⟨j,hj,h⟩ := hM' ((F^[n]) p) ⟨(hIn.iterate n) hp,hn⟩
    exact ⟨j,hj,by rwa [← iterate_add_apply] at h⟩
  refine ⟨?_,?_⟩
  · obtain ⟨N,U,hU,h0,ht⟩ := open_escape_tube_of_inward_sheet F hF (-2) 2 lowTop (min dIn dOut) hpos
      hIn hSh hDrop
    refine ⟨M'+N,U,hU,h0,fun p hp hU => ?_⟩
    obtain ⟨n,hn,h₁⟩ := ht p hp hU
    obtain ⟨j,hj,h₂⟩ := hJoin hp h₁
    exact ⟨j+n,Nat.add_le_add hj hn,h₂⟩
  · have hAE := coupled_postcritical_ae_on_band F hF L hL hLift (-2) 2 lowTop (min dIn dOut) hpos
      hIn hBelow hSh hDrop hCone
    have hmem : ∀ᵐ p ∂((volume:Measure State).restrict (physicalWindow (-2) 2)),
        p∈physicalWindow (-2) 2 :=
      ae_restrict_mem (measurableSet_Icc.preimage (measurable_snd.comp measurable_snd))
    filter_upwards [hAE,hmem] with p hp hW
    obtain ⟨n,hn⟩ := hp
    obtain ⟨j,_,hj⟩ := hJoin hW (hn n le_rfl)
    refine ⟨j+n,fun l hl => ?_⟩
    have he := (hLow.iterate (l-(j+n))) hj
    rwa [← iterate_add_apply,Nat.sub_add_cancel hl] at he

/-- A concrete quantitative neighbourhood of the reference in
which the zero-sheet postcritical descent forces almost-sure low
capture and also supplies a uniform open escape tube. -/
theorem reference_nearby_postcritical_low_capture (δ ν : ℝ) {ε η ρ : ℝ}
    (P : GoodParameters ε η ρ) {r : ℝ} (hr : 0< r) (hr₁ : r≤ 1) :
    ∃ (k₀ : ℕ) (dOut : ℝ), 0< dOut ∧ ∀ k≥k₀, ∀ (L : LiftState→LiftState),
      ContDiff ℝ 2 L → ExactPhysicalDeck L ((4*(k:ℤ)+1):ℤ) →
      (∀ p : LiftState, p.2.2∈Icc (-2:ℝ) 2 →
        ‖L p-referenceRealLift k δ ν ε η 0 p‖≤ dOut) →
      (∀ p : LiftState, p.2.2∈Icc (-2:ℝ) 2 →
        ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η 0) p‖≤ 1) →
      (∀ θ z : ℝ, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0) →
      ∀ dIn : ℝ, 0< dIn →
        (∀ θ z : ℝ, z∈Icc lowTop 2 → |z|≤ r → (L (0,θ,z)).2.2≤ z-dIn) →
        let F := quotientPhysicalLift L
        (∃ N : ℕ, ∃ U : Set Circle, IsOpen U ∧ 0∈U ∧
          ∀ p∈physicalWindow (-2) 2, p.1∈U → ∃ n≤ N, (F^[n]) p∈lowBand) ∧
        (∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow (-2) 2)),
          ∃ N : ℕ, ∀ n≥N, (F^[n]) p∈lowBand) := by
  obtain ⟨k₀,hk₀⟩ := reference_lift_robust_cone δ ν ε η 0 (-2) 2
  obtain ⟨dOut,hdOut,hOut⟩ := exists_postcritical_outer_margins P hr hr₁
  refine ⟨k₀,dOut,hdOut,fun k hk L hL hDeck h0 h1 hSheet dIn hdIn hInner => ?_⟩
  obtain ⟨B,H,hCone⟩ := hk₀ k hk L hL hDeck.equivariant h1
  exact postcritical_lowBand_capture L hL hDeck hdOut hdIn (hOut k δ ν L h0) hSheet hInner hCone

#print axioms lowBand_uniform_entry_from_below
#print axioms postcritical_quotient_sheet_drop
#print axioms postcritical_lowBand_capture
#print axioms reference_nearby_postcritical_low_capture

end
end BasinCrisis
