import NT.DynamicalSystems.BasinCrisis.ContinuedQuarterSheets

namespace BasinCrisis

open Real Set Function
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

def centerSheetEmbedding (g : UpperSheetCenter→ℝ) (z : UpperSheetCenter) : State :=
  upperSheetPoint (g z:Circle) z

def centerSheetUpdate (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (g : UpperSheetCenter→ℝ) (z : UpperSheetCenter) : UpperSheetCenter :=
  sheetCenter F hIn (g z) z

theorem centerSheetEmbedding_continuous {g : UpperSheetCenter→ℝ} (hg : Continuous g) :
    Continuous (centerSheetEmbedding g) :=
  ((AddCircle.continuous_mk' (p:=1)).comp hg).prodMk
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem centerSheetUpdate_continuous {F : State→State} (hF : Continuous F)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    {g : UpperSheetCenter→ℝ} (hg : Continuous g) :
    Continuous (centerSheetUpdate F hIn g) := by
  let R := F ∘ centerSheetEmbedding g
  have hR : Continuous R := hF.comp (centerSheetEmbedding_continuous hg)
  exact hR.snd.fst.prodMk (hR.snd.snd.subtype_mk _)

set_option maxHeartbeats 1200000 in
/-- The full coupled lift has a forward-invariant Lipschitz center
sheet near horizontal coordinate zero, on the trapped upper band.
This is a topological graph construction, not an analytic circle continuation. -/
theorem concrete_zero_center_sheet
    (δ ν ε η : ℝ) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∀ (w τ : ℝ), 0<w → 0<τ → τ≤1 → ∃ r : ℝ, 0<r ∧
      ∀ (μ : ℝ) (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L →
      LiftDeckEquivariant L → Semiconj liftProjection L F →
      ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        ∃ g : UpperSheetCenter→ᵇ ℝ, SmallSheet g 0 w τ ∧
          Semiconj (centerSheetEmbedding g) (centerSheetUpdate F hIn g) F := by
  obtain ⟨k₀,B,hB,hMain⟩ := uniform_reference_coupled_blocks δ ν ε η 0 0 highTop
  refine ⟨k₀,fun k hk w τ hw hτ hτ' => ?_⟩
  obtain ⟨hRoom,H,hJet⟩ := hMain k hk
  let r := min w τ
  have hr : 0<r := lt_min hw hτ
  have hrW : r ≤ w := min_le_left _ _
  have hrτ : r ≤ τ := min_le_right _ _
  refine ⟨r,hr,fun μ L F hL hDeck hLift hIn hNear => ?_⟩
  have hExact := nearby_lift_exact_deck hDeck hNear.map_error
  have hAngle (p : LiftState) (j : ℤ) : L (p+deckTranslation 0 j)=L p+deckTranslation 0 j := by
    simpa only [Int.cast_zero,mul_zero,deckTranslation] using hExact 0 j p
  have hJ := hJet L hr.le (hrτ.trans hτ')
    (fun p hp => by rw [←reference_lift_height_first_eq k δ ν ε η μ 0]; exact hNear.first_error p hp)
    (fun p hp => by rw [←reference_lift_height_second_eq k δ ν ε η μ 0]; exact hNear.second_error p hp)
  let X := sheetHorizontal L
  let Y := sheetCenter F hIn
  let Λ := 4*(k:ℝ)
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hBounds : ExpandingSheetBounds X Y Λ r B :=
    physical_sheet_bounds (hL.differentiable (by norm_num)) hAngle hLift hIn (fun p hp => by
      obtain ⟨_,hb,hc,hd⟩ := hJ.2.2 p hp
      exact ⟨hJ.1.expansion p hp 0 (by simp),hb,hc,hd⟩)
  have hAt (z : UpperSheetCenter) : |X 0 z-0-0|≤r := by
    have h := (norm_fst_le (L (0,realAngleRep z.1,z.2.val)-
      referenceRealLift k δ ν ε η μ (0,realAngleRep z.1,z.2.val))).trans
      (hNear.map_error _ z.2.property)
    change |X 0 z-(4*(k:ℝ)+1)*0|≤r at h
    simpa only [mul_zero,sub_zero] using h
  obtain ⟨g,hg,_,hRoot⟩ := hBounds.invariant_sheet hB₀ hRoom hrτ hτ.le hτ' hw hrW hAt
  refine ⟨g,hg,fun z => ?_⟩
  have h := hRoot z
  change X (g z) z-0-g (Y (g z) z)=0 at h
  have he : X (g z) z=g (Y (g z) z) := by rwa [sub_zero,sub_eq_zero] at h
  let q : LiftState := (g z,realAngleRep z.1,z.2.val)
  have hq : liftProjection q=centerSheetEmbedding g z := by
    simp only [q,liftProjection,centerSheetEmbedding,upperSheetPoint,realAngleRep_coe]
  apply Prod.ext
  · rw [←hq,←hLift.eq]
    change ((g (Y (g z) z):ℝ):Circle)=((X (g z) z:ℝ):Circle)
    rw [he]
  · rfl

#print axioms centerSheetUpdate_continuous
#print axioms concrete_zero_center_sheet

end
end BasinCrisis
