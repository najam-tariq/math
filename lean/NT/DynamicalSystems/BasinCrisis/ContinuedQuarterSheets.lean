import NT.DynamicalSystems.BasinCrisis.PhysicalSheetCoordinates

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

abbrev quarterSheetCenter : ℝ := 1/4

structure ContinuedQuarterSheets (L : LiftState→LiftState) (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (k : ℕ) (w τ : ℝ) where
  stable : UpperSheetCenter→ᵇ ℝ
  second : UpperSheetCenter→ℝ
  angle_deck : ExactAngleDeck L
  stable_small : SmallSheet stable quarterSheetCenter w τ
  second_small : SmallSheet second (secondQuarterBranch k) w τ
  expand : ℝ
  cross : ℝ
  bound : ℝ
  physical_bounds : ExpandingSheetBounds (sheetHorizontal L) (sheetCenter F hIn) expand cross bound
  residual_margin : 1<expand-τ*bound
  stable_eq : ∀ z, sheetResidual (sheetHorizontal L) (sheetCenter F hIn) (k:ℝ)
    stable z (stable z)=0
  second_eq : ∀ z, sheetResidual (sheetHorizontal L) (sheetCenter F hIn) (3*(k:ℝ))
    stable z (second z)=0

private theorem secondQuarterBranch_affine (k : ℕ) :
    (4*(k:ℝ)+1)*secondQuarterBranch k-3*(k:ℝ)=quarterSheetCenter := by
  have hm : (4*(k:ℝ)+1)≠0 := by positivity
  unfold secondQuarterBranch quarterSheetCenter
  field_simp [hm]
  ring

set_option maxHeartbeats 1300000 in
/-- Continue the entire quarter sheet over the physical
center band and its second inverse branch for the same
coupled lift. Both graphs have the requested position and
slope bounds. -/
theorem concrete_quarter_sheets_uniform_width
    (δ ν ε η : ℝ) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∀ (w τ : ℝ), 0<w → 0<τ → τ≤1 → ∃ r : ℝ, 0<r ∧
      ∀ (μ : ℝ) (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L →
      LiftDeckEquivariant L → Semiconj liftProjection L F →
      ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          Nonempty (ContinuedQuarterSheets L F hIn k w τ) := by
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
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hBounds : ExpandingSheetBounds X Y Λ r B :=
    physical_sheet_bounds (hL.differentiable (by norm_num)) hAngle hLift hIn (fun p hp => by
      obtain ⟨_,hb,hc,hd⟩ := hJ.2.2 p hp
      exact ⟨hJ.1.expansion p hp 0 (by simp),hb,hc,hd⟩)
  have hAt (z : UpperSheetCenter) : |X quarterSheetCenter z-(k:ℝ)-quarterSheetCenter| ≤ r := by
    have hh := hNear.map_error (quarterSheetCenter,realAngleRep z.1,z.2.val) z.2.property
    have hE := (norm_fst_le _).trans hh
    change |X quarterSheetCenter z-(4*(k:ℝ)+1)*quarterSheetCenter| ≤ r at hE
    rwa [show (4*(k:ℝ)+1)*quarterSheetCenter=(k:ℝ)+quarterSheetCenter by unfold quarterSheetCenter; ring,
      ←sub_sub] at hE
  obtain ⟨g,hg,hgClose,hgEq⟩ := hBounds.invariant_sheet hB₀ hRoom hrτ hτ.le hτ' hw hrW hAt
  have hAt₂ (z : UpperSheetCenter) :
      |X (secondQuarterBranch k) z-3*(k:ℝ)-quarterSheetCenter| ≤ r := by
    have hh := hNear.map_error (secondQuarterBranch k,realAngleRep z.1,z.2.val) z.2.property
    have hE := (norm_fst_le _).trans hh
    change |X (secondQuarterBranch k) z-(4*(k:ℝ)+1)*secondQuarterBranch k| ≤ r at hE
    have he := secondQuarterBranch_affine k
    rwa [show (4*(k:ℝ)+1)*secondQuarterBranch k=3*(k:ℝ)+quarterSheetCenter by linarith only [he],
      ←sub_sub] at hE
  have hpB : B+1 ≤ Λ-τ*B := by
    have hh := mul_le_mul_of_nonneg_right hτ' hB₀
    dsimp [Λ]
    linarith only [hh,hB,hRoom]
  have hp₂ : 2<Λ-τ*B := by
    have hh := mul_le_mul_of_nonneg_right hτ' hB₀
    dsimp [Λ]
    linarith only [hh,hB,hRoom]
  have hp : 0<Λ-τ*B := by linarith only [hp₂]
  have hMargin : r+w<(Λ-τ*B)*w := by
    have hh := mul_lt_mul_of_pos_right hp₂ hw
    linarith only [hh,hrW]
  have hSlope : (r+τ*B)/(Λ-τ*B) ≤ τ := by
    apply (div_le_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_left hpB hτ.le
    linarith only [hh,hrτ]
  obtain ⟨q,hq,hqEq,hqLip⟩ := hBounds.inverse_sheet hB₀ hg hτ.le hw hp hMargin hAt₂
  refine ⟨⟨g,q,hAngle,hg,⟨?_,?_⟩,Λ,r,B,hBounds,by linarith only [hp₂],hgEq,hqEq⟩⟩
  · intro z
    exact (hq z).trans ((div_le_iff₀ hp).mpr (by rw [mul_comm]; exact hMargin.le))
  · exact fun z z' => (hqLip z z').trans (mul_le_mul_of_nonneg_right hSlope dist_nonneg)

theorem concrete_quarter_sheets
    (δ ν ε η : ℝ) {w τ : ℝ} (hw : 0<w) (hτ : 0<τ) (hτ' : τ ≤ 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ r : ℝ, 0<r ∧
      ∀ (μ : ℝ) (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L →
      LiftDeckEquivariant L → Semiconj liftProjection L F →
      ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
          Nonempty (ContinuedQuarterSheets L F hIn k w τ) := by
  obtain ⟨k₀,h⟩ := concrete_quarter_sheets_uniform_width δ ν ε η
  exact ⟨k₀,fun k hk => h k hk w τ hw hτ hτ'⟩

theorem ContinuedQuarterSheets.stable_maps {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {k : ℕ} {w τ : ℝ} (S : ContinuedQuarterSheets L F hIn k w τ)
    (hLift : Semiconj liftProjection L F) (z : UpperSheetCenter) :
    F (upperSheetPoint (S.stable z:Circle) z)=
      upperSheetPoint (S.stable (sheetCenter F hIn (S.stable z) z):Circle)
        (sheetCenter F hIn (S.stable z) z) := by
  apply Prod.ext
  · have h := S.stable_eq z
    unfold sheetResidual at h
    have hh : sheetHorizontal L (S.stable z) z=
        (k:ℝ)+S.stable (sheetCenter F hIn (S.stable z) z) := by linarith only [h]
    have hF := congrArg Prod.fst (hLift.eq (S.stable z,realAngleRep z.1,z.2.val))
    have hk₀ : ((k:ℝ):Circle)=0 :=
      (AddCircle.coe_eq_zero_iff _).2 ⟨(k:ℤ),by simp [zsmul_eq_mul]⟩
    change ((sheetHorizontal L (S.stable z) z:ℝ):Circle)=
      (F ((S.stable z:Circle),(realAngleRep z.1:Circle),z.2.val)).1 at hF
    rw [hh,AddCircle.coe_add,hk₀,zero_add,realAngleRep_coe] at hF
    exact hF.symm
  · rfl

theorem ContinuedQuarterSheets.second_maps {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {k : ℕ} {w τ : ℝ} (S : ContinuedQuarterSheets L F hIn k w τ)
    (hLift : Semiconj liftProjection L F) (z : UpperSheetCenter) :
    F (upperSheetPoint (S.second z:Circle) z)=
      upperSheetPoint (S.stable (sheetCenter F hIn (S.second z) z):Circle)
        (sheetCenter F hIn (S.second z) z) := by
  apply Prod.ext
  · have h := S.second_eq z
    unfold sheetResidual at h
    have hh : sheetHorizontal L (S.second z) z=
        3*(k:ℝ)+S.stable (sheetCenter F hIn (S.second z) z) := by linarith only [h]
    have hF := congrArg Prod.fst (hLift.eq (S.second z,realAngleRep z.1,z.2.val))
    have hk₀ : ((3*(k:ℝ):ℝ):Circle)=0 :=
      (AddCircle.coe_eq_zero_iff _).2 ⟨3*(k:ℤ),by simp [zsmul_eq_mul]⟩
    change ((sheetHorizontal L (S.second z) z:ℝ):Circle)=
      (F ((S.second z:Circle),(realAngleRep z.1:Circle),z.2.val)).1 at hF
    rw [hh,AddCircle.coe_add,hk₀,zero_add,realAngleRep_coe] at hF
    exact hF.symm
  · rfl

/-- A continued fixed point with the chosen deck displacement
belongs to the invariant sheet. The residual at its horizontal
coordinate equals its distance in signed horizontal coordinate
from the sheet, while the residual expands by more than one. -/
theorem ContinuedQuarterSheets.contains_shift_fixed {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {k : ℕ} {w τ : ℝ} (S : ContinuedQuarterSheets L F hIn k w τ)
    (hLift : Semiconj liftProjection L F) (hτ : 0 ≤ τ)
    (p : LiftState) (hp : p.2.2∈Icc 0 highTop)
    (hShift : L p=p+deckTranslation (k:ℤ) 0) :
    p.1=S.stable ((p.2.1:Circle),⟨p.2.2,hp⟩) := by
  let z : UpperSheetCenter := ((p.2.1:Circle),⟨p.2.2,hp⟩)
  have hx : sheetHorizontal L p.1 z=p.1+(k:ℝ) := by
    rw [sheetHorizontal_on_real S.angle_deck p.1 p.2.1 z rfl]
    change (L p).1=_
    rw [hShift]
    rfl
  have hy : sheetCenter F hIn p.1 z=z := by
    have h := sheetCenter_on_real hLift (hIn:=hIn) p.1 p.2.1 z rfl
    change ((sheetCenter F hIn p.1 z).1,(sheetCenter F hIn p.1 z).2.val)=
      ((((L p).2.1:ℝ):Circle),(L p).2.2) at h
    rw [hShift] at h
    have h' : ((sheetCenter F hIn p.1 z).1,(sheetCenter F hIn p.1 z).2.val)=(z.1,z.2.val) := by
      simpa [z,deckTranslation] using h
    have hAngle : (sheetCenter F hIn p.1 z).1=z.1 :=
      congrArg (fun u : Circle×ℝ => u.1) h'
    have hHeight : (sheetCenter F hIn p.1 z).2.val=z.2.val :=
      congrArg (fun u : Circle×ℝ => u.2) h'
    exact Prod.ext hAngle (Subtype.ext hHeight)
  have hRes : sheetResidual (sheetHorizontal L) (sheetCenter F hIn) (k:ℝ)
      S.stable z p.1=p.1-S.stable z := by
    unfold sheetResidual
    rw [hx,hy,add_sub_cancel_right]
  have h := S.physical_bounds.residual_dist_lower (k:=(k:ℝ)) S.stable_small hτ z p.1 (S.stable z)
  rw [hRes,S.stable_eq,sub_zero] at h
  have hPos := S.residual_margin
  have hZero : |p.1-S.stable z|=0 := by
    have hn := abs_nonneg (p.1-S.stable z)
    by_contra hne
    have hh := mul_lt_mul_of_pos_right hPos (lt_of_le_of_ne hn (fun he => hne he.symm))
    rw [one_mul] at hh
    exact hh.not_ge h
  exact sub_eq_zero.mp (abs_eq_zero.mp hZero)

#print axioms concrete_quarter_sheets_uniform_width
#print axioms concrete_quarter_sheets
#print axioms ContinuedQuarterSheets.stable_maps
#print axioms ContinuedQuarterSheets.second_maps
#print axioms ContinuedQuarterSheets.contains_shift_fixed

end
end BasinCrisis
