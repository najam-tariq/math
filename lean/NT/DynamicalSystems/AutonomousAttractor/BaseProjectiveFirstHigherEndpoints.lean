import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstStripExtremes

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- The whole closed lift of the overlap is strictly inside the
initial arc. The outer arc endpoints have sine deviation δ, while
the overlap has deviation at most b⁻³ < δ. -/
theorem firstHigherArcLift_closure_subset (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) :
    closure (firstHigherArcLift b (α,scaleAnisotropy b (by linarith),τ) M i) ⊆
      initialPhaseLift b τ i := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := firstHigherArcLift b p M i
  let δ := initialBandRadius b
  let a := initialEndpoint δ τ i false
  let c := initialEndpoint δ τ i true
  let φ (u : ℝ) := |BaseSine.sine (u:UnitAddCircle)-initialLevel i.1 τ|
  have hδ := initialBandRadius_pos_le hb
  have hsmall : (b⁻¹)^3<δ := by
    convert firstStripAngleSize_lt_band_half hb using 1 <;>
      unfold firstStripAngleSize <;> ring
  have hbound (side : Bool) : φ (initialEndpoint δ τ i side)=δ := by
    have hL := abs_lt.mp (initialEndpointLevel_abs_lt_one hδ.1.le hδ.2 hτ i side)
    have hval : Real.sin (2*Real.pi*sineInverse (initialEndpointLevel δ τ i side)) =
        initialEndpointLevel δ τ i side := by
      rw [sineInverse,mul_div_cancel₀ _ (by positivity : 2*Real.pi≠0)]
      exact Real.sin_arcsin hL.1.le hL.2.le
    change |BaseSine.sine ((initialEndpoint δ τ i side):UnitAddCircle)-initialLevel i.1 τ|=δ
    have hθ : BaseSine.sine ((initialEndpoint δ τ i side):UnitAddCircle) =
        initialEndpointLevel δ τ i side := by
      rw [BaseSine.sine_coe,initialEndpoint]
      split
      · exact hval
      · rw [show 2*Real.pi*(1/2-sineInverse (initialEndpointLevel δ τ i side)) =
          Real.pi-2*Real.pi*sineInverse (initialEndpointLevel δ τ i side) by ring,Real.sin_pi_sub]
        exact hval
    rw [hθ,initialEndpointLevel]
    split
    · rw [add_sub_cancel_left,abs_of_nonneg hδ.1.le]
    · rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg hδ.1.le]
  have hsub : S ⊆ Icc a c := fun _ hu => ⟨hu.1.1.le,hu.1.2.le⟩
  have h₁ : closure S ⊆ Icc a c := closure_minimal hsub isClosed_Icc
  have hc : Continuous φ := by
    apply Continuous.abs
    apply Continuous.sub _ continuous_const
    simpa only [BaseSine.sine_coe] using
      Real.continuous_sin.comp (continuous_const.mul continuous_id :
        Continuous (fun x : ℝ => (2*Real.pi)*x))
  have h₂ : closure S ⊆ {x | φ x ≤ (b⁻¹)^3} :=
    closure_minimal (fun u hu => firstHigherCritical_sine_deviation b α τ hb hτ hM hNR i hu.2
      ⟨u,hu.1,rfl⟩) (isClosed_le hc continuous_const)
  intro u hu
  have h := h₁ hu
  have hφ : φ u ≤ (b⁻¹)^3 := h₂ hu
  have ha : u≠a := fun he => hsmall.not_ge (by rwa [he,hbound false] at hφ)
  have hc' : u≠c := fun he => hsmall.not_ge (by rwa [he,hbound true] at hφ)
  exact ⟨lt_of_le_of_ne h.1 ha.symm,lt_of_le_of_ne h.2 hc'⟩

private theorem firstStripGraphDifference_continuous_phase (α τ : ℝ) (a : Pos)
    (x y : UnitAddCircle) (M : ℕ) :
    Continuous (firstStripGraphDifference α a id (fun _ => τ) x y M) := by
  let p : Parameter := (α,a,τ)
  have hq := AddCircle.continuous_mk' (1:ℝ)
  have hF : Continuous (firstForwardStripCurve α a id (fun _ => τ) x M) :=
    continuous_snd.comp (((baseReturn p).continuous.iterate M).comp
      ((hq.comp (continuous_id.sub continuous_const)).prodMk continuous_const))
  have hB : Continuous (firstBackwardStripCurve α a id (fun _ => τ) y M) :=
    continuous_snd.comp (((baseReturn p).symm.continuous.iterate M).comp
      ((hq.comp (continuous_id.add continuous_const)).prodMk continuous_const))
  exact (smallAngleLift_continuous.comp hF).sub (smallAngleLift_continuous.comp hB)

theorem extremeSeed_membership (b : ℝ) (hb : 24 ≤ b) :
    let lc := halfAngleCut b⁻¹
    let rc := 1-lc
    let re := halfAngleCut ((b⁻¹)^3)
    let le := -re
    (lc:UnitAddCircle)∈firstContracting b ∧ (rc:UnitAddCircle)∈firstContracting b ∧
    (le:UnitAddCircle)∈firstExpanding b ∧ (re:UnitAddCircle)∈firstExpanding b := by
  have hb₀ : 0 < b := by linarith
  let lc := halfAngleCut b⁻¹
  let rc := 1-lc
  let re := halfAngleCut ((b⁻¹)^3)
  let le := -re
  have harcs := firstScale_arc_realization b (by linarith)
  have hc : lc≤rc := by
    have h : lc≤1/2 := (halfAngleCut_mem (inv_nonneg.mpr hb₀.le)).2
    change lc≤1-lc
    linarith only [h]
  have he : le≤re := neg_le_self (halfAngleCut_mem (by positivity : 0≤(b⁻¹)^3)).1
  change (lc:UnitAddCircle)∈firstContracting b ∧ (rc:UnitAddCircle)∈firstContracting b ∧
    (le:UnitAddCircle)∈firstExpanding b ∧ (re:UnitAddCircle)∈firstExpanding b
  rw [harcs.1,harcs.2]
  exact ⟨⟨lc,left_mem_Icc.mpr hc,rfl⟩,⟨rc,right_mem_Icc.mpr hc,rfl⟩,
    ⟨le,left_mem_Icc.mpr he,rfl⟩,⟨re,right_mem_Icc.mpr he,rfl⟩⟩

/-- The two moving endpoint equations use fixed edge seeds, with
their roles interchanged on a falling branch. -/
theorem firstHigherArcLift_endpoints_extreme_roots (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let S := firstHigherArcLift b (α,a,τ) M i
    let L := firstStripLowerDiff b α a id (fun _ => τ) M
    let U := firstStripUpperDiff b α a id (fun _ => τ) M
    (sInf S∈initialPhaseLift b τ i ∧ sSup S∈initialPhaseLift b τ i) ∧
      (if i.2=true then U (sInf S)=0 ∧ L (sSup S)=0 else L (sInf S)=0 ∧ U (sSup S)=0) := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := firstHigherArcLift b p M i
  let J := initialPhaseLift b τ i
  let L := firstStripLowerDiff b α a id (fun _ => τ) M
  let U := firstStripUpperDiff b α a id (fun _ => τ) M
  let l := sInf S
  let r := sSup S
  change (l∈J ∧ r∈J) ∧ (if i.2=true then U l=0 ∧ L r=0 else L l=0 ∧ U r=0)
  obtain ⟨hS,hlr⟩ := firstHigherArcLift_eq_Ioo b α τ hb hτ hM hNR i
  have hSc : closure S=Icc l r := by
    change S=Ioo l r at hS
    rw [hS,closure_Ioo (ne_of_lt hlr)]
  have hsub := firstHigherArcLift_closure_subset b α τ hb hτ hM hNR i
  have hlc : l∈closure S := by rw [hSc]; exact left_mem_Icc.mpr hlr.le
  have hrc : r∈closure S := by rw [hSc]; exact right_mem_Icc.mpr hlr.le
  have hlJ : l∈J := hsub hlc
  have hrJ : r∈J := hsub hrc
  have hcrit (u : ℝ) (hu : u∈J) : (u:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,u,hu,rfl⟩
  have hLc : Continuous L := firstStripGraphDifference_continuous_phase α τ a _ _ M
  have hUc : Continuous U := firstStripGraphDifference_continuous_phase α τ a _ _ M
  have hclosed : IsClosed {u : ℝ | L u≤0 ∧ 0≤U u} :=
    (isClosed_le hLc continuous_const).inter (isClosed_le continuous_const hUc)
  have hsign : closure S ⊆ {u : ℝ | L u≤0 ∧ 0≤U u} := by
    apply closure_minimal _ hclosed
    intro u hu
    exact (firstOverlap_projection_iff_extreme_signs b α τ hb hτ hM hNR (hcrit u hu.1)).mp
      (interior_subset hu.2)
  have hstrict (u : ℝ) (hu : u∈J) (hL : L u<0) (hU : 0<U u) : u∈S := by
    let W := J ∩ {v : ℝ | L v<0 ∧ 0<U v}
    have hW : IsOpen W :=
      isOpen_Ioo.inter ((isOpen_lt hLc continuous_const).inter (isOpen_lt continuous_const hUc))
    have hsub' : W ⊆ firstRawHigherArcLift b p M i := by
      rintro v ⟨hv,hLv,hUv⟩
      exact ⟨hv,(firstOverlap_projection_iff_extreme_signs b α τ hb hτ hM hNR (hcrit v hv)).mpr
        ⟨hLv.le,hUv.le⟩⟩
    change u∈firstHigherArcLift b p M i
    rw [firstHigherArcLift_eq_interior b p M i]
    exact interior_maximal hsub' hW ⟨hu,hL,hU⟩
  have hln : l∉S := fun h => (lt_irrefl l) (show l∈Ioo l r from hS ▸ h).1
  have hrn : r∉S := fun h => (lt_irrefl r) (show r∈Ioo l r from hS ▸ h).2
  let m := (l+r)/2
  have hlm : l < m := by dsimp [m]; linarith only [hlr]
  have hmr : m < r := by dsimp [m]; linarith only [hlr]
  have hm : m∈S := by
    change S=Ioo l r at hS
    rw [hS]
    exact ⟨hlm,hmr⟩
  have hmJ : m∈J := hm.1
  have hms := hsign (subset_closure hm)
  obtain ⟨hlc',hrc',hle',hre'⟩ := extremeSeed_membership b hb
  have hLo := firstStripGraphDifference_oriented_expand b α τ hb hτ hM hNR i hlc' hre'
  have hUp := firstStripGraphDifference_oriented_expand b α τ hb hτ hM hNR i hrc' hle'
  have hp₁ : 0 < Real.pi/4*(m-l) := mul_pos (by positivity) (sub_pos.mpr hlm)
  have hp₂ : 0 < Real.pi/4*(r-m) := mul_pos (by positivity) (sub_pos.mpr hmr)
  refine ⟨⟨hlJ,hrJ⟩,?_⟩
  by_cases hi : i.2=true
  · rw [if_pos hi]
    have h₁ : Real.pi/4*(m-l) ≤ L m-L l := by
      simpa only [orientedStripDifference,if_pos hi] using hLo l hlJ m hmJ hlm.le
    have h₂ : Real.pi/4*(r-m) ≤ U r-U m := by
      simpa only [orientedStripDifference,if_pos hi] using hUp m hmJ r hrJ hmr.le
    have hL : L l<0 := by linarith only [h₁,hp₁,hms.1]
    have hU : 0<U r := by linarith only [h₂,hp₂,hms.2]
    refine ⟨(le_of_not_gt fun h => hln (hstrict l hlJ hL h)).antisymm (hsign hlc).2,
      (hsign hrc).1.antisymm (le_of_not_gt fun h => hrn (hstrict r hrJ h hU))⟩
  · rw [if_neg hi]
    have h₁ : Real.pi/4*(m-l) ≤ -U m-(-U l) := by
      simpa only [orientedStripDifference,if_neg hi] using hUp l hlJ m hmJ hlm.le
    have h₂ : Real.pi/4*(r-m) ≤ -L r-(-L m) := by
      simpa only [orientedStripDifference,if_neg hi] using hLo m hmJ r hrJ hmr.le
    have hU : 0<U l := by linarith only [h₁,hp₁,hms.2]
    have hL : L r<0 := by linarith only [h₂,hp₂,hms.1]
    refine ⟨(hsign hlc).1.antisymm (le_of_not_gt fun h => hln (hstrict l hlJ h hU)),
      (le_of_not_gt fun h => hrn (hstrict r hrJ hL h)).antisymm (hsign hrc).2⟩

#print axioms firstHigherArcLift_closure_subset
#print axioms firstHigherArcLift_endpoints_extreme_roots

end
end AutonomousStrange.BaseProjective
