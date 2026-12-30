import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondOverlapExtremes

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- Exact zero test for the raw second projection on its parent
interval, using the two actual circular fiber values. -/
theorem secondOverlap_projection_iff_graph_zero (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (i : InitialArcLabel) {u : ℝ} :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L → u∈firstHigherArcLift b p M i →
    ((u:UnitAddCircle)∈Prod.fst '' secondOverlap b p M m ↔
      ∃ x∈firstContracting b, ∃ y∈firstExpanding b,
        firstStripGraphDifference α p.2.1 id (fun _ => τ) x y m u=0) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let F := baseReturn p
  let θ := (u:UnitAddCircle)
  let J := firstHigherCritical b p M
  intro hc hu
  have hm₀ : 0 < m := by omega
  constructor
  · rintro ⟨z,⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩,hθ⟩
    have hxp := (congrArg Prod.fst hxz).trans hθ
    rw [baseReturn_first_iterate] at hxp
    have hyp := (congrArg Prod.fst hyz).trans hθ
    rw [baseReturn_symm_first_iterate] at hyp
    change y.1-(m+1) • (α:UnitAddCircle)=θ at hyp
    have hxf : x=forwardPhaseSeed p m θ x.2 :=
      Prod.ext (eq_sub_of_add_eq hxp) rfl
    have hyf : y=backwardPhaseSeed p m θ y.2 :=
      Prod.ext (eq_add_of_sub_eq hyp) rfl
    have hwF : (F^[m]) x=F z := by
      have he := iterate_succ_apply' (F : Torus→Torus) (m-1) x
      rw [show (m-1).succ=m by omega,hxz] at he
      exact he
    have hwB : (F.symm^[m]) y=F z := by
      have he : F.symm ((F.symm^[m]) y)=z := by
        rw [← iterate_succ_apply' (F.symm : Torus→Torus) m y]
        exact hyz
      exact (F.apply_symm_apply _).symm.trans (congrArg F he)
    refine ⟨x.2,hx.2,y.2,hy.2,sub_eq_zero.mpr ?_⟩
    rw [forwardStripCurve_eq_iterate,backwardStripCurve_eq_iterate,← hxf,← hyf,hwF,hwB]
  · rintro ⟨x,hx,y,hy,hzero⟩
    let f := firstForwardStripCurve α a id (fun _ => τ) x m u
    let g := firstBackwardStripCurve α a id (fun _ => τ) y m u
    obtain ⟨hf,hg⟩ := secondCurves_small_on_parentClosure b α τ hb hτ hM hm i hx hy hc
      (subset_closure hu)
    have hLift : smallAngleLift f=smallAngleLift g := sub_eq_zero.mp hzero
    have he : f=g := by
      have h := congrArg ((↑) : ℝ→UnitAddCircle) hLift
      rw [(smallAngleLift_exact hf le_rfl).1,(smallAngleLift_exact hg le_rfl).1] at h
      exact h
    obtain ⟨hF,hB⟩ := secondStripCurves_in_strip b α τ a hm₀ hu.2 hx hy
    let w : Torus := (θ+(α:UnitAddCircle),f)
    have hw : w∈criticalForwardStrip b p J m ∩ criticalBackwardStrip b p J m := by
      refine ⟨hF,?_⟩
      change (θ+(α:UnitAddCircle),f)∈criticalBackwardStrip b p J m
      rw [he]
      exact hB
    rw [criticalStrips_inter_eq_image_overlap b p J hm₀] at hw
    obtain ⟨z,hz,hz'⟩ := hw
    exact ⟨z,hz,add_right_cancel (congrArg Prod.fst hz')⟩

theorem secondOverlap_projection_iff_extreme_signs (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (i : InitialArcLabel) {u : ℝ} :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    SecondOverlapOrbitControl b p M m L → u∈firstHigherArcLift b p M i →
    ((u:UnitAddCircle)∈Prod.fst '' secondOverlap b p M m ↔
      firstStripLowerDiff b α a id (fun _ => τ) m u ≤ 0 ∧
      0 ≤ firstStripUpperDiff b α a id (fun _ => τ) m u) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let lc := halfAngleCut b⁻¹
  let rc := 1-lc
  let re := halfAngleCut ((b⁻¹)^3)
  let le := -re
  let g (xy : UnitAddCircle×UnitAddCircle) :=
    firstStripGraphDifference α a id (fun _ => τ) xy.1 xy.2 m u
  intro hc hu
  have hiff := secondOverlap_projection_iff_graph_zero b α τ hb hτ hM hm i hc hu
  change _ ↔ g (↑lc,↑re) ≤ 0 ∧ 0 ≤ g (↑rc,↑le)
  rw [hiff]
  constructor
  · rintro ⟨x,hx,y,hy,hz⟩
    have hh := secondStrip_difference_between_extremes b α τ hb hτ hM hm i hx hy hc (subset_closure hu)
    simpa only [hz] using hh
  · rintro ⟨hlo,hhi⟩
    have harr := firstScale_arc_realization b (by linarith)
    have hC : IsPreconnected (firstContracting b) := by
      rw [harr.2]
      exact isPreconnected_Icc.image _ (AddCircle.continuous_mk' 1).continuousOn
    have hE : IsPreconnected (firstExpanding b) := by
      rw [harr.1]
      exact isPreconnected_Icc.image _ (AddCircle.continuous_mk' 1).continuousOn
    let j : InitialArcLabel := (true,true)
    have hg : Continuous g := by
      simpa only [g,orientedStripDifference,if_pos (show j.2=true from rfl)] using
        orientedStripDifference_continuous_seeds α τ a m j u
    obtain ⟨hcl,hcr,hel,her⟩ := extremeSeed_membership b hb
    obtain ⟨⟨x,y⟩,hxy,hz⟩ := (hC.prod hE).intermediate_value
      (show (↑lc,↑re)∈firstContracting b ×ˢ firstExpanding b from ⟨hcl,her⟩)
      (show (↑rc,↑le)∈firstContracting b ×ˢ firstExpanding b from ⟨hcr,hel⟩)
      hg.continuousOn (show (0:ℝ)∈Icc (g (↑lc,↑re)) (g (↑rc,↑le)) from ⟨hlo,hhi⟩)
    exact ⟨x,hxy.1,y,hxy.2,hz⟩

def secondRawHigherArcLift (b : ℝ) (p : Parameter) (M m : ℕ) (i : InitialArcLabel) : Set ℝ :=
  firstHigherArcLift b p M i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' (Prod.fst '' secondOverlap b p M m)

def secondHigherArcLift (b : ℝ) (p : Parameter) (M m : ℕ) (i : InitialArcLabel) : Set ℝ :=
  firstHigherArcLift b p M i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' secondHigherCritical b p M m

theorem secondHigherArcLift_eq_interior (b : ℝ) (p : Parameter) (M m : ℕ) (i : InitialArcLabel) :
    secondHigherArcLift b p M m i=interior (secondRawHigherArcLift b p M m i) := by
  have hq : IsOpenMap ((↑) : ℝ→UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  have ho : IsOpen (firstHigherArcLift b p M i) :=
    isOpen_Ioo.inter (isOpen_interior.preimage (AddCircle.continuous_mk' 1))
  unfold secondHigherArcLift secondRawHigherArcLift secondHigherCritical
  rw [hq.preimage_interior_eq_interior_preimage (AddCircle.continuous_mk' 1),interior_inter,ho.interior_eq]

def secondOrientedLower (b α : ℝ) (a : Pos) (τ : ℝ) (m : ℕ) (i : InitialArcLabel) (u : ℝ) : ℝ :=
  if i.2=true then firstStripLowerDiff b α a id (fun _ => τ) m u
  else -firstStripUpperDiff b α a id (fun _ => τ) m u

def secondOrientedUpper (b α : ℝ) (a : Pos) (τ : ℝ) (m : ℕ) (i : InitialArcLabel) (u : ℝ) : ℝ :=
  if i.2=true then firstStripUpperDiff b α a id (fun _ => τ) m u
  else -firstStripLowerDiff b α a id (fun _ => τ) m u

theorem orientedBracket_roots {l r : ℝ} (hlr : l < r) {f g : ℝ→ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hsf : StrictMonoOn f (Ioo l r)) (hsg : StrictMonoOn g (Ioo l r))
    (hfl : f l < 0) (hfr : 0 < f r) (hgl : g l < 0) (hgr : 0 < g r) :
    ∃ A B, A∈Ioo l r ∧ B∈Ioo l r ∧ g A=0 ∧ f B=0 ∧
      ∀ u∈Ioo l r, (f u ≤ 0 ∧ 0 ≤ g u ↔ u∈Icc A B) := by
  have hrab {h : ℝ→ℝ} (hc : Continuous h) (hl : h l < 0) (hr : 0 < h r) :
      ∃ x∈Ioo l r, h x=0 := by
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc hlr.le hc.continuousOn
      (show (0:ℝ)∈Icc (h l) (h r) from ⟨hl.le,hr.le⟩)
    exact ⟨x,⟨lt_of_le_of_ne hx.1 (fun hxl => hl.ne (hxl ▸ hz)),
      lt_of_le_of_ne hx.2 (fun hxr => hr.ne' (hxr ▸ hz))⟩,hz⟩
  obtain ⟨A,hA,hAz⟩ := hrab hg hgl hgr
  obtain ⟨B,hB,hBz⟩ := hrab hf hfl hfr
  refine ⟨A,B,hA,hB,hAz,hBz,?_⟩
  intro u hu
  change f u ≤ 0 ∧ 0 ≤ g u ↔ A ≤ u ∧ u ≤ B
  have hl' : f u ≤ 0 ↔ u ≤ B := by rw [← hBz,hsf.le_iff_le hu hB]
  have hr' : 0 ≤ g u ↔ A ≤ u := by rw [← hAz,hsg.le_iff_le hA hu]
  rw [hl',hr',and_comm]

private theorem secondBracket_mono (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := firstHigherArcLift b p M i
    SecondOverlapOrbitControl b p M m L →
    StrictMonoOn (secondOrientedLower b α a τ m i) S ∧
    StrictMonoOn (secondOrientedUpper b α a τ m i) S := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := firstHigherArcLift b p M i
  intro hc
  obtain ⟨hlc,hrc,hle,hre⟩ := extremeSeed_membership b hb
  have hm1 := secondStrip_difference_oriented_expand b α τ hb hτ hM hm hL i hlc hre hc
  have hm2 := secondStrip_difference_oriented_expand b α τ hb hτ hM hm hL i hrc hle hc
  have hp (x y : ℝ) (hxy : x < y) : 0 < Real.pi/4*(y-x) :=
    mul_pos (by positivity) (sub_pos.mpr hxy)
  have h₁ : StrictMonoOn (fun u => orientedStripDifference i (firstStripLowerDiff b α a id (fun _ => τ) m u)) S :=
    fun x hx y hy hxy => sub_pos.mp ((hp x y hxy).trans_le (hm1 x hx y hy hxy.le))
  have h₂ : StrictMonoOn (fun u => orientedStripDifference i (firstStripUpperDiff b α a id (fun _ => τ) m u)) S :=
    fun x hx y hy hxy => sub_pos.mp ((hp x y hxy).trans_le (hm2 x hx y hy hxy.le))
  by_cases hi : i.2=true
  · exact ⟨fun _ hx _ hy hxy => by
      simpa only [secondOrientedLower,orientedStripDifference,if_pos hi] using h₁ hx hy hxy,
      fun _ hx _ hy hxy => by
        simpa only [secondOrientedUpper,orientedStripDifference,if_pos hi] using h₂ hx hy hxy⟩
  · exact ⟨fun _ hx _ hy hxy => by
      simpa only [secondOrientedLower,orientedStripDifference,if_neg hi] using h₂ hx hy hxy,
      fun _ hx _ hy hxy => by
        simpa only [secondOrientedUpper,orientedStripDifference,if_neg hi] using h₁ hx hy hxy⟩

/-- The actual second base region has a single nonempty interval
inside each parent. Its endpoints are the indicated extreme roots,
strictly in the parent interior. -/
theorem secondHigherArcLift_geometry (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := firstHigherArcLift b p M i
    SecondOverlapOrbitControl b p M m L →
    ∃ l r, l∈S ∧ r∈S ∧ l < r ∧
      secondRawHigherArcLift b p M m i=Icc l r ∧ secondHigherArcLift b p M m i=Ioo l r ∧
      secondOrientedUpper b α a τ m i l=0 ∧ secondOrientedLower b α a τ m i r=0 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := firstHigherArcLift b p M i
  let q := sInf S
  let z := sSup S
  let f := secondOrientedLower b α a τ m i
  let g := secondOrientedUpper b α a τ m i
  intro hc
  obtain ⟨hS,hqz⟩ := firstHigherArcLift_eq_Ioo b α τ hb hτ hM hc.initial i
  change S=Ioo q z at hS
  have hSc : closure S=Icc q z := by rw [hS,closure_Ioo (ne_of_lt hqz)]
  have hq : q∈closure S := by rw [hSc]; exact left_mem_Icc.mpr hqz.le
  have hz : z∈closure S := by rw [hSc]; exact right_mem_Icc.mpr hqz.le
  have hL' : 2*M+1 ≤ L := by omega
  obtain ⟨hlc,hrc,hle,hre⟩ := extremeSeed_membership b hb
  have hstrict (u : ℝ) (hu : u∈closure S) :=
    And.intro (secondStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm hL' i hlc hre hc hu)
      (secondStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm hL' i hrc hle hc hu)
  have hor := (firstHigherArcLift_endpoints_extreme_roots b α τ hb hτ hM hc.initial i).2
  have hsign : (f q < 0 ∧ 0 < f z) ∧ (g q < 0 ∧ 0 < g z) := by
    have hq' := hstrict q hq
    have hz' := hstrict z hz
    by_cases hi : i.2=true
    · simp only [f,g,secondOrientedLower,secondOrientedUpper,if_pos hi]
      rw [if_pos hi] at hor
      exact ⟨⟨hq'.1.2.trans_eq hor.1,hor.2.symm.trans_lt hz'.1.1⟩,
        ⟨hq'.2.2.trans_eq hor.1,hor.2.symm.trans_lt hz'.2.1⟩⟩
    · simp only [f,g,secondOrientedLower,secondOrientedUpper,if_neg hi]
      rw [if_neg hi] at hor
      exact ⟨⟨neg_neg_of_pos (hor.1.symm.trans_lt hq'.2.1),neg_pos.mpr (hz'.2.2.trans_eq hor.2)⟩,
        ⟨neg_neg_of_pos (hor.1.symm.trans_lt hq'.1.1),neg_pos.mpr (hz'.1.2.trans_eq hor.2)⟩⟩
  have hf0 : Continuous (firstStripLowerDiff b α a id (fun _ => τ) m) :=
    firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ m
  have hg0 : Continuous (firstStripUpperDiff b α a id (fun _ => τ) m) :=
    firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ m
  have hf : Continuous f := by unfold f secondOrientedLower; split <;> first | exact hf0 | exact hg0.neg
  have hg : Continuous g := by unfold g secondOrientedUpper; split <;> first | exact hg0 | exact hf0.neg
  obtain ⟨hfS,hgS⟩ := secondBracket_mono b α τ hb hτ hM hm hL i hc
  rw [show firstHigherArcLift b p M i=S by rfl,hS] at hfS hgS
  obtain ⟨l,r,hl,hr,hlzero,hrzero,hiff⟩ := orientedBracket_roots hqz hf hg hfS hgS
    hsign.1.1 hsign.1.2 hsign.2.1 hsign.2.2
  have hraw : secondRawHigherArcLift b p M m i=Icc l r := by
    ext u
    constructor
    · rintro ⟨hu,hu'⟩
      have hsign' := (secondOverlap_projection_iff_extreme_signs b α τ hb hτ hM hm i hc hu).mp hu'
      apply (hiff u (hS ▸ hu)).mp
      by_cases hi : i.2=true
      · simpa only [f,g,secondOrientedLower,secondOrientedUpper,if_pos hi] using hsign'
      · simp only [f,g,secondOrientedLower,secondOrientedUpper,if_neg hi,neg_nonpos,neg_nonneg]
        exact hsign'.symm
    · intro hu
      have hu' : u∈Ioo q z := ⟨hl.1.trans_le hu.1,hu.2.trans_lt hr.2⟩
      have huS : u∈S := hS.symm ▸ hu'
      refine ⟨huS,(secondOverlap_projection_iff_extreme_signs b α τ hb hτ hM hm i hc huS).mpr ?_⟩
      have hsign' := (hiff u hu').mpr hu
      by_cases hi : i.2=true
      · simpa only [f,g,secondOrientedLower,secondOrientedUpper,if_pos hi] using hsign'
      · simp only [f,g,secondOrientedLower,secondOrientedUpper,if_neg hi,neg_nonpos,neg_nonneg] at hsign'
        exact hsign'.symm
  have hG : secondHigherArcLift b p M m i=Ioo l r := by
    rw [secondHigherArcLift_eq_interior,hraw,interior_Icc]
  obtain ⟨θ,hθ,hθi⟩ := secondHigherCritical_meets_first_component b α τ hb hτ hM hm hc.initial i hc
  obtain ⟨u,hu,rfl⟩ := hθi
  have hu2 : u∈secondHigherArcLift b p M m i :=
    ⟨⟨hu,secondHigherCritical_subset_first b p M m hθ⟩,hθ⟩
  have hu2' : u∈Ioo l r := hG ▸ hu2
  have hlS : l∈S := hS.symm ▸ hl
  have hrS : r∈S := hS.symm ▸ hr
  exact ⟨l,r,hlS,hrS,hu2'.1.trans hu2'.2,hraw,hG,hlzero,hrzero⟩

#print axioms secondOverlap_projection_iff_graph_zero
#print axioms secondOverlap_projection_iff_extreme_signs
#print axioms secondHigherArcLift_geometry

end
end AutonomousStrange.BaseProjective
