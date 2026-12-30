import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdOverlapExtremes
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdBaseWidth

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- A raw overlap is exactly a zero of two seed graphs, whenever
the graphs lie in a common small-angle chart. -/
theorem criticalOverlap_projection_iff_graph_zero (b α τ : ℝ) (a : Pos)
    (J : Set UnitAddCircle) {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : (u:UnitAddCircle)∈J)
    (hsmall : ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y m u) 0 < 1/4) :
    ((u:UnitAddCircle)∈Prod.fst '' criticalOverlap b (α,a,τ) J m ↔
      ∃ x∈firstContracting b, ∃ y∈firstExpanding b,
        firstStripGraphDifference α a id (fun _ => τ) x y m u=0) := by
  let p : Parameter := (α,a,τ)
  let θ := (u:UnitAddCircle)
  constructor
  · exact overlap_graph_zero_of_projection b α τ a J hm
  · rintro ⟨x,hx,y,hy,hzero⟩
    let f := firstForwardStripCurve α a id (fun _ => τ) x m u
    let g := firstBackwardStripCurve α a id (fun _ => τ) y m u
    obtain ⟨hf,hg⟩ := hsmall x hx y hy
    have hLift : smallAngleLift f=smallAngleLift g := sub_eq_zero.mp hzero
    have he : f=g := by
      have h := congrArg ((↑) : ℝ→UnitAddCircle) hLift
      rw [(smallAngleLift_exact hf le_rfl).1,(smallAngleLift_exact hg le_rfl).1] at h
      exact h
    obtain ⟨hF,hB⟩ := criticalStripCurves_in_strip b α τ a J hm hu hx hy
    let w : Torus := (θ+(α:UnitAddCircle),f)
    have hw : w∈criticalForwardStrip b p J m ∩ criticalBackwardStrip b p J m := by
      refine ⟨hF,?_⟩
      change (θ+(α:UnitAddCircle),f)∈criticalBackwardStrip b p J m
      rw [he]
      exact hB
    rw [criticalStrips_inter_eq_image_overlap b p J hm] at hw
    obtain ⟨z,hz,hz'⟩ := hw
    exact ⟨z,hz,add_right_cancel (congrArg Prod.fst hz')⟩

/-- The exact zero test reduces to the two fixed extremal seed
pairs, since the product of the two seed arcs is connected. -/
theorem criticalOverlap_projection_iff_extreme_signs (b α τ : ℝ) (a : Pos) (hb : 24 ≤ b)
    (J : Set UnitAddCircle) {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : (u:UnitAddCircle)∈J)
    (hsmall : ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y m u) 0 < 1/4) :
    ((u:UnitAddCircle)∈Prod.fst '' criticalOverlap b (α,a,τ) J m ↔
      firstStripLowerDiff b α a id (fun _ => τ) m u ≤ 0 ∧
      0 ≤ firstStripUpperDiff b α a id (fun _ => τ) m u) := by
  let lc := halfAngleCut b⁻¹
  let rc := 1-lc
  let re := halfAngleCut ((b⁻¹)^3)
  let le := -re
  let g (xy : UnitAddCircle×UnitAddCircle) :=
    firstStripGraphDifference α a id (fun _ => τ) xy.1 xy.2 m u
  have hiff := criticalOverlap_projection_iff_graph_zero b α τ a J hm hu hsmall
  change _ ↔ g (↑lc,↑re) ≤ 0 ∧ 0 ≤ g (↑rc,↑le)
  rw [hiff]
  constructor
  · rintro ⟨x,hx,y,hy,hz⟩
    have hh := strip_difference_between_extremes b α τ a (by linarith) hsmall hx hy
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

def thirdRawHigherArcLift (b : ℝ) (p : Parameter) (M m n : ℕ) (i : InitialArcLabel) : Set ℝ :=
  secondHigherArcLift b p M m i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' (Prod.fst '' thirdOverlap b p M m n)

def thirdHigherArcLift (b : ℝ) (p : Parameter) (M m n : ℕ) (i : InitialArcLabel) : Set ℝ :=
  secondHigherArcLift b p M m i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' thirdHigherCritical b p M m n

theorem thirdHigherArcLift_eq_interior (b : ℝ) (p : Parameter) (M m n : ℕ) (i : InitialArcLabel) :
    thirdHigherArcLift b p M m n i=interior (thirdRawHigherArcLift b p M m n i) := by
  have hq : IsOpenMap ((↑) : ℝ→UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  have ho : IsOpen (secondHigherArcLift b p M m i) :=
    by rw [secondHigherArcLift_eq_interior]; exact isOpen_interior
  unfold thirdHigherArcLift thirdRawHigherArcLift thirdHigherCritical
  rw [hq.preimage_interior_eq_interior_preimage (AddCircle.continuous_mk' 1),interior_inter,ho.interior_eq]

private theorem thirdBracket_mono (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := secondHigherArcLift b p M m i
    ThirdOverlapOrbitControl b p M m n L H →
    StrictMonoOn (secondOrientedLower b α a τ n i) S ∧
    StrictMonoOn (secondOrientedUpper b α a τ n i) S := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := secondHigherArcLift b p M m i
  intro hc
  obtain ⟨hlc,hrc,hle,hre⟩ := extremeSeed_membership b hb
  have hm1 := thirdStrip_difference_oriented_expand b α τ hb hτ hM hm hn hL hH i hlc hre hc
  have hm2 := thirdStrip_difference_oriented_expand b α τ hb hτ hM hm hn hL hH i hrc hle hc
  have hp (x y : ℝ) (hxy : x < y) : 0 < Real.pi/4*(y-x) :=
    mul_pos (by positivity) (sub_pos.mpr hxy)
  have h₁ : StrictMonoOn (fun u => orientedStripDifference i (firstStripLowerDiff b α a id (fun _ => τ) n u)) S :=
    fun x hx y hy hxy => sub_pos.mp ((hp x y hxy).trans_le (hm1 x hx y hy hxy.le))
  have h₂ : StrictMonoOn (fun u => orientedStripDifference i (firstStripUpperDiff b α a id (fun _ => τ) n u)) S :=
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

/-- The actual third base region has a single nonempty interval
inside each parent. Its endpoints are the indicated extreme roots,
strictly in the parent interior. -/
theorem thirdHigherArcLift_geometry (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := secondHigherArcLift b p M m i
    ThirdOverlapOrbitControl b p M m n L H →
    ∃ l r, l∈S ∧ r∈S ∧ l < r ∧
      thirdRawHigherArcLift b p M m n i=Icc l r ∧ thirdHigherArcLift b p M m n i=Ioo l r ∧
      secondOrientedUpper b α a τ n i l=0 ∧ secondOrientedLower b α a τ n i r=0 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := secondHigherArcLift b p M m i
  let f := secondOrientedLower b α a τ n i
  let g := secondOrientedUpper b α a τ n i
  intro hc
  have hL' : 7*(M+2) ≤ L := by omega
  have hH' : 2*m+2*M+2 ≤ H := by omega
  obtain ⟨q,z,_,_,hqz,_,hS,hleft,hright⟩ := secondHigherArcLift_geometry b α τ hb hτ
    hM hm hL' i hc.earlier
  change S=Ioo q z at hS
  have hSc : closure S=Icc q z := by rw [hS,closure_Ioo (ne_of_lt hqz)]
  have hq : q∈closure S := by rw [hSc]; exact left_mem_Icc.mpr hqz.le
  have hz : z∈closure S := by rw [hSc]; exact right_mem_Icc.mpr hqz.le
  obtain ⟨hlc,hrc,hle,hre⟩ := extremeSeed_membership b hb
  have hstrict (u : ℝ) (hu : u∈closure S) :=
    And.intro (thirdStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm hn hL' hH' i hlc hre hc hu)
      (thirdStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm hn hL' hH' i hrc hle hc hu)
  have hor : if i.2=true then
      firstStripUpperDiff b α a id (fun _ => τ) m q=0 ∧
      firstStripLowerDiff b α a id (fun _ => τ) m z=0
    else firstStripLowerDiff b α a id (fun _ => τ) m q=0 ∧
      firstStripUpperDiff b α a id (fun _ => τ) m z=0 := by
    by_cases hi : i.2=true
    · simpa only [if_pos hi,secondOrientedUpper,secondOrientedLower] using And.intro hleft hright
    · simpa only [if_neg hi,secondOrientedUpper,secondOrientedLower,neg_eq_zero] using
        And.intro hleft hright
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
  have hf0 : Continuous (firstStripLowerDiff b α a id (fun _ => τ) n) :=
    firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ n
  have hg0 : Continuous (firstStripUpperDiff b α a id (fun _ => τ) n) :=
    firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ n
  have hf : Continuous f := by unfold f secondOrientedLower; split <;> first | exact hf0 | exact hg0.neg
  have hg : Continuous g := by unfold g secondOrientedUpper; split <;> first | exact hg0 | exact hf0.neg
  obtain ⟨hfS,hgS⟩ := thirdBracket_mono b α τ hb hτ hM hm hn hL hH i hc
  rw [show secondHigherArcLift b p M m i=S by rfl,hS] at hfS hgS
  obtain ⟨l,r,hl,hr,hlzero,hrzero,hiff⟩ := orientedBracket_roots hqz hf hg hfS hgS
    hsign.1.1 hsign.1.2 hsign.2.1 hsign.2.2
  have hproj (u : ℝ) (hu : u∈S) :
      ((u:UnitAddCircle)∈Prod.fst '' thirdOverlap b p M m n ↔
        firstStripLowerDiff b α a id (fun _ => τ) n u ≤ 0 ∧
        0 ≤ firstStripUpperDiff b α a id (fun _ => τ) n u) :=
    criticalOverlap_projection_iff_extreme_signs b α τ a hb _ (by omega) hu.2
      (thirdCurves_small_on_parentClosure b α τ hb hτ hM hm hn i hc (subset_closure hu))
  have hraw : thirdRawHigherArcLift b p M m n i=Icc l r := by
    ext u
    constructor
    · rintro ⟨hu,hu'⟩
      have hsign' := (hproj u hu).mp hu'
      apply (hiff u (hS ▸ hu)).mp
      by_cases hi : i.2=true
      · simpa only [f,g,secondOrientedLower,secondOrientedUpper,if_pos hi] using hsign'
      · simp only [f,g,secondOrientedLower,secondOrientedUpper,if_neg hi,neg_nonpos,neg_nonneg]
        exact hsign'.symm
    · intro hu
      have hu' : u∈Ioo q z := ⟨hl.1.trans_le hu.1,hu.2.trans_lt hr.2⟩
      have huS : u∈S := hS.symm ▸ hu'
      refine ⟨huS,(hproj u huS).mpr ?_⟩
      have hsign' := (hiff u hu').mpr hu
      by_cases hi : i.2=true
      · simpa only [f,g,secondOrientedLower,secondOrientedUpper,if_pos hi] using hsign'
      · simp only [f,g,secondOrientedLower,secondOrientedUpper,if_neg hi,neg_nonpos,neg_nonneg] at hsign'
        exact hsign'.symm
  have hG : thirdHigherArcLift b p M m n i=Ioo l r := by
    rw [thirdHigherArcLift_eq_interior,hraw,interior_Icc]
  obtain ⟨θ,hθ,hθS,hθi⟩ := thirdHigherCritical_meets_second_component b α τ hb hτ hM hm hn hL' i hc
  obtain ⟨u,hu,rfl⟩ := hθi
  have hu3 : u∈thirdHigherArcLift b p M m n i :=
    ⟨⟨⟨hu,secondHigherCritical_subset_first b p M m hθS⟩,hθS⟩,hθ⟩
  have hu3' : u∈Ioo l r := hG ▸ hu3
  have hlS : l∈S := hS.symm ▸ hl
  have hrS : r∈S := hS.symm ▸ hr
  exact ⟨l,r,hlS,hrS,hu3'.1.trans hu3'.2,hraw,hG,hlzero,hrzero⟩

/-- All four literal third components have the interval and exact
endpoint-root description on one concrete open set of positive measure. -/
theorem concrete_thirdHigher_intervals (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (V : Set ℝ), M < m ∧ m < n ∧ IsOpen V ∧
        0 < MeasureTheory.volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let a := scaleAnisotropy b (by linarith)
          let p : Parameter := (α,a,τ)
          ∀ i : InitialArcLabel,
            let S := secondHigherArcLift b p M m i
            ∃ l r, l∈S ∧ r∈S ∧ l < r ∧
              thirdRawHigherArcLift b p M m n i=Icc l r ∧ thirdHigherArcLift b p M m n i=Ioo l r ∧
              secondOrientedUpper b α a τ n i l=0 ∧ secondOrientedLower b α a τ n i r=0 := by
  obtain ⟨B,hB,h⟩ := concrete_thirdStrips_width σ hσ M L K₁ K₂ hM hL hK₁ hK₂
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,V,hm,hn,hH,hVo,hV,hsub,hgeo⟩ := h b hb α hα
  refine ⟨hb',m,n,V,hm,hn,hVo,hV,hsub,?_⟩
  intro τ hτ
  dsimp only
  intro i
  exact thirdHigherArcLift_geometry b α τ hb' (Ioo_subset_Icc_self (hsub hτ))
    hM hm hn hL hH i (hgeo τ hτ).1

#print axioms criticalOverlap_projection_iff_graph_zero
#print axioms criticalOverlap_projection_iff_extreme_signs
#print axioms thirdHigherArcLift_eq_interior
#print axioms thirdHigherArcLift_geometry
#print axioms concrete_thirdHigher_intervals

end
end AutonomousStrange.BaseProjective
