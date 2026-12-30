import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthSplitInterior

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- Every actual fourth graph difference lies strictly between the
shorter third extremes on the closed third lift. -/
theorem fourthStrip_diff_strictly_inside_short_extremes (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (i : InitialArcLabel)
    {u : ℝ} {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let g := firstStripGraphDifference α a id (fun _ => τ) x y q u
    FourthOverlapOrbitControl b p M m n q L H Q → u∈closure (thirdHigherArcLift b p M m n i) →
    firstStripLowerDiff b α a id (fun _ => τ) n u < g ∧
      g < firstStripUpperDiff b α a id (fun _ => τ) n u := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hu
  have hn₀ : 0 < n := by omega
  have hx' := fourthForwardSplit_mem_interior_on_parentClosure b α τ hb hn₀ hq i hx hc hu
  have hy' := (fourthStrip_splitFibers_mem_on_closure b p (by linarith) hc i hu hx hy).2
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ hn₀ hq.le u x y
  unfold firstStripGraphDifference
  rw [hF,hB]
  exact strip_difference_strict_of_forward_interior b α τ a (by linarith)
    (thirdCurves_small_on_parentClosure b α τ hb hτ hM hm hn i hc.earlier
      (closure_mono inter_subset_left hu)) hx' hy'

def fourthRawHigherArcLift (b : ℝ) (p : Parameter) (M m n q : ℕ) (i : InitialArcLabel) : Set ℝ :=
  thirdHigherArcLift b p M m n i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' (Prod.fst '' fourthOverlap b p M m n q)

def fourthHigherArcLift (b : ℝ) (p : Parameter) (M m n q : ℕ) (i : InitialArcLabel) : Set ℝ :=
  thirdHigherArcLift b p M m n i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' fourthHigherCritical b p M m n q

theorem fourthHigherArcLift_eq_interior (b : ℝ) (p : Parameter) (M m n q : ℕ) (i : InitialArcLabel) :
    fourthHigherArcLift b p M m n q i=interior (fourthRawHigherArcLift b p M m n q i) := by
  have hq : IsOpenMap ((↑) : ℝ→UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  have ho : IsOpen (thirdHigherArcLift b p M m n i) :=
    by rw [thirdHigherArcLift_eq_interior]; exact isOpen_interior
  unfold fourthHigherArcLift fourthRawHigherArcLift fourthHigherCritical
  rw [hq.preimage_interior_eq_interior_preimage (AddCircle.continuous_mk' 1),interior_inter,ho.interior_eq]

private theorem fourthBracket_mono (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := thirdHigherArcLift b p M m n i
    FourthOverlapOrbitControl b p M m n q L H Q →
    StrictMonoOn (secondOrientedLower b α a τ q i) S ∧
    StrictMonoOn (secondOrientedUpper b α a τ q i) S := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := thirdHigherArcLift b p M m n i
  intro hc
  obtain ⟨hlc,hrc,hle,hre⟩ := extremeSeed_membership b hb
  have hm1 := fourthStrip_difference_oriented_expand b α τ hb hτ hM hm hn hq hL hH hQ i hlc hre hc
  have hm2 := fourthStrip_difference_oriented_expand b α τ hb hτ hM hm hn hq hL hH hQ i hrc hle hc
  have hp (x y : ℝ) (hxy : x < y) : 0 < Real.pi/4*(y-x) :=
    mul_pos (by positivity) (sub_pos.mpr hxy)
  have h₁ : StrictMonoOn (fun u => orientedStripDifference i (firstStripLowerDiff b α a id (fun _ => τ) q u)) S :=
    fun x hx y hy hxy => sub_pos.mp ((hp x y hxy).trans_le (hm1 x hx y hy hxy.le))
  have h₂ : StrictMonoOn (fun u => orientedStripDifference i (firstStripUpperDiff b α a id (fun _ => τ) q u)) S :=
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

/-- The actual fourth base region has a single nonempty interval
inside each parent. Its endpoints are the indicated extreme roots,
strictly in the parent interior. -/
theorem fourthHigherArcLift_geometry (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := thirdHigherArcLift b p M m n i
    FourthOverlapOrbitControl b p M m n q L H Q →
    ∃ l r, l∈S ∧ r∈S ∧ l < r ∧
      fourthRawHigherArcLift b p M m n q i=Icc l r ∧ fourthHigherArcLift b p M m n q i=Ioo l r ∧
      secondOrientedUpper b α a τ q i l=0 ∧ secondOrientedLower b α a τ q i r=0 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := thirdHigherArcLift b p M m n i
  let f := secondOrientedLower b α a τ q i
  let g := secondOrientedUpper b α a τ q i
  intro hc
  have hH' : 80*(m+2) ≤ H+1 := by omega
  obtain ⟨s₀,t₀,_,_,hqz,_,hS,hleft,hright⟩ := thirdHigherArcLift_geometry b α τ hb hτ
    hM hm hn hL hH' i hc.earlier
  change S=Ioo s₀ t₀ at hS
  have hSc : closure S=Icc s₀ t₀ := by rw [hS,closure_Ioo (ne_of_lt hqz)]
  have hs₀ : s₀∈closure S := by rw [hSc]; exact left_mem_Icc.mpr hqz.le
  have hz : t₀∈closure S := by rw [hSc]; exact right_mem_Icc.mpr hqz.le
  obtain ⟨hlc,hrc,hle,hre⟩ := extremeSeed_membership b hb
  have hstrict (u : ℝ) (hu : u∈closure S) :=
    And.intro (fourthStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm hn hq i hlc hre hc hu)
      (fourthStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm hn hq i hrc hle hc hu)
  have hor : if i.2=true then
      firstStripUpperDiff b α a id (fun _ => τ) n s₀=0 ∧
      firstStripLowerDiff b α a id (fun _ => τ) n t₀=0
    else firstStripLowerDiff b α a id (fun _ => τ) n s₀=0 ∧
      firstStripUpperDiff b α a id (fun _ => τ) n t₀=0 := by
    by_cases hi : i.2=true
    · simpa only [if_pos hi,secondOrientedUpper,secondOrientedLower] using And.intro hleft hright
    · simpa only [if_neg hi,secondOrientedUpper,secondOrientedLower,neg_eq_zero] using
        And.intro hleft hright
  have hsign : (f s₀ < 0 ∧ 0 < f t₀) ∧ (g s₀ < 0 ∧ 0 < g t₀) := by
    have hq' := hstrict s₀ hs₀
    have hz' := hstrict t₀ hz
    by_cases hi : i.2=true
    · simp only [f,g,secondOrientedLower,secondOrientedUpper,if_pos hi]
      rw [if_pos hi] at hor
      exact ⟨⟨hq'.1.2.trans_eq hor.1,hor.2.symm.trans_lt hz'.1.1⟩,
        ⟨hq'.2.2.trans_eq hor.1,hor.2.symm.trans_lt hz'.2.1⟩⟩
    · simp only [f,g,secondOrientedLower,secondOrientedUpper,if_neg hi]
      rw [if_neg hi] at hor
      exact ⟨⟨neg_neg_of_pos (hor.1.symm.trans_lt hq'.2.1),neg_pos.mpr (hz'.2.2.trans_eq hor.2)⟩,
        ⟨neg_neg_of_pos (hor.1.symm.trans_lt hq'.1.1),neg_pos.mpr (hz'.1.2.trans_eq hor.2)⟩⟩
  have hf0 : Continuous (firstStripLowerDiff b α a id (fun _ => τ) q) :=
    firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ q
  have hg0 : Continuous (firstStripUpperDiff b α a id (fun _ => τ) q) :=
    firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ q
  have hf : Continuous f := by unfold f secondOrientedLower; split <;> first | exact hf0 | exact hg0.neg
  have hg : Continuous g := by unfold g secondOrientedUpper; split <;> first | exact hg0 | exact hf0.neg
  obtain ⟨hfS,hgS⟩ := fourthBracket_mono b α τ hb hτ hM hm hn hq hL hH hQ i hc
  rw [show thirdHigherArcLift b p M m n i=S by rfl,hS] at hfS hgS
  obtain ⟨l,r,hl,hr,hlzero,hrzero,hiff⟩ := orientedBracket_roots hqz hf hg hfS hgS
    hsign.1.1 hsign.1.2 hsign.2.1 hsign.2.2
  have hproj (u : ℝ) (hu : u∈S) :
      ((u:UnitAddCircle)∈Prod.fst '' fourthOverlap b p M m n q ↔
        firstStripLowerDiff b α a id (fun _ => τ) q u ≤ 0 ∧
        0 ≤ firstStripUpperDiff b α a id (fun _ => τ) q u) :=
    criticalOverlap_projection_iff_extreme_signs b α τ a hb _ (by omega) hu.2
      (fun x hx y hy => fourthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq i
        hx hy hc (subset_closure hu))
  have hraw : fourthRawHigherArcLift b p M m n q i=Icc l r := by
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
      have hu' : u∈Ioo s₀ t₀ := ⟨hl.1.trans_le hu.1,hu.2.trans_lt hr.2⟩
      have huS : u∈S := hS.symm ▸ hu'
      refine ⟨huS,(hproj u huS).mpr ?_⟩
      have hsign' := (hiff u hu').mpr hu
      by_cases hi : i.2=true
      · simpa only [f,g,secondOrientedLower,secondOrientedUpper,if_pos hi] using hsign'
      · simp only [f,g,secondOrientedLower,secondOrientedUpper,if_neg hi,neg_nonpos,neg_nonneg] at hsign'
        exact hsign'.symm
  have hG : fourthHigherArcLift b p M m n q i=Ioo l r := by
    rw [fourthHigherArcLift_eq_interior,hraw,interior_Icc]
  obtain ⟨θ,hθ,hθS,hθi⟩ := fourthHigherCritical_meets_third_component b α τ hb hτ
    hM hm hn hq hL hH' i hc
  obtain ⟨u,hu,rfl⟩ := hθi
  have hu₂ := thirdHigherCritical_subset_second b p M m n hθS
  have hu₁ := secondHigherCritical_subset_first b p M m hu₂
  have hu4 : u∈fourthHigherArcLift b p M m n q i := ⟨⟨⟨⟨hu,hu₁⟩,hu₂⟩,hθS⟩,hθ⟩
  have hu4' : u∈Ioo l r := hG ▸ hu4
  have hlS : l∈S := hS.symm ▸ hl
  have hrS : r∈S := hS.symm ▸ hr
  exact ⟨l,r,hlS,hrS,hu4'.1.trans hu4'.2,hraw,hG,hlzero,hrzero⟩

#print axioms fourthStrip_diff_strictly_inside_short_extremes
#print axioms fourthHigherArcLift_eq_interior
#print axioms fourthHigherArcLift_geometry

end
end AutonomousStrange.BaseProjective
