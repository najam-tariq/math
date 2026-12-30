import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdOverlapIntervals

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- A reusable interval step in the actual seed overlap: the
oriented extreme roots describe the whole raw projection inside
the parent, and taking its interior gives the next literal lift. -/
theorem criticalOverlap_interval_of_extremes (b α τ : ℝ) (a : Pos) (hb : 24 ≤ b)
    (J : Set UnitAddCircle) {n : ℕ} (hn : 0 < n) (i : InitialArcLabel)
    {l r : ℝ} (hlr : l < r)
    (hJ : ∀ u∈Ioo l r, (u:UnitAddCircle)∈J)
    (hchart : ∀ u∈Ioo l r, ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x n u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y n u) 0 < 1/4)
    (hfS : StrictMonoOn (secondOrientedLower b α a τ n i) (Ioo l r))
    (hgS : StrictMonoOn (secondOrientedUpper b α a τ n i) (Ioo l r))
    (hfl : secondOrientedLower b α a τ n i l < 0) (hfr : 0 < secondOrientedLower b α a τ n i r)
    (hgl : secondOrientedUpper b α a τ n i l < 0) (hgr : 0 < secondOrientedUpper b α a τ n i r) :
    let raw := Ioo l r ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' (Prod.fst '' criticalOverlap b (α,a,τ) J n)
    let child := Ioo l r ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' interior (Prod.fst '' criticalOverlap b (α,a,τ) J n)
    child.Nonempty →
    ∃ s t, s∈Ioo l r ∧ t∈Ioo l r ∧ s < t ∧ raw=Icc s t ∧ child=Ioo s t ∧
      secondOrientedUpper b α a τ n i s=0 ∧ secondOrientedLower b α a τ n i t=0 := by
  dsimp only
  let p : Parameter := (α,a,τ)
  let P := Prod.fst '' criticalOverlap b p J n
  let raw := Ioo l r ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' P
  let child := Ioo l r ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' interior P
  let f := secondOrientedLower b α a τ n i
  let g := secondOrientedUpper b α a τ n i
  intro hcross
  have hf0 : Continuous (firstStripLowerDiff b α a id (fun _ => τ) n) :=
    firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ n
  have hg0 : Continuous (firstStripUpperDiff b α a id (fun _ => τ) n) :=
    firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ n
  have hf : Continuous f := by unfold f secondOrientedLower; split <;> first | exact hf0 | exact hg0.neg
  have hg : Continuous g := by unfold g secondOrientedUpper; split <;> first | exact hg0 | exact hf0.neg
  obtain ⟨s,t,hs,ht,hgs,hft,hiff⟩ := orientedBracket_roots hlr hf hg hfS hgS hfl hfr hgl hgr
  have hproj (u : ℝ) (hu : u∈Ioo l r) :
      (u:UnitAddCircle)∈P ↔ f u ≤ 0 ∧ 0 ≤ g u := by
    have hh := criticalOverlap_projection_iff_extreme_signs b α τ a hb J hn (hJ u hu) (hchart u hu)
    by_cases hi : i.2=true
    · simpa only [f,g,secondOrientedLower,secondOrientedUpper,if_pos hi] using hh
    · simpa only [f,g,secondOrientedLower,secondOrientedUpper,if_neg hi,neg_nonpos,neg_nonneg,and_comm] using hh
  have hraw : raw=Icc s t := by
    ext u
    constructor
    · rintro ⟨hu,hu'⟩
      exact (hiff u hu).mp ((hproj u hu).mp hu')
    · intro hu
      have hu' : u∈Ioo l r := ⟨hs.1.trans_le hu.1,hu.2.trans_lt ht.2⟩
      exact ⟨hu',(hproj u hu').mpr ((hiff u hu').mpr hu)⟩
  have hchild : child=Ioo s t := by
    have hq : IsOpenMap ((↑) : ℝ→UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
    have h : child=interior raw := by
      unfold child raw
      rw [hq.preimage_interior_eq_interior_preimage (AddCircle.continuous_mk' 1),interior_inter,
        isOpen_Ioo.interior_eq]
    rw [h,hraw,interior_Icc]
  obtain ⟨u,hu⟩ := hcross
  have hu' : u∈Ioo s t := hchild ▸ hu
  exact ⟨s,t,hs,ht,hu'.1.trans hu'.2,hraw,hchild,hgs,hft⟩

/-- The split geometry alone supplies the strict signs needed by
the interval step. This packages the transfer from a shorter
moving parent to a longer literal overlap without fixing a level. -/
theorem criticalOverlap_interval_of_parent_strips (b α τ : ℝ) (a : Pos) (hb : 24 ≤ b)
    (J : Set UnitAddCircle) (hopen : IsOpen J) {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (i : InitialArcLabel) {l r : ℝ} (hlr : l < r)
    (hJ : ∀ u∈Ioo l r, (u:UnitAddCircle)∈J)
    (hshort : ∀ u∈Icc l r, ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y m u) 0 < 1/4)
    (hF : ∀ u∈Icc l r, ∀ x∈firstContracting b,
      forwardSplitFiber (α,a,τ) m n (u:UnitAddCircle) x∈interior (firstContracting b))
    (hB : ∀ u∈Icc l r, ∀ y∈firstExpanding b,
      backwardSplitFiber (α,a,τ) m n (u:UnitAddCircle) y∈firstExpanding b)
    (hsign : if i.2=true then
      firstStripUpperDiff b α a id (fun _ => τ) m l=0 ∧ firstStripLowerDiff b α a id (fun _ => τ) m r=0
      else firstStripLowerDiff b α a id (fun _ => τ) m l=0 ∧ firstStripUpperDiff b α a id (fun _ => τ) m r=0)
    (hmono : ∀ x∈firstContracting b, ∀ y∈firstExpanding b, ∀ u∈Ioo l r, ∀ v∈Ioo l r, u < v →
      orientedStripDifference i (firstStripGraphDifference α a id (fun _ => τ) x y n u) <
      orientedStripDifference i (firstStripGraphDifference α a id (fun _ => τ) x y n v)) :
    let raw := Ioo l r ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' (Prod.fst '' criticalOverlap b (α,a,τ) J n)
    let child := Ioo l r ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' interior (Prod.fst '' criticalOverlap b (α,a,τ) J n)
    ∃ s t, s∈Ioo l r ∧ t∈Ioo l r ∧ s < t ∧ raw=Icc s t ∧ child=Ioo s t ∧
      secondOrientedUpper b α a τ n i s=0 ∧ secondOrientedLower b α a τ n i t=0 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 < b := by linarith
  have hn : 0 < n := hm.trans hmn
  let p : Parameter := (α,a,τ)
  let Lo := firstStripLowerDiff b α a id (fun _ => τ) m
  let Hi := firstStripUpperDiff b α a id (fun _ => τ) m
  let f := secondOrientedLower b α a τ n i
  let g := secondOrientedUpper b α a τ n i
  have hsmall (u : ℝ) (hu : u∈Icc l r) (x : UnitAddCircle) (hx : x∈firstContracting b)
      (y : UnitAddCircle) (hy : y∈firstExpanding b) :
      dist (firstForwardStripCurve α a id (fun _ => τ) x n u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y n u) 0 < 1/4 := by
    obtain ⟨hf,hg⟩ := secondStripCurves_factor α a τ hm hmn.le u x y
    rw [hf,hg]
    exact hshort u hu _ (interior_subset (hF u hu x hx)) _ (hB u hu y hy)
  have hbkt (u : ℝ) (hu : u∈Icc l r) (x : UnitAddCircle) (hx : x∈firstContracting b)
      (y : UnitAddCircle) (hy : y∈firstExpanding b) :
      Lo u < firstStripGraphDifference α a id (fun _ => τ) x y n u ∧
        firstStripGraphDifference α a id (fun _ => τ) x y n u < Hi u := by
    obtain ⟨hf,hg⟩ := secondStripCurves_factor α a τ hm hmn.le u x y
    unfold firstStripGraphDifference
    rw [hf,hg]
    exact strip_difference_strict_of_forward_interior b α τ a hb₁ (hshort u hu) (hF u hu x hx) (hB u hu y hy)
  have hy : (0:UnitAddCircle)∈firstExpanding b :=
    interior_subset (firstExpanding_zero_interior b hb₀)
  obtain ⟨u,hu,hθ⟩ := criticalStrip_center_crossing b α τ a hb₁ n hn J hopen l r hlr i Lo Hi hsign hJ
    (fun u hu {x} hx => ⟨(hbkt u hu x hx 0 hy).1.le,(hbkt u hu x hx 0 hy).2.le⟩)
    (fun u hu {x} hx => hsmall u hu x hx 0 hy)
  obtain ⟨hlc,hrc,hle,hre⟩ := extremeSeed_membership b hb
  have hf₀ : StrictMonoOn (fun u => orientedStripDifference i (firstStripLowerDiff b α a id (fun _ => τ) n u))
      (Ioo l r) := fun u hu v hv huv => hmono _ hlc _ hre u hu v hv huv
  have hg₀ : StrictMonoOn (fun u => orientedStripDifference i (firstStripUpperDiff b α a id (fun _ => τ) n u))
      (Ioo l r) := fun u hu v hv huv => hmono _ hrc _ hle u hu v hv huv
  have hfS : StrictMonoOn f (Ioo l r) := by
    by_cases hi : i.2=true
    · intro u hu v hv huv
      simpa only [f,secondOrientedLower,orientedStripDifference,if_pos hi] using (hf₀ hu hv huv)
    · intro u hu v hv huv
      simpa only [f,secondOrientedLower,orientedStripDifference,if_neg hi] using (hg₀ hu hv huv)
  have hgS : StrictMonoOn g (Ioo l r) := by
    by_cases hi : i.2=true
    · intro u hu v hv huv
      simpa only [g,secondOrientedUpper,orientedStripDifference,if_pos hi] using (hg₀ hu hv huv)
    · intro u hu v hv huv
      simpa only [g,secondOrientedUpper,orientedStripDifference,if_neg hi] using (hf₀ hu hv huv)
  have hbLeft (u : ℝ) (hu : u∈Icc l r) : Lo u < firstStripLowerDiff b α a id (fun _ => τ) n u ∧
      firstStripLowerDiff b α a id (fun _ => τ) n u < Hi u := hbkt u hu _ hlc _ hre
  have hbRight (u : ℝ) (hu : u∈Icc l r) : Lo u < firstStripUpperDiff b α a id (fun _ => τ) n u ∧
      firstStripUpperDiff b α a id (fun _ => τ) n u < Hi u := hbkt u hu _ hrc _ hle
  have hflg : (f l < 0 ∧ 0 < f r) ∧ (g l < 0 ∧ 0 < g r) := by
    have hl := left_mem_Icc.mpr hlr.le
    have hr := right_mem_Icc.mpr hlr.le
    by_cases hi : i.2=true
    · simp only [if_pos hi] at hsign
      simp only [f,g,secondOrientedLower,secondOrientedUpper,if_pos hi]
      exact ⟨⟨(hbLeft l hl).2.trans_eq hsign.1,hsign.2.symm.trans_lt (hbLeft r hr).1⟩,
        ⟨(hbRight l hl).2.trans_eq hsign.1,hsign.2.symm.trans_lt (hbRight r hr).1⟩⟩
    · simp only [if_neg hi] at hsign
      simp only [f,g,secondOrientedLower,secondOrientedUpper,if_neg hi]
      exact ⟨⟨neg_neg_of_pos (hsign.1.symm.trans_lt (hbRight l hl).1),
          neg_pos.mpr ((hbRight r hr).2.trans_eq hsign.2)⟩,
        ⟨neg_neg_of_pos (hsign.1.symm.trans_lt (hbLeft l hl).1),
          neg_pos.mpr ((hbLeft r hr).2.trans_eq hsign.2)⟩⟩
  exact criticalOverlap_interval_of_extremes b α τ a hb J hn i hlr hJ
    (fun v hv => hsmall v (Ioo_subset_Icc_self hv)) hfS hgS
    hflg.1.1 hflg.1.2 hflg.2.1 hflg.2.2 ⟨u,hu,hθ⟩

#print axioms criticalOverlap_interval_of_extremes
#print axioms criticalOverlap_interval_of_parent_strips

end
end AutonomousStrange.BaseProjective
