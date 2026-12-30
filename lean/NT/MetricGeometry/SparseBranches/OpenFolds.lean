import NT.MetricGeometry.SparseBranches.ArclengthCompact

open Set
namespace SparseBranching
noncomputable section

/-- Either choice of the sheet gives an isometric section, even at
a subdivision-only level where both choices agree. -/
def arclengthSectionWith (n : ℕ) (b : Bool) (p : Point n) : Point (n+1) :=
  pointAt (pointRaw p).1 (fillSheet n (pointRaw p).2 b)

theorem arclengthFold_sectionWith (n : ℕ) (b : Bool) (p : Point n) :
    arclengthFold n (arclengthSectionWith n b p)=p := by
  rw [arclengthSectionWith,arclengthFold_pointAt,restrict_fillSheet,pointAt_pointRaw]

theorem arclengthSectionWith_isometry (n : ℕ) (b : Bool) :
    Isometry (arclengthSectionWith n b) := by
  apply Isometry.of_dist_eq
  intro p q
  change routeDistance (pointRaw (arclengthSectionWith n b p))
    (pointRaw (arclengthSectionWith n b q))=routeDistance (pointRaw p) (pointRaw q)
  unfold arclengthSectionWith
  rw [← routeDistance_replace (normalized_route _ _) (normalized_route _ _)]
  exact rawLift_distance_eq n b _ _

lemma pointRaw_arclengthFold (n : ℕ) (p : Point (n+1)) :
    pointRaw (arclengthFold n p)=rawFold n (pointRaw p) := by
  apply Prod.ext
  · rfl
  · change realNormalize _ (restrictSheet n (pointRaw p).2)=restrictSheet n (pointRaw p).2
    rw [← restrict_realNormalize,pointRaw_normalized]

lemma arclengthSectionWith_through (n : ℕ) (p : Point (n+1)) :
    ∃ b : Bool, arclengthSectionWith n b (arclengthFold n p)=p := by
  have h (b : Bool) :
      arclengthSectionWith n b (arclengthFold n p)=
        pointAt (pointRaw p).1 (fillSheet n (restrictSheet n (pointRaw p).2) b) := by
    rw [arclengthSectionWith,pointRaw_arclengthFold]
    rfl
  by_cases hn : IsBranchStep n
  · let hs := (branchStep_iff_newBit n).mp hn
    refine ⟨(pointRaw p).2 (newestBit n hs),?_⟩
    rw [h,fillSheet_eq_of_newBit n hs,pointAt_pointRaw]
  · refine ⟨false,?_⟩
    rw [h,fillSheet_eq_of_sameBits n (noBranchStep_sameBits n hn),pointAt_pointRaw]

/-- The fold covers exactly the downstairs ball of the same radius
from every center, including all gluing positions. -/
theorem arclengthFold_image_ball (n : ℕ) (p : Point (n+1)) (r : ℝ) :
    arclengthFold n '' Metric.ball p r = Metric.ball (arclengthFold n p) r := by
  ext q
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (arclengthFold_dist_le n y p).trans_lt hy
  · intro hq
    obtain ⟨b,hb⟩ := arclengthSectionWith_through n p
    refine ⟨arclengthSectionWith n b q,?_,arclengthFold_sectionWith n b q⟩
    change dist (arclengthSectionWith n b q) p<r
    rw [← hb,(arclengthSectionWith_isometry n b).dist_eq]
    exact hq

theorem arclengthFold_open (n : ℕ) : IsOpenMap (arclengthFold n) := by
  intro S hS
  rw [Metric.isOpen_iff] at hS ⊢
  rintro q ⟨p,hp,rfl⟩
  obtain ⟨r,hr,hb⟩ := hS p hp
  exact ⟨r,hr,arclengthFold_image_ball n p r ▸ Set.image_mono hb⟩

#print axioms arclengthFold_image_ball
#print axioms arclengthFold_open

end
end SparseBranching
