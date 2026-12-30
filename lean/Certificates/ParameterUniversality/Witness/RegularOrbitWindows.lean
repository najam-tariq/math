import Witness.OscillatoryWindowSelection

namespace FeigenbaumTangency

open Set Filter Function Metric
open scoped Topology
noncomputable section

private theorem interval_ball_inclusion {x R d : ℝ} (h : R≤d) :
    Ioo (x-R) (x+R) ⊆ ball x d := by
  intro t ht
  rw [mem_ball,Real.dist_eq]
  exact (abs_lt.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩).trans_le h

set_option maxHeartbeats 1800000 in
/-- A short regular orbit segment in the ordering of the hand
construction supplies the three separated windows. The left
reflection of the second window lies below the third, and the
left reflection of the first window lies above it. -/
theorem exists_oscillatory_windows_of_regular_segment
    {F ψ : ℝ→ℝ} {l r x y z : ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F)
    (hψ : ContinuousOn ψ (Icc l r))
    (hψSmooth : ContDiffOn ℝ shapeSmoothOrder ψ (Ioo l r))
    (hInverse : ∀ u∈Icc l r, F (ψ u)=u ∧ 0≤ψ u)
    (hx : 0<x) (hxy : x<y) (hy : y∈Ioo l r) (hz : z∈Ioo l r)
    (hz₁ : -y<z) (hz₂ : z< -x)
    (hψy : ψ y=x) (hFy : F y=z) (hDer : deriv F x≠0) :
    ∃ xLo xHi yLo yHi : ℝ, ∃ Z : Set ℝ, x∈Ioo xLo xHi ∧ y∈Ioo yLo yHi ∧
      OscillatoryBranchWindows F ψ (Icc l r) xLo xHi yLo yHi Z := by
  obtain ⟨dZ,hdZ,hDZ⟩ := isOpen_iff.mp isOpen_Ioo z hz
  let gap := min (x/2) (min ((y-x)/4) (min ((z+y)/4) ((-x-z)/4)))
  have hgap : 0<gap := lt_min (half_pos hx) (lt_min (div_pos (sub_pos.mpr hxy) (by norm_num))
    (lt_min (div_pos (by linarith only [hz₁]) (by norm_num))
      (div_pos (sub_pos.mpr hz₂) (by norm_num))))
  let R := min gap dZ
  have hR : 0<R := lt_min hgap hdZ
  have hRx : R≤x/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hRxy : R≤(y-x)/4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRzy : R≤(z+y)/4 := (min_le_left _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRzx : R≤(-x-z)/4 := (min_le_left _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let Z := Ioo (z-R) (z+R)
  have hzZ : z∈Z := ⟨sub_lt_self _ hR,lt_add_of_pos_right _ hR⟩
  have hZin : Z⊆Ioo l r := (interval_ball_inclusion (min_le_right _ _)).trans hDZ
  have hContD := hF.continuous_deriv (by simp [shapeSmoothOrder])
  have hOpenD : IsOpen {u | deriv F u≠0} := isOpen_ne_fun hContD continuous_const
  obtain ⟨dX,hdX,hDX⟩ := isOpen_iff.mp hOpenD x hDer
  let rx := min R dX
  have hrx : 0<rx := lt_min hR hdX
  have hrxR : rx≤R := min_le_left _ _
  let X := Ioo (x-rx) (x+rx)
  have hxX : x∈X := ⟨sub_lt_self _ hrx,lt_add_of_pos_right _ hrx⟩
  have hψAt : ContinuousAt ψ y := (hψ y (Ioo_subset_Icc_self hy)).continuousAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) Ioo_subset_Icc_self)
  have hNY : ψ ⁻¹' X ∩ F ⁻¹' Z ∩ Ioo l r ∈ 𝓝 y :=
    inter_mem (inter_mem
      (hψAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hψy.symm ▸ hxX)))
      (hF.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hFy.symm ▸ hzZ))))
      (isOpen_Ioo.mem_nhds hy)
  obtain ⟨ε,hε,hεD⟩ := Metric.mem_nhds_iff.mp hNY
  let ry := min R ε
  have hry : 0<ry := lt_min hR hε
  have hryR : ry≤R := min_le_left _ _
  let Y := Ioo (y-ry) (y+ry)
  have hyY : y∈Y := ⟨sub_lt_self _ hry,lt_add_of_pos_right _ hry⟩
  have hYm : Y⊆ψ ⁻¹' X ∩ F ⁻¹' Z ∩ Ioo l r :=
    (interval_ball_inclusion (min_le_right _ _)).trans hεD
  have hXpos : 0≤x-rx := by linarith only [hrxR,hRx,hx]
  have hYpos : 0≤y-ry := by linarith only [hryR,hRx,hx,hxy]
  have hXY : Disjoint (oddSupportContainer X) Y := by
    apply disjoint_left.mpr
    intro u hu huY
    change u∈X ∨ -u∈X at hu
    change y-ry<u ∧ u<y+ry at huY
    rcases hu with h|h
    · change x-rx<u ∧ u<x+rx at h
      linarith only [h.2,huY.1,hrxR,hryR,hRxy,hxy]
    · change x-rx < -u ∧ -u < x+rx at h
      linarith only [h.1,huY.1,hXpos,hYpos]
  have hXYZ : Disjoint (oddSupportContainer X∪oddSupportContainer Y) Z := by
    apply disjoint_left.mpr
    intro u hu huZ
    change z-R<u ∧ u<z+R at huZ
    rcases hu with h|h
    · change u∈X ∨ -u∈X at h
      rcases h with h|h
      · change x-rx<u ∧ u<x+rx at h
        linarith only [h.1,huZ.2,hXpos,hRzx,hz₂,hx]
      · change x-rx < -u ∧ -u < x+rx at h
        linarith only [h.2,huZ.2,hrxR,hRzx,hz₂]
    · change u∈Y ∨ -u∈Y at h
      rcases h with h|h
      · change y-ry<u ∧ u<y+ry at h
        linarith only [h.1,huZ.2,hYpos,hRzx,hz₂,hx]
      · change y-ry < -u ∧ -u < y+ry at h
        linarith only [h.1,huZ.1,hryR,hRzy,hz₁]
  refine ⟨x-rx,x+rx,y-ry,y+ry,Z,hxX,hyY,
    ⟨hF,isOpen_Ioo,hψSmooth.mono hZin,hψ,?_,fun u hu => (hInverse u hu).2,hXpos,hYpos,
      fun u hu => (hYm hu).1.1,fun u hu => Ioo_subset_Icc_self (hYm hu).2,
      fun u hu => (hYm hu).1.2,?_,hXY,hXYZ⟩⟩
  · intro u hu
    rcases hu with h|h
    · exact (hInverse u h).1
    · exact (hInverse u (Ioo_subset_Icc_self (hZin h))).1
  · intro u hu
    exact hDX (interval_ball_inclusion (min_le_right _ _) hu)

#print axioms exists_oscillatory_windows_of_regular_segment

end
end FeigenbaumTangency
