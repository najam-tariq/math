import Witness.SignedTangencyFields
import Mathlib.Analysis.Calculus.BumpFunction.Basic

namespace FeigenbaumTangency

open Set Filter Function Metric
open scoped Topology
noncomputable section

/-- A smooth plateau equal to one on a compact set inside an
open real interval, with closed support still in the interval. -/
theorem exists_interval_plateau {K : Set ℝ} {lo hi : ℝ}
    (hK : IsCompact K) (hNe : K.Nonempty) (hSub : K⊆Ioo lo hi) :
    ∃ ρ : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder ρ ∧ IsCompact (tsupport ρ) ∧
      tsupport ρ⊆Ioo lo hi ∧ (∀ x, ρ x ∈ Icc 0 1) ∧ EqOn ρ 1 K := by
  let c := (lo+hi)/2
  let R := (hi-lo)/2
  obtain ⟨p,hp,hMax⟩ := hK.exists_isMaxOn hNe
    ((continuous_id.dist continuous_const).continuousOn : ContinuousOn (fun x : ℝ => dist x c) K)
  have hR (x : ℝ) (hx : x ∈ Ioo lo hi) : dist x c < R := by
    rw [Real.dist_eq,abs_lt]
    dsimp only [c,R]
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hpR := hR p (hSub hp)
  let rOut := (dist p c+R)/2
  let rIn := (dist p c+rOut)/2
  have hr : dist p c < rOut := by dsimp [rOut]; linarith only [hpR]
  have hr₁ : rOut < R := by dsimp [rOut]; linarith only [hpR]
  have hri : dist p c < rIn := by dsimp [rIn]; linarith only [hr]
  have hriPos : 0 < rIn := dist_nonneg.trans_lt hri
  have hri₁ : rIn < rOut := by dsimp [rIn]; linarith only [hr]
  let ρ : ContDiffBump c := ⟨rIn,rOut,hriPos,hri₁⟩
  refine ⟨ρ,ρ.contDiff,?_,?_,fun x => ⟨ρ.nonneg,ρ.le_one (x:=x)⟩,?_⟩
  · rw [ρ.tsupport_eq]
    exact isCompact_closedBall _ _
  · rw [ρ.tsupport_eq]
    intro x hx
    have hh : dist x c < R := (mem_closedBall.mp hx).trans_lt hr₁
    rw [Real.dist_eq,abs_lt] at hh
    dsimp only [c,R] at hh
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  · intro x hx
    exact ρ.one_of_mem_closedBall (mem_closedBall.mpr ((hMax hx).trans hri.le))

/-- A normal detected by one compactly supported test is detected
by a square with compact support in the same open collar. -/
theorem detected_square_within_window
    (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) {I : Set ℝ} {lo hi : ℝ} {t : ℝ→ℝ}
    (hEq : ∀ f g, EqOn f g I → ell f=ell g)
    (ht : ContDiff ℝ shapeSmoothOrder t) (htCompact : IsCompact (tsupport t))
    (htU : tsupport t⊆Ioo lo hi) (hDetect : ell t≠0) :
    ∃ χ : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder χ ∧ IsCompact (tsupport χ) ∧
      tsupport χ⊆Ioo lo hi ∧ ell (χ^2)≠0 := by
  have htNe : (tsupport t).Nonempty := by
    by_contra h
    have hZero : t=0 := by
      funext x
      exact notMem_support.mp (fun hx => h ⟨x,subset_tsupport t hx⟩)
    exact hDetect (hZero ▸ map_zero ell)
  obtain ⟨ρ,hρ,hρK,hρU,_,h1⟩ := exists_interval_plateau htCompact htNe htU
  let K := tsupport t∪tsupport ρ
  have hK : IsCompact K := htCompact.union hρK
  obtain ⟨χ,hχ,hχK,hχDet⟩ := normal_detects_local_square ell hEq ht hρ hK.isClosed
    subset_union_left subset_union_right h1 hDetect
  exact ⟨χ,hχ,hK.of_isClosed_subset (isClosed_tsupport χ) hχK,
    hχK.trans (union_subset htU hρU),hχDet⟩

/-- The three separated windows at a regular positive orbit
segment. The cutoff and both amplitude bounds will be constructed
from these windows and the detected local normal. -/
structure OscillatoryBranchWindows
    (F ψ : ℝ→ℝ) (I : Set ℝ) (xLo xHi yLo yHi : ℝ) (Z : Set ℝ) : Prop where
  smoothF : ContDiff ℝ shapeSmoothOrder F
  openZ : IsOpen Z
  smoothψ : ContDiffOn ℝ shapeSmoothOrder ψ Z
  continuousψ : ContinuousOn ψ I
  inverse : ∀ y ∈ I∪Z, F (ψ y)=y
  ψ_nonneg : ∀ y ∈ I, 0 ≤ ψ y
  x_positive : 0 ≤ xLo
  y_positive : 0 ≤ yLo
  pullback : MapsTo ψ (Ioo yLo yHi) (Ioo xLo xHi)
  detect_inside : Ioo yLo yHi⊆I
  onward : MapsTo F (Ioo yLo yHi) Z
  nonsingular : ∀ x ∈ Ioo xLo xHi, deriv F x≠0
  separateXY : Disjoint (oddSupportContainer (Ioo xLo xHi)) (Ioo yLo yHi)
  separateZ : Disjoint (oddSupportContainer (Ioo xLo xHi)∪oddSupportContainer (Ioo yLo yHi)) Z

private theorem oddSupportContainer_mono {X Y : Set ℝ} (h : X⊆Y) :
    oddSupportContainer X⊆oddSupportContainer Y :=
  union_subset_union h (preimage_mono h)

set_option maxHeartbeats 1900000 in
/-- Build the actual compact bumps and the uniform bounds assumed
by the oscillatory field construction. No bounds on their high
frequency derivatives are needed for positivity. -/
theorem OscillatoryBranchWindows.build_collars
    {F ψ : ℝ→ℝ} {I Z : Set ℝ} {xLo xHi yLo yHi : ℝ}
    (W : OscillatoryBranchWindows F ψ I xLo xHi yLo yHi Z) (hI : IsCompact I)
    (hne : I.Nonempty) (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ)
    (hEq : ∀ f g, EqOn f g I → ell f=ell g)
    {t : ℝ→ℝ} (ht : ContDiff ℝ shapeSmoothOrder t) (htCompact : IsCompact (tsupport t))
    (htU : tsupport t⊆Ioo yLo yHi) (hDetect : ell t≠0) :
    ∃ ρ χ : ℝ→ℝ, ∃ m M C : ℝ, OscillatoryCollars F ψ ρ χ I Z m M C ∧ ell (χ^2)≠0 := by
  obtain ⟨χ,hχ,hχK,hχU,hχdet⟩ := detected_square_within_window ell hEq ht htCompact htU hDetect
  have hχNe : (tsupport χ).Nonempty := by
    by_contra h
    have hZero : χ=0 := by
      funext x
      exact notMem_support.mp (fun hx => h ⟨x,subset_tsupport χ hx⟩)
    exact hχdet (by rw [hZero,zero_pow (by norm_num : (2:ℕ)≠0),map_zero])
  have hK := hχK.image_of_continuousOn (W.continuousψ.mono (hχU.trans W.detect_inside))
  obtain ⟨ρ,hρ,hρK,hρU,hρ01,hPlateau⟩ :=
    exists_interval_plateau hK (hχNe.image ψ) ((image_mono hχU).trans W.pullback.image_subset)
  have hρNe : (tsupport ρ).Nonempty := by
    obtain ⟨x,hx⟩ := hχNe
    have hh : ρ (ψ x)=1 := hPlateau (mem_image_of_mem ψ hx)
    exact ⟨ψ x,subset_tsupport ρ (by change ρ (ψ x)≠0; rw [hh]; norm_num)⟩
  have hDer := W.smoothF.continuous_deriv (by simp [shapeSmoothOrder])
  obtain ⟨p,hp,hMin⟩ := hρK.exists_isMinOn hρNe hDer.abs.continuousOn
  let m := |deriv F p|
  have hm : 0 < m := abs_pos.mpr (W.nonsingular _ (hρU hp))
  obtain ⟨M',hM'⟩ := (hI.image_of_continuousOn W.continuousψ).exists_bound_of_continuousOn hDer.continuousOn
  let M := max 0 M'
  obtain ⟨C',hC'⟩ := hχK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  let C := max 1 C'
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ρ,χ,m,M,C,⟨W.smoothF,hρ,hχ,W.openZ,W.smoothψ,W.inverse,W.ψ_nonneg,hρ01,?_,?_,?_,
    hχK,(image_mono hχU).trans W.onward.image_subset,?_,?_,?_,hm,le_max_left _ _,hC,?_,?_⟩,hχdet⟩
  · intro y _ hy
    exact hPlateau (mem_image_of_mem ψ (subset_tsupport χ hy))
  · exact hρU.trans (fun _ hx => W.x_positive.trans_lt hx.1)
  · exact hχU.trans (fun _ hx => W.y_positive.trans_lt hx.1)
  · intro x hx
    exact hMin hx
  · intro y hy
    exact (by simpa only [Real.norm_eq_abs] using hM' _ (mem_image_of_mem ψ hy) :
      |deriv F (ψ y)| ≤ M').trans (le_max_right _ _)
  · intro y
    by_cases hy : y ∈ tsupport χ
    · exact (by simpa only [Real.norm_eq_abs] using hC' y hy : |χ y| ≤ C').trans (le_max_right _ _)
    · rw [show χ y=0 from notMem_support.mp (fun h => hy (subset_tsupport χ h)),abs_zero]
      exact hC.le
  · exact W.separateXY.mono (oddSupportContainer_mono hρU) hχU
  · exact W.separateZ.mono (union_subset_union (oddSupportContainer_mono hρU)
      (oddSupportContainer_mono hχU)) ((image_mono hχU).trans W.onward.image_subset)

/-- The geometry of a regular orbit segment plus one detected local
test produces the desired positive smooth odd direction. -/
theorem OscillatoryBranchWindows.exists_signed_positive_direction
    {F ψ : ℝ→ℝ} {I Z : Set ℝ} {xLo xHi yLo yHi : ℝ}
    (W : OscillatoryBranchWindows F ψ I xLo xHi yLo yHi Z)
    (hI : IsCompact I) (hne : I.Nonempty)
    (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hEq : ∀ f g, EqOn f g I → ell f=ell g)
    {t v₀ b₀ : ℝ→ℝ} (ht : ContDiff ℝ shapeSmoothOrder t) (htCompact : IsCompact (tsupport t))
    (htU : tsupport t⊆Ioo yLo yHi) (hDetect : ell t≠0)
    (hBase : PositiveOddDirection F ψ I v₀ b₀)
    (hTang : ∀ v b, PositiveOddDirection F ψ I v b → ell v=ell b)
    {d : ℝ} (hd : d≠0) :
    ∃ v b : ℝ→ℝ, PositiveOddDirection F ψ I v b ∧ ell (v-b)=0 ∧
      0 < d*ell (velocityBracket v b) := by
  obtain ⟨ρ,χ,m,M,C,H,hχ⟩ := W.build_collars hI hne ell hEq ht htCompact htU hDetect
  exact H.exists_signed_positive_direction hI hne hBase ell hχ hTang hd

#print axioms exists_interval_plateau
#print axioms detected_square_within_window
#print axioms OscillatoryBranchWindows.build_collars
#print axioms OscillatoryBranchWindows.exists_signed_positive_direction

end
end FeigenbaumTangency
