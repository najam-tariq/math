import Witness.PositiveAnalyticCollar
import Witness.LanfordThirdSlope
import Mathlib.Analysis.Convex.Deriv

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

structure StrictSlope (g : ℝ→ℝ) (r : ℝ) : Prop where
  even : Function.Even g
  regular : ∀ x∈Icc (0:ℝ) r, AnalyticAt ℝ g x
  negative : ∀ x∈Ioc (0:ℝ) r, deriv g x<0
  convex : StrictConvexOn ℝ (Icc (0:ℝ) r) (deriv g)

private theorem even_third_zero {g : ℝ→ℝ} (h : Function.Even g) :
    deriv (deriv (deriv g)) 0=0 := by
  have he : Function.Even (deriv (deriv g)) := by
    intro x
    have hh := deriv_comp_neg (f:=deriv g) (x:=x)
    rw [show (fun y => deriv g (-y))= -deriv g from funext (even_derivative_odd h),deriv.neg] at hh
    exact neg_injective hh.symm
  have hh := even_derivative_odd he 0
  rw [neg_zero] at hh
  linarith only [hh]

theorem strict_slope_near_zero
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν)
    (A : AnalyticQuadraticConjugateData F v b Φ) (hz : ∀ x, Φ 0 x=x) :
    ∃ δ>0, ∀ᶠ t in 𝓝 (0:ℝ), StrictSlope (oddQuadraticConjugate F v Φ t) (1+δ) := by
  let G := oddQuadraticConjugate F v Φ
  obtain ⟨O,ho,hi,ha,hc⟩ := A.open_chart
  have hin (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : ((0,x):ℝ×ℝ)∈O :=
    hi ⟨rfl,⟨(by norm_num : (-1:ℝ)≤0).trans hx.1,hx.2⟩⟩
  have he (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : G 0 =ᶠ[𝓝 x] F := by
    have ht : ContinuousAt (fun y : ℝ => ((0:ℝ),y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.tendsto.eventually (ho.mem_nhds (hin x hx))] with y hy
    simpa only [G,oddQuadraticCoordinate_zero,hz] using hc (0,y) hy
  let V := fun t => deriv (G t)
  let W₃ := fun t => deriv (deriv (V t))
  have hV (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      AnalyticAt ℝ (fun z : ℝ×ℝ => V z.1 z.2) (0,x) := spatial_analytic (G:=G) (ha _ (hin x hx))
  have hV0 (t : ℝ) : V t 0=0 := by
    have hh := even_derivative_odd (A.even t) 0
    rw [neg_zero] at hh
    unfold V G
    linarith only [hh]
  obtain ⟨δ,hδ,hthird⟩ := positive_spatial_collar (U:=W₃)
    (fun x hx => spatial_analytic (G:=fun t => deriv (V t)) (spatial_analytic (G:=V) (hV x hx)))
    (fun t => even_third_zero (A.even t)) (fun x hx => by
      unfold W₃ V
      rw [(he x hx).deriv.deriv.deriv_eq]
      linarith only [hx.1,B.third_lower H hx])
  obtain ⟨ε,hε,hfirst⟩ := positive_spatial_collar (U:=fun t x => -V t x)
    (fun x hx => (hV x hx).neg) (fun t => by simp [hV0]) (fun x hx => by
      change x≤ -deriv (G 0) x
      rw [(he x hx).deriv_eq]
      linarith only [hx.1,B.slope x hx])
  have hsub : ({0}:Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t=0 at ht
    subst t
    exact hin x hx
  obtain ⟨T,J,hT,hJ,ht,hj,hTJ⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  obtain ⟨η,hη,hηJ⟩ := exists_Icc_collar_subset_open zero_le_one hJ hj
  let e := min (min δ ε) η
  have heδ : e≤δ := (min_le_left _ _).trans (min_le_left _ _)
  have heε : e≤ε := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨e,lt_min (lt_min hδ hε) hη,?_⟩
  filter_upwards [hthird,hfirst,hT.mem_nhds (ht (mem_singleton _))] with t h3 h1 htm
  have han (x : ℝ) (hx : x∈Icc (0:ℝ) (1+e)) : AnalyticAt ℝ (G t) x := by
    apply analytic_slice
    exact ha _ (hTJ (show (t,x)∈T ×ˢ J from
      ⟨htm,hηJ ⟨by linarith only [hx.1,hη],hx.2.trans (add_le_add_right (min_le_right _ _) _)⟩⟩))
  refine ⟨A.even t,han,?_,?_⟩
  · intro x hx
    exact neg_pos.mp ((h1 x ⟨hx.1.le,hx.2.trans (by linarith only [heε])⟩).2 hx.1)
  · apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (fun x hx => (han x hx).deriv.continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    exact (h3 x ⟨hx.1.le,hx.2.le.trans (by linarith only [heδ])⟩).2 hx.1

#print axioms strict_slope_near_zero
end
end FeigenbaumTangency.LanfordFlipBox
