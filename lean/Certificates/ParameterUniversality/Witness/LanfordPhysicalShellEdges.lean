import Witness.LanfordInheritedEdge
import Witness.LanfordNextBracketExclusion
import Witness.LanfordUpperBulkStrip
import Witness.LanfordSharpLowerEdge
import Witness.ShapeCoreFromBranch

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The closed widened lower strip, an already certified bulk
cover, and the closed upper strip. -/
def lanfordPhysicalWidenedExclusion (lower : ℝ) (I : Set ℝ) : Set ℝ :=
  Icc lower ((8904:ℝ)/100000) ∪ (I ∪ Icc ((2057:ℝ)/5000) (413/1000))

/-- The lower edge with the local quadratic inverse bound, together
with the bulk cover and upper exclusion. -/
def lanfordPhysicalSharpExclusion (lower : ℝ) (I : Set ℝ) : Set ℝ :=
  Icc lower ((8923:ℝ)/100000) ∪ (I ∪ Icc ((2057:ℝ)/5000) (413/1000))

/-- Join an arbitrary compact cover of certified bulk cells to both
edge results before choosing the physical Appendix A shape. -/
theorem exists_lanford_physical_shell_sharp_edges_with_cover {I : Set ℝ}
    (hI : IsCompact I) (hIpos : I ⊆ Ioc (0:ℝ) lanfordDepth32High)
    (hCover : ∀ z∈I, ∃ (s T : ℝ) (ts : ℕ → LanfordGrid.ForwardGridTube)
      (vs : ℕ → LanfordGrid.Row) (e : ℕ → ℝ) (k : ℕ),
      WorkingShellReplay s T ts vs e k ∧ z∈Icc (s-T) (s+T)) :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧
      A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈lanfordPhysicalSharpExclusion lower I,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,
    c,hc,β,hβ,C,hLocal,hPrefix,hCtl⟩ := exists_lanford_actual_signed_uniform_local_phase
  let A := g.trialAmplitude c
  let r := (Real.sqrt g.lam)⁻¹
  let lower := g.previousAmplitude lanfordDepth32High
  let G := oddQuadraticConjugate F v Φ
  have hpB := Metric.ball_subset_closedBall hp
  have hHigh : lanfordDepth32High∈Ioc (0:ℝ) (5/12) := by norm_num [lanfordDepth32High]
  have hY := ((g.extended_seed_preparation hpB hNewton).2 _ (Ioc_subset_Icc_self hHigh)).1
  have hk := g.seedSlope_neg hpB hNewton
  have hL : lower∈Ioo (0:ℝ) (89/1000) :=
    ⟨(g.previousAmplitude_bounds hk hY hHigh.1).1,(g.next_bracket_seam hpB hNewton hLo hHi).1⟩
  have hA : A lower=A lanfordDepth32High*r := by
    simpa only [one_mul,pow_zero,mul_one,zero_add,pow_one] using g.previousAmplitude_time hk.ne hY c 1 0
  have hLocalRef (j : ℕ) (hj : j<32) (z : ℝ) (hz : z∈I) :
      let H := lanfordRealCoeffMap (g.orbit j z)
      H 1<0 ∧ StrictOldReturnWindow H ∧
        EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (j+1) z)) (Icc (-1:ℝ) 1) := by
    obtain ⟨s,T,ts,vs,e,k,h,hs⟩ := hCover z hz
    exact (h.reference g hpB hNewton).1 j hj z hs
  have hRaw (z : ℝ) (hz : z∈I) :
      let H := lanfordRealCoeffMap (g.orbit 32 z)
      H 1∈Ioo (-1:ℝ) 0 ∧ H (H 1)∈Ioo (0:ℝ) 1 ∧ (H^[4]) 0<0 := by
    obtain ⟨s,T,ts,vs,e,k,h,hs⟩ := hCover z hz
    exact (h.reference g hpB hNewton).2 z hs
  have hBulk := g.actual_raw_shell_exclusion hpB hNewton hI hIpos hc hβ hLocal hPrefix hLocalRef hRaw
  have hEdges (d : ℝ) (hd : |d|=1) :
      ∀ᶠ n : ℕ in atTop,
        (∀ s∈lanfordPhysicalSharpExclusion lower I,
          ¬ IsPeriodicPt (G (d*A s*r^n)) (2^(n+34)) (0:ℝ)) ∧
        ∀ s∈lanfordExtendedCrossing, IsPeriodicPt (G (d*A s*r^n)) (2^(n+34)) (0:ℝ) ↔
          IsPeriodicPt (G (d*A s*r^n)) (2^(n+33)) (0:ℝ) := by
    filter_upwards [g.actual_next_bracket_exclusion_sharp hpB hNewton hLo hHi hc hβ hLocal hPrefix hd,
      hBulk d hd,g.actual_upper_bulk_strip hpB hNewton hc hβ hLocal hPrefix hCtl hd,
      g.actual_inherited_edge hpB hNewton hc hβ hLocal hPrefix hCtl hd]
      with n hLower hBulkN hUpper hInherit
    exact ⟨fun s hs => hs.elim (hLower s) (fun h => h.elim (hBulkN s) (hUpper s)),hInherit⟩
  have hBoth : ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
      (∀ s∈lanfordPhysicalSharpExclusion lower I, ¬ IsPeriodicPt (G (d*A s*r^n)) (2^(n+34)) (0:ℝ)) ∧
      ∀ s∈lanfordExtendedCrossing, IsPeriodicPt (G (d*A s*r^n)) (2^(n+34)) (0:ℝ) ↔
        IsPeriodicPt (G (d*A s*r^n)) (2^(n+33)) (0:ℝ) := by
    filter_upwards [hEdges 1 (by norm_num),hEdges (-1) (by norm_num)] with n hnP hnN d hd
    by_cases h : 0≤d
    · rw [abs_of_nonneg h] at hd
      simpa only [hd] using hnP
    · rw [abs_of_neg (lt_of_not_ge h)] at hd
      have hd' : d= -1 := neg_eq_iff_eq_neg.mp hd
      simpa only [hd'] using hnN
  have hLin : Continuous g.seedCoord := by
    unfold LanfordCertifiedPhaseGraph.seedCoord lanfordDepth32Input
    exact (((continuous_const.mul continuous_id).div_const _).neg).mul_const _
  let J := Icc (0:ℝ) ((5:ℝ)/12)
  have hMap : MapsTo g.seedCoord J (Icc (-lanfordPhaseRadius) lanfordPhaseRadius) :=
    fun s hs => abs_le.mp ((g.extended_seed_preparation hpB hNewton).2 s hs).1
  have hAc : ContinuousOn A J := ((g.phase_continuous.comp hLin.continuousOn hMap).div_const c).sqrt
  obtain ⟨U',hU⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  have hlam : 1<g.lam := by linarith only [g.lam_lower]
  have hsqrt : 1<Real.sqrt g.lam := by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hlam
  have hr0 : 0≤r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr1 : r<1 := inv_lt_one_of_one_lt₀ hsqrt
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr0])
  have hT : Tendsto (fun n : ℕ => U'*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul U'
  have hFa : a<F a := by linarith only [B.scale_interval.2,B.anchor]
  have hq : q∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<53/100).trans B.repelling_domain.1,B.repelling_domain.2⟩
  obtain ⟨right,_,hCore⟩ := B.branch.shapeCore_of_repeller
    B.chart hFlow hFa B.peak hq B.repelling_fixed B.repelling_slope
  have hRealize := exists_appendixA_with_analytic_conjugate_returns hCore hAn hFlow
    B.branch.scale_pos B.branch.scale_lt_one
    (by rw [B.chart.evenF]; exact B.branch.right_endpoint) B.branch.right_endpoint
    (by linarith only [B.branch.scale_lt_one]) (by linarith only [B.branch.scale_lt_one])
    B.chart.old_mapsTo hSmooth hOdd
  refine ⟨g.lam,A,lower,hLo,hHi,hL,hA,?_⟩
  filter_upwards [hRealize] with eps hReal
  obtain ⟨pStar,hpStar,rightCut,hRightCut,f,cutoff,hShape,_,hRet⟩ := hReal
  let critical := embedding P pStar eps 0
  obtain ⟨δ,hδ,hLocal⟩ := Metric.mem_nhds_iff.mp hRet
  refine ⟨pStar,hpStar,f,critical,cutoff,hShape,?_⟩
  filter_upwards [hBoth,hT.eventually (gt_mem_nhds hδ)] with n hn hNear d hd
  have hTransfer (s : ℝ) (hs : s∈J) (m : ℕ) :
      IsPeriodicPt (G (d*A s*r^n)) m 0 ↔
        IsPeriodicPt (fun x => physicalParameter pStar eps (d*A s*r^n)*f x) m critical := by
    have ht : d*A s*r^n∈Metric.ball 0 δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_mul,hd,one_mul,abs_of_nonneg (pow_nonneg hr0 n)]
      exact (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hU s hs)
        (pow_nonneg hr0 n)).trans_lt hNear
    exact (hLocal ht).2 m
  refine ⟨fun s hs hPer => ?_,fun s hs => ?_⟩
  · have hx : s∈J := by
      rcases hs with hs | hs | hs
      · exact ⟨hL.1.le.trans hs.1,hs.2.trans (by norm_num)⟩
      · have hs' := hIpos hs
        exact ⟨hs'.1.le,hs'.2.trans (by norm_num [lanfordDepth32High])⟩
      · exact ⟨(by norm_num : (0:ℝ)≤2057/5000).trans hs.1,hs.2.trans (by norm_num)⟩
    exact (hn d hd).1 s hs ((hTransfer s hx _).2 hPer)
  · have hs' : s∈J := ⟨(by norm_num : (0:ℝ)≤2057/5000).trans hs.1,hs.2⟩
    exact (hTransfer s hs' _).symm.trans (((hn d hd).2 s hs).trans (hTransfer s hs' _))

/-- Join an arbitrary compact cover of certified bulk cells to both
edge results before choosing the physical Appendix A shape. -/
theorem exists_lanford_physical_shell_widened_edges_with_cover {I : Set ℝ}
    (hI : IsCompact I) (hIpos : I ⊆ Ioc (0:ℝ) lanfordDepth32High)
    (hCover : ∀ z∈I, ∃ (s T : ℝ) (ts : ℕ → LanfordGrid.ForwardGridTube)
      (vs : ℕ → LanfordGrid.Row) (e : ℕ → ℝ) (k : ℕ),
      WorkingShellReplay s T ts vs e k ∧ z∈Icc (s-T) (s+T)) :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧
      A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈lanfordPhysicalWidenedExclusion lower I,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical := by
  obtain ⟨lam,A,lower,hLo,hHi,hL,hAmp,hPhys⟩ :=
    exists_lanford_physical_shell_sharp_edges_with_cover hI hIpos hCover
  refine ⟨lam,A,lower,hLo,hHi,hL,hAmp,?_⟩
  filter_upwards [hPhys] with eps heps
  obtain ⟨pStar,hp,f,crit,cut,hShape,h⟩ := heps
  refine ⟨pStar,hp,f,crit,cut,hShape,?_⟩
  filter_upwards [h] with n hn d hd
  refine ⟨fun s hs => (hn d hd).1 s ?_,(hn d hd).2⟩
  rcases hs with hs | hs
  · exact Or.inl ⟨hs.1,hs.2.trans (by norm_num)⟩
  · exact Or.inr hs

/-- Join an arbitrary compact cover of certified bulk cells to both
edge results before choosing the physical Appendix A shape. -/
theorem exists_lanford_physical_shell_edges_with_cover {I : Set ℝ}
    (hI : IsCompact I) (hIpos : I ⊆ Ioc (0:ℝ) lanfordDepth32High)
    (hCover : ∀ z∈I, ∃ (s T : ℝ) (ts : ℕ → LanfordGrid.ForwardGridTube)
      (vs : ℕ → LanfordGrid.Row) (e : ℕ → ℝ) (k : ℕ),
      WorkingShellReplay s T ts vs e k ∧ z∈Icc (s-T) (s+T)) :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧
      A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈(Icc lower ((89:ℝ)/1000) ∪ I),
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical := by
  obtain ⟨lam,A,lower,hLo,hHi,hL,hAmp,hPhys⟩ :=
    exists_lanford_physical_shell_widened_edges_with_cover hI hIpos hCover
  refine ⟨lam,A,lower,hLo,hHi,hL,hAmp,?_⟩
  filter_upwards [hPhys] with eps heps
  obtain ⟨pStar,hp,f,crit,cut,hShape,h⟩ := heps
  refine ⟨pStar,hp,f,crit,cut,hShape,?_⟩
  filter_upwards [h] with n hn d hd
  refine ⟨fun s hs => (hn d hd).1 s ?_, (hn d hd).2⟩
  rcases hs with hs | hs
  · exact Or.inl ⟨hs.1,hs.2.trans (by norm_num)⟩
  · exact Or.inr (Or.inl hs)

/-- Both edge certificates, without assuming a nonempty bulk cover. -/
theorem exists_lanford_physical_shell_edges :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧
      A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈Icc lower ((89:ℝ)/1000),
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical := by
  simpa only [Set.union_empty] using
    (exists_lanford_physical_shell_edges_with_cover (I:=∅) isCompact_empty
      (empty_subset _) (fun _ hz => False.elim hz))

#print axioms exists_lanford_physical_shell_sharp_edges_with_cover
#print axioms exists_lanford_physical_shell_widened_edges_with_cover
#print axioms exists_lanford_physical_shell_edges_with_cover
#print axioms exists_lanford_physical_shell_edges

end
end FeigenbaumTangency
