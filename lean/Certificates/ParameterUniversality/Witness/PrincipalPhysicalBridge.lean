import Witness.MultiplicativeReturnRealization
import Witness.SeededCascade

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reduce the time radius without changing the coordinates,
their derivatives, or the quadratic coefficient. -/
def QuadraticChart.restrictRadius (Q : QuadraticChart E) (r : ℝ)
    (hr : 0<r) (hle : r ≤ Q.r) : QuadraticChart E :=
  have hC : Icc (-r) 0 ⊆ Icc (-Q.r) 0 :=
    fun _ h => ⟨(neg_le_neg hle).trans h.1,h.2⟩
  have hO : Ioo (-r) 0 ⊆ Ioo (-Q.r) 0 :=
    fun _ h => ⟨(neg_le_neg hle).trans_lt h.1,h.2⟩
  { Q with
    r := r
    r_pos := hr
    u_diff := fun t ht => Q.u_diff t (hC ht)
    z_diff := fun t ht => Q.z_diff t (hC ht)
    in_ball := fun t ht => Q.in_ball t (hC ht)
    u_bound := fun t ht => Q.u_bound t (hC ht)
    du_bound := fun t ht => Q.du_bound t (hO ht)
    z_bound := fun t ht => Q.z_bound t (hC ht)
    dz_bound := fun t ht => Q.dz_bound t (hO ht) }

/-- In a smaller time arc the graph data are literally the
same as before, including their intercepts. -/
def CenterGraphs.restrictRadius {Q : QuadraticChart E} (K : CenterGraphs Q) (r : ℝ)
    (hr : 0<r) (hle : r≤Q.r) : CenterGraphs (Q.restrictRadius r hr hle) :=
  ⟨K.graph,K.epsilon,K.epsilon_nonneg,K.epsilon_zero,K.graph_diff,K.derivative_bound⟩

/-- The substantive principal-center classification in the
analytic family's time, before passing to the multiplier. -/
structure PrincipalTimeInputs (Q : QuadraticChart E) (K : CenterGraphs Q)
    (G : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  period_at_intersection : ∀ n t, t∈Ioo (-Q.r) 0 → error Q K n t=0 →
    minimalPeriod (G t) c=2^n
  exhaustion_in_tails : ∀ N : ℕ, ∃ r>0, ∀ t∈Ioo (-r) 0, ∀ d>0,
    IsPeriodicPt (G t) d c → ∃ n≥N, error Q K n t=0

theorem physicalParameter_strictMono {pStar eps : ℝ} (hp : 0<pStar) (he : 0<eps) :
    StrictMono (physicalParameter pStar eps) := by
  intro t u htu
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right htu he)) hp

/-- All literal return equations coincide on a neighborhood
of zero time. Shrinking the chart transfers both exact
least periods at its intersections and exhaustion of every
late physical periodic critical parameter. -/
theorem PrincipalTimeInputs.to_physical
    {Q : QuadraticChart E} {K : CenterGraphs Q} {G M : ℝ → ℝ → ℝ}
    {c c' pStar eps : ℝ}
    (S : PrincipalTimeInputs Q K G c) (hp : 0<pStar) (he : 0<eps)
    (hReturn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ n : ℕ,
      IsPeriodicPt (G t) n c ↔ IsPeriodicPt (M (physicalParameter pStar eps t)) n c') :
    ∃ r : ℝ, ∃ hr : 0<r, ∃ hle : r≤Q.r,
      PrincipalCenterInputs (Q.restrictRadius r hr hle) (K.restrictRadius r hr hle)
        M c' pStar eps := by
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hReturn
  let r := min Q.r (δ/2)
  have hr : 0<r := lt_min Q.r_pos (half_pos hδ)
  have hrQ : r≤Q.r := min_le_left _ _
  have hrδ : r<δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hm := physicalParameter_strictMono hp he
  have hAcc : physicalParameter pStar eps 0=pStar := by simp [physicalParameter]
  have hLocal (t : ℝ) (ht : t∈Ioo (-r) 0) (n : ℕ) :
      IsPeriodicPt (G t) n c ↔ IsPeriodicPt (M (physicalParameter pStar eps t)) n c' := by
    have htBall : t∈Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg ht.2]
      linarith only [ht.1,hrδ]
    exact hBall htBall n
  refine ⟨r,hr,hrQ,⟨?_,?_⟩⟩
  · intro n t ht hRoot
    have ht' : t∈Ioo (-Q.r) 0 := ⟨(neg_le_neg hrQ).trans_lt ht.1,ht.2⟩
    have hRoot' : error Q K n t=0 := hRoot
    have hMin : minimalPeriod (G t) c=minimalPeriod (M (physicalParameter pStar eps t)) c' :=
      minimalPeriod_eq_minimalPeriod_iff.mpr (hLocal t ht)
    exact hMin.symm.trans (S.period_at_intersection n t ht' hRoot')
  · intro N
    obtain ⟨σ,hσ,hAll⟩ := S.exhaustion_in_tails N
    let k := min r σ
    have hk : 0<k := lt_min hr hσ
    let l := physicalParameter pStar eps (-k)
    have hl : l<pStar := (hm (neg_lt_zero.mpr hk)).trans_eq hAcc
    refine ⟨l,hl,fun p hpI d hd hPer => ?_⟩
    have hpPos : 0<p := (mul_pos hp (Real.exp_pos (-k/eps))).trans hpI.1
    let t := eps*Real.log (p/pStar)
    have hpT : physicalParameter pStar eps t=p := multiplier_inverts_log_time hp he.ne' hpPos
    have htL : -k<t := hm.lt_iff_lt.mp (hpI.1.trans_eq hpT.symm)
    have ht0 : t<0 := hm.lt_iff_lt.mp (hpT.trans_lt (hpI.2.trans_eq hAcc.symm))
    have htR : t∈Ioo (-r) 0 := ⟨(neg_le_neg (min_le_left r σ)).trans_lt htL,ht0⟩
    have htS : t∈Ioo (-σ) 0 := ⟨(neg_le_neg (min_le_right r σ)).trans_lt htL,ht0⟩
    have hpG : IsPeriodicPt (G t) d c := (hLocal t htR d).mpr (hpT.symm ▸ hPer)
    obtain ⟨n,hn,hRoot⟩ := hAll t htS d hd hpG
    exact ⟨n,hn,t,htR,hRoot,hpT.symm⟩

/-- Apply the existing normalized graph root and gap
certificate to the very Appendix A shape constructed from the
positive flow. Its remaining graph and principal inputs are
stated for the analytic conjugate in its actual time. -/
theorem exists_appendixA_with_seeded_physical_gap
    {F P v bField : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {s a b q right : ℝ}
    (D : FeigenbaumShapeCoreData P F a b q right)
    (A : AnalyticQuadraticConjugateData F v bField Φ)
    (H : PositiveVelocityFlow (v-bField) (-s) 1 P Φ)
    (hs : 0 < s) (hs₁ : s < 1) (hFneg : F (-1)= -s) (hFpos : F 1= -s)
    (hb0 : -1 ≤ b) (hbS : b < -s)
    (hOld : MapsTo F (Icc (-1) 1) (Icc (-s) 1))
    (hv : ContDiff ℝ shapeSmoothOrder v) (ho : IsOddField v)
    (Q : QuadraticChart E) (K : CenterGraphs Q)
    (S : PrincipalTimeInputs Q K (oddQuadraticConjugate F v Φ) 0)
    {δ A₀ : ℝ} (hδ : 1<δ) (hApos : 0<A₀)
    (hscale : Tendsto (fun n : ℕ => K.graph n 0/(((Real.sqrt δ)⁻¹)^n)^2) atTop (𝓝 A₀)) :
    ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ c∈Ioo 1 right,
      let E₀ := embedding P pStar eps
      ∃ f cutoff, AppendixAShape f (E₀ 0) cutoff ∧
        EqOn f (exponentialShapeCore P F pStar eps) (Icc (E₀ b) (E₀ c)) ∧
        let M := fun p z => p*f z
        ∃ n₀ : ℕ, ∃ B : ℕ→ℝ,
          StrictMono B ∧ (∀ n, B n < pStar) ∧
          (∀ n, minimalPeriod (M (B n)) (E₀ 0)=2^n₀*2^n) ∧
          (∀ n, firstNewAfter M (E₀ 0) (2^n₀*2^(n+1)) (B n) (B (n+1))) ∧
          Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt δ)) ∧ Real.sqrt δ≠δ := by
  filter_upwards [self_mem_nhdsWithin,
    exists_appendixA_with_analytic_conjugate_returns D A H hs hs₁ hFneg hFpos hb0 hbS hOld hv ho]
    with eps (he : 0<eps) hFit
  obtain ⟨pStar,hp,c,hc,f,cutoff,hAppend,hAgree,hReturns⟩ := hFit
  let E₀ := embedding P pStar eps
  let M := fun p z => p*f z
  have hPer : ∀ᶠ t in 𝓝 (0:ℝ), ∀ n : ℕ,
      IsPeriodicPt (oddQuadraticConjugate F v Φ t) n 0 ↔
        IsPeriodicPt (M (physicalParameter pStar eps t)) n (E₀ 0) :=
    hReturns.mono (fun _ h => h.2)
  obtain ⟨r,hr,hle,hPrincip⟩ := S.to_physical hp.1 he hPer
  obtain ⟨n₀,B,hB⟩ := seeded_physical_gap_certificate (Q.restrictRadius r hr hle)
    (K.restrictRadius r hr hle) hδ hApos hp.1 he hscale M (E₀ 0) hPrincip
  exact ⟨pStar,hp,c,hc,f,cutoff,hAppend,hAgree,n₀,B,hB⟩

#print axioms physicalParameter_strictMono
#print axioms PrincipalTimeInputs.to_physical
#print axioms exists_appendixA_with_seeded_physical_gap

end
end FeigenbaumTangency
