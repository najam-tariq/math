import Witness.InvariantReturnCollar
import Witness.AppendixAFromCore

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- A left cut below the bottom of the old branch and a
small right collar give a strictly trapping physical core. -/
theorem exists_right_trapping_collar {F : ℝ → ℝ} {a l : ℝ}
    (hFc : Continuous F) (h1 : F 1= -a) (hl : -1 ≤ l) (hl' : l < -a)
    (ha : 0 < a) (hMap : MapsTo F (Icc (-1) 1) (Icc (-a) 1)) :
    ∃ R>1, ∀ c∈Ioc 1 R, MapsTo F (Icc l c) (Ioo l c) := by
  let S := F ⁻¹' Ioo l 1
  have hS : IsOpen S := isOpen_Ioo.preimage hFc
  have h1S : (1:ℝ)∈S := by
    change F 1∈Ioo l 1
    rw [h1]
    exact ⟨hl',by linarith only [ha]⟩
  obtain ⟨δ,hδ,hδS⟩ := Metric.isOpen_iff.mp hS 1 h1S
  refine ⟨1+δ/2,by linarith only [hδ],fun c hc x hx => ?_⟩
  by_cases h : x≤1
  · have hy := hMap ⟨hl.trans hx.1,h⟩
    exact ⟨hl'.trans_le hy.1,hy.2.trans_lt hc.1⟩
  · have hp : 1<x := lt_of_not_ge h
    have hBall : x∈Metric.ball 1 δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hp)]
      linarith only [hx.2,hc.2,hδ]
    have hy : F x∈Ioo l 1 := hδS hBall
    exact ⟨hy.1,hy.2.trans hc.1⟩

/-- The physical map has exactly the embedded critical orbit
of the time map, for every iterate in an invariant core. -/
theorem PositiveVelocityFlow.physical_critical_iterates
    {w P F f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {lo hi pStar eps t : ℝ} {K : Set ℝ}
    (H : PositiveVelocityFlow w lo hi P Φ) (hp : 0<pStar) (he : 0<eps)
    (hZero : (0:ℝ) ∈ K) (hTrap : MapsTo (Φ t ∘ F) K K)
    (hShape : ∀ x∈K, f (embedding P pStar eps x) = embedding P pStar eps (F x)/pStar) :
    let E := embedding P pStar eps
    let m := Φ t ∘ F
    let q := fun z => physicalParameter pStar eps t*f z
    ∀ n : ℕ, E ((m^[n]) 0)=((q^[n]) (E 0)) ∧ (((m^[n]) 0=0) ↔ ((q^[n]) (E 0)=E 0)) := by
  let E := embedding P pStar eps
  let m := Φ t ∘ F
  let p := physicalParameter pStar eps t
  let q := fun z => p*f z
  have hP : 0<p := mul_pos hp (Real.exp_pos _)
  have hTime : eps*Real.log (p/pStar)=t := by
    have hr : p/pStar = Real.exp (t/eps) := by
      dsimp [p,physicalParameter]
      field_simp [hp.ne']
    rw [hr,Real.log_exp]
    field_simp [he.ne']
  have hEq (x : ℝ) (hx : x∈K) : E (m x)=q (E x) := by
    have hL := H.realizes_multiplier F f hp he.ne' hP (hShape x hx)
    rwa [hTime] at hL
  have hStay (n : ℕ) : (m^[n]) 0∈K := by
    induction n with
    | zero => exact hZero
    | succ n hn =>
      rw [iterate_succ_apply']
      exact hTrap hn
  have hm (n : ℕ) : E ((m^[n]) 0)=((q^[n]) (E 0)) := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [iterate_succ_apply',iterate_succ_apply',hEq _ (hStay n),hn]
  change ∀ n : ℕ, E ((m^[n]) 0)=((q^[n]) (E 0)) ∧
    (((m^[n]) 0=0) ↔ ((q^[n]) (E 0)=E 0))
  intro n
  refine ⟨hm n,?_⟩
  constructor
  · intro hh
    simpa only [hh] using (hm n).symm
  · intro hh
    apply (embedding_strictMono P H.primitive_mono hp he).injective
    exact (hm n).trans hh

/-- Fit an actual Appendix A shape with the very primitive
used by the selected time map. The preserved core traps
all critical iterates for a common time neighborhood. -/
theorem FeigenbaumShapeCoreData.exists_appendixA_with_all_physical_returns
    {F P w : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {s a b q right : ℝ}
    (D : FeigenbaumShapeCoreData P F a b q right)
    (H : PositiveVelocityFlow w (-s) 1 P Φ)
    (hs : 0 < s) (hFb : F 1= -s) (hb0 : -1 ≤ b) (hbS : b < -s)
    (hOld : MapsTo F (Icc (-1) 1) (Icc (-s) 1)) :
    ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ c∈Ioo 1 right,
      let E := embedding P pStar eps
      ∃ f cutoff, AppendixAShape f (E 0) cutoff ∧
        EqOn f (exponentialShapeCore P F pStar eps) (Icc (E b) (E c)) ∧
        (∀ x∈Icc b c, f (E x)=E (F x)/pStar) ∧
        ∀ᶠ t in 𝓝 (0:ℝ),
          let m := Φ t ∘ F
          let p := physicalParameter pStar eps t
          let k := fun z => p*f z
          p ∈ Ioo 0 1 ∧ MapsTo m (Icc b c) (Icc b c) ∧
          ∀ n : ℕ, E ((m^[n]) 0)=((k^[n]) (E 0)) ∧
            (((m^[n]) 0=0) ↔ ((k^[n]) (E 0)=E 0)) := by
  obtain ⟨R,hR,hTr⟩ := exists_right_trapping_collar D.map_smooth.continuous hFb hb0 hbS hs hOld
  let right' := min right R
  have hr : 1<right' := lt_min D.right_outer hR
  have hRight : right'≤right := min_le_left _ _
  have hR' : right'≤R := min_le_right _ _
  have D' : FeigenbaumShapeCoreData P F a b q right' :=
    { D with
      right_outer := hr
      right_deriv := fun x hx => D.right_deriv _ ⟨hx.1,hx.2.trans hRight⟩ }
  filter_upwards [self_mem_nhdsWithin,D'.exists_appendixA_shape] with eps (he : 0<eps) hFit
  obtain ⟨pStar,hp,c,hc,f,cutoff,hAppend,hAgree,_,_,hShape,_⟩ := hFit
  refine ⟨pStar,hp,c,⟨hc.1,hc.2.trans_le hRight⟩,f,cutoff,hAppend,hAgree,hShape,?_⟩
  have hcR : c∈Ioc 1 R := ⟨hc.1,hc.2.le.trans hR'⟩
  have hTrap0 : MapsTo (fun x => Φ 0 (F x)) (Icc b c) (Ioo b c) := by
    intro x hx
    simpa only [H.zero_time] using hTr c hcR hx
  have hM : Continuous (fun z : ℝ×ℝ => Φ z.1 (F z.2)) :=
    H.smooth.continuous.comp (continuous_fst.prodMk (D.map_smooth.continuous.comp continuous_snd))
  have hMTrap := eventually_mapsTo_Icc_of_at_zero (g:=fun t x => Φ t (F x))
    (fun x _ => hM.continuousAt (x:=(0,x))) hTrap0
  have hpFun : Continuous (physicalParameter pStar eps) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const _))
  have hp0 : physicalParameter pStar eps 0∈Ioo 0 1 := by simpa [physicalParameter] using hp
  have hpNear := (hpFun.continuousAt (x:=(0:ℝ))).preimage_mem_nhds (isOpen_Ioo.mem_nhds hp0)
  filter_upwards [hpNear,hMTrap] with t ht hMt
  have h0 : (0:ℝ)∈Icc b c := ⟨D.left_inner.le,by linarith only [hc.1]⟩
  exact ⟨ht,hMt,H.physical_critical_iterates hp.1 he h0 hMt hShape⟩

/-- The analytic quadratic family and the genuine scalar
multiplication of a single Appendix A shape have the same
literal critical return-zero equations, simultaneously for
all iterate indices and all sufficiently small times. -/
theorem exists_appendixA_with_analytic_conjugate_returns
    {F P v bField : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {s a b q right : ℝ}
    (D : FeigenbaumShapeCoreData P F a b q right)
    (A : AnalyticQuadraticConjugateData F v bField Φ)
    (H : PositiveVelocityFlow (v-bField) (-s) 1 P Φ)
    (hs : 0 < s) (hs₁ : s < 1) (hFneg : F (-1)= -s) (hFpos : F 1= -s)
    (hb0 : -1 ≤ b) (hbS : b < -s)
    (hOld : MapsTo F (Icc (-1) 1) (Icc (-s) 1))
    (hv : ContDiff ℝ shapeSmoothOrder v) (ho : IsOddField v) :
    ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ c∈Ioo 1 right,
      let E := embedding P pStar eps
      ∃ f cutoff, AppendixAShape f (E 0) cutoff ∧
        EqOn f (exponentialShapeCore P F pStar eps) (Icc (E b) (E c)) ∧
        ∀ᶠ t in 𝓝 (0:ℝ),
          let p := physicalParameter pStar eps t
          let k := fun z => p*f z
          p ∈ Ioo 0 1 ∧ ∀ n : ℕ,
            ((((oddQuadraticConjugate F v Φ t)^[n]) 0)=0 ↔ ((k^[n]) (E 0)=E 0)) := by
  obtain ⟨_,_,_,hReturns⟩ := A.critical_returns_on_invariant_collar H hs hs₁
    D.map_smooth.continuous hFneg hFpos hOld hv ho
  filter_upwards [D.exists_appendixA_with_all_physical_returns H hs hFpos hb0 hbS hOld] with eps hf
  obtain ⟨pStar,hp,c,hc,f,cutoff,hAppend,hAgree,_,hFamily⟩ := hf
  refine ⟨pStar,hp,c,hc,f,cutoff,hAppend,hAgree,?_⟩
  filter_upwards [hFamily,hReturns] with t ht hrt
  exact ⟨ht.1,fun n => (hrt.2 n).2.trans (ht.2.2 n).2⟩

#print axioms exists_right_trapping_collar
#print axioms PositiveVelocityFlow.physical_critical_iterates
#print axioms FeigenbaumShapeCoreData.exists_appendixA_with_all_physical_returns
#print axioms exists_appendixA_with_analytic_conjugate_returns

end
end FeigenbaumTangency
