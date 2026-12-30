import Witness.LanfordUniformTimeJet
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology Manifold
noncomputable section

/-- Extend the normalized old-interval displacement smoothly, preserving evenness
and the zero variation of the critical value for every time in the extension. -/
theorem exists_smooth_normalized_displacement {F : ℝ→ℝ} {G : ℝ→ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hFe : Function.Even F) (hF₀ : F 0=1)
    (hGe : ∀ t, Function.Even (G t))
    (hA : ∀ x∈Icc (-1:ℝ) 1,
      AnalyticAt ℝ (criticalNormalizedFamily (fun z => G z.1 z.2)) (0,x))
    (hG₀ : ContinuousAt (fun t => G t 0) 0) (h00 : G 0 0=1) :
    ∃ H : ℝ×ℝ→ℝ, ContDiff ℝ shapeSmoothOrder H ∧
      (∀ t, Function.Even (fun x => H (t,x))) ∧ (∀ t, H (t,0)=0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ),
        EqOn (fun x => H (t,x)) (fun x => normalizeCriticalValue (G t) x-F x) (Icc (-1) 1) := by
  let J := Icc (-1:ℝ) 1
  let P := criticalNormalizedFamily (fun z => G z.1 z.2)
  let W := {z | AnalyticAt ℝ P z}
  have hW : IsOpen W := isOpen_analyticAt ℝ P
  have hSub : ({0}:Set ℝ) ×ˢ J ⊆ W := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t=0 at ht
    subst t
    exact hA x hx
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hW hSub
  obtain ⟨r,hr,hBr⟩ := Metric.isOpen_iff.mp hU 0 (h0 rfl)
  let K := Icc (-r/2) (r/2) ×ˢ J
  have hK : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have hKW : K⊆W := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    apply hUV
    refine ⟨hBr ?_,hV hx⟩
    have hAbs : |t|≤r/2 := abs_le.mpr ⟨by linarith only [ht.1],ht.2⟩
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hAbs.trans_lt (half_lt_self hr)
  obtain ⟨ρ,hρ₀,hρ₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, ℝ×ℝ))
    hW.isClosed_compl hK (disjoint_left.2 fun z hz hKz => hz (hKW hKz)) (n := ⊤)
  have hρ : ContDiff ℝ shapeSmoothOrder ρ := contMDiff_iff_contDiff.mp ρ.contMDiff
  let R : ℝ×ℝ→ℝ := fun z => ρ z*P z
  have hR : ContDiff ℝ shapeSmoothOrder R := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hz : z∈W
    · exact hρ.contDiffAt.mul (show AnalyticAt ℝ P z from hz).contDiffAt
    · have he : R =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
        have hZh : ∀ᶠ y in 𝓝 z, ρ y=0 := (eventually_nhdsSet_iff_forall.mp hρ₀) z hz
        filter_upwards [hZh] with y hy
        change ρ y*P y=0
        rw [hy,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  let E : ℝ×ℝ→ℝ := fun z => (1/2)*(R z+R (z.1,-z.2))
  have hE : ContDiff ℝ shapeSmoothOrder E :=
    contDiff_const.mul (hR.add (hR.comp (contDiff_fst.prodMk contDiff_snd.neg)))
  have hEe (t : ℝ) : Function.Even (fun x => E (t,x)) := by
    intro x
    simp only [E,neg_neg]
    ring
  let H : ℝ×ℝ→ℝ := fun z => E z-F z.2-(E (z.1,0)-1)
  refine ⟨H,(hE.sub (hF.comp contDiff_snd)).sub
    ((hE.comp (contDiff_fst.prodMk contDiff_const)).sub contDiff_const),?_,?_,?_⟩
  · intro t x
    change E (t,-x)-F (-x)-(E (t,0)-1)=E (t,x)-F x-(E (t,0)-1)
    have he : E (t,-x)=E (t,x) := hEe t x
    rw [he,hFe x]
  · intro t
    simp [H,hF₀]
  have hNonzero : ∀ᶠ t in 𝓝 (0:ℝ), G t 0≠0 := by
    have hm : ({0}:Set ℝ)ᶜ ∈ 𝓝 (G 0 0) :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simp [h00])
    exact hG₀.tendsto.eventually hm
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos hr),hNonzero] with t ht hs
  have hAbs : |t|<r/2 := by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using ht
  have hTime : t∈Icc (-r/2) (r/2) :=
    ⟨by linarith only [(abs_lt.mp hAbs).1],hAbs.le.trans' (le_abs_self _)⟩
  have hRP (x : ℝ) (hx : x∈J) : R (t,x)=P (t,x) := by
    have hOn : ∀ᶠ y in 𝓝 (t,x), ρ y=1 := (eventually_nhdsSet_iff_forall.mp hρ₁) (t,x) ⟨hTime,hx⟩
    have hOne : ρ (t,x)=1 := Filter.EventuallyEq.eq_of_nhds hOn
    change ρ (t,x)*P (t,x)=P (t,x)
    rw [hOne,one_mul]
  have hEP (x : ℝ) (hx : x∈J) : E (t,x)=P (t,x) := by
    have hn : -x∈J := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have he : P (t,-x)=P (t,x) := by
      change G t (G t 0*(-x))/G t 0 = G t (G t 0*x)/G t 0
      rw [mul_neg,hGe t]
    change (1/2:ℝ)*(R (t,x)+R (t,-x))=P (t,x)
    rw [hRP x hx,hRP (-x) hn,he]
    ring
  have hp0 : P (t,0)=1 := by
    change G t (G t 0*0)/G t 0=1
    rw [mul_zero,div_self hs]
  intro x hx
  change E (t,x)-F x-(E (t,0)-1)=P (t,x)-F x
  rw [hEP x hx,hEP 0 (by norm_num [J]),hp0,sub_self,sub_zero]

/-- A time slice or any of its time derivatives has a normalized even
smooth representative whenever the jointly smooth displacement does. -/
def timeJetDirection (H : ℝ×ℝ→ℝ) (hH : ContDiff ℝ shapeSmoothOrder H)
    (hEven : ∀ t, Function.Even (fun x => H (t,x))) (hZero : ∀ t, H (t,0)=0)
    (i : ℕ) (t : ℝ) : oldSmoothEvenDirections := by
  refine ⟨fun x => iteratedDeriv i (fun s => H (s,x)) t,
    timeSlice_deriv_smooth_in_space hH i t,?_,?_⟩
  · intro x
    change iteratedDeriv i (fun s => H (s,-x)) t = iteratedDeriv i (fun s => H (s,x)) t
    rw [show (fun s => H (s,-x)) = fun s => H (s,x) from funext (fun s => hEven s x)]
  · simp_rw [hZero]
    simp

private theorem oldRealJetDense_norm_of_bound {m : ℕ} {h : oldSmoothEvenDirections} {B : ℝ}
    (hB : 0≤B) (hJ : FiniteJetBound m h.val (Icc (-1:ℝ) 1) B) :
    ‖oldRealJetDense m h‖ ≤ B :=
  (oldRealFullJet_norm_iff m h.val h.property.1 hB).2 hJ

/-- The actual signed family, after critical-value normalization, has a
single quadratic expansion with a cubic remainder in the completed jet norm. -/
theorem LanfordBranchSetup.signed_family_uniform_quadratic_jet
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q)
    (D : AnalyticQuadraticConjugateData F v b Φ) (m : ℕ) :
    let G := oddQuadraticConjugate F v Φ
    ∃ (H : ℝ×ℝ→ℝ) (hH : ContDiff ℝ shapeSmoothOrder H)
      (hEven : ∀ t, Function.Even (fun x => H (t,x))) (hZero : ∀ t, H (t,0)=0) (M : ℝ),
      let w := timeJetDirection H hH hEven hZero
      0≤M ∧ oldRealJetDense m (w 0 0)=0 ∧ oldRealJetDense m (w 1 0)=0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), EqOn (w 0 t).val
        (fun x => normalizeCriticalValue (G t) x-F x) (Icc (-1) 1)) ∧
      EqOn (w 2 0).val (normalizedMapTangent F (familySecondTimeJet G)) (Icc (-1) 1) ∧
      ∀ t : ℝ, |t|≤1 →
        ‖oldRealJetDense m (w 0 t) - (t^2/2) • oldRealJetDense m (w 2 0)‖ ≤ M*|t|^3 := by
  let G := oddQuadraticConjugate F v Φ
  let J := fun x => velocityBracket v b (F x)
  obtain ⟨O,_,hO,hA,_⟩ := D.open_chart
  have hA' (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
      AnalyticAt ℝ (fun z : ℝ×ℝ => G z.1 z.2) (0,x) := hA _ (hO ⟨rfl,hx⟩)
  have hCrit (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :=
    criticalNormalizedFamily_analytic_jet B.branch.smoothF B.branch.critical_value hA' D.jet hx
  have hG0 := D.jet 0 (by norm_num)
  obtain ⟨H,hH,hHe,hH0,hEq⟩ := exists_smooth_normalized_displacement B.branch.smoothF
    B.chart.evenF B.branch.critical_value D.even (fun x hx => (hCrit x hx).1)
    hG0.analytic.continuousAt (hG0.value.trans B.branch.critical_value)
  let w := fun t => timeJetDirection H hH hHe hH0 0 t
  let h₀ := timeJetDirection H hH hHe hH0 0 0
  let h₁ := timeJetDirection H hH hHe hH0 1 0
  let h := timeJetDirection H hH hHe hH0 2 0
  have hCase (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
      AnalyticScalarTwoJet (fun t => H (t,x)) 0 0 0 (normalizedMapTangent F J x) := by
    have hC := (hCrit x hx).2.add (AnalyticScalarTwoJet.const 0 (-F x))
    simp only [add_neg_cancel,add_zero] at hC
    apply hC.congr
    filter_upwards [hEq] with t ht
    change normalizeCriticalValue (G t) x + -F x = H (t,x)
    rw [← sub_eq_add_neg]
    exact (ht hx).symm
  have hJ : EqOn J (familySecondTimeJet G) (Icc (-1) 1) := fun x hx => (D.jet x hx).second.symm
  have h₀z : oldRealJetDense m h₀=0 := by
    refine (oldRealJetDense_eq_of_eqOn m h₀ 0 ?_).trans (map_zero (oldRealJetDense m))
    exact fun x hx => (hCase x hx).value
  have h₁z : oldRealJetDense m h₁=0 := by
    refine (oldRealJetDense_eq_of_eqOn m h₁ 0 ?_).trans (map_zero (oldRealJetDense m))
    intro x hx
    change iteratedDeriv 1 (fun s => H (s,x)) 0=0
    rw [iteratedDeriv_one]
    exact (hCase x hx).first
  obtain ⟨M,hM,hRem⟩ := uniform_slice_quadratic_remainder hH m
  refine ⟨H,hH,hHe,hH0,M,hM,h₀z,h₁z,hEq,?_,fun t ht => ?_⟩
  · intro x hx
    change iteratedDeriv 2 (fun s => H (s,x)) 0=_
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
    exact (hCase x hx).second.trans (normalizedMapTangent_on_old hJ hx)
  · let w' : oldSmoothEvenDirections := w t-(h₀+t • h₁+(t^2/2) • h)
    have hw' : ‖oldRealJetDense m w'‖ ≤ M*|t|^3 := by
      apply oldRealJetDense_norm_of_bound (mul_nonneg hM (pow_nonneg (abs_nonneg t) 3))
      have he : w'.val = fun x => H (t,x)-(H (0,x)+
          t*deriv (fun s => H (s,x)) 0+(t^2/2)*iteratedDeriv 2 (fun s => H (s,x)) 0) := by
        funext x
        change H (t,x)-(H (0,x)+t*iteratedDeriv 1 (fun s => H (s,x)) 0+
          (t^2/2)*iteratedDeriv 2 (fun s => H (s,x)) 0)=_
        rw [iteratedDeriv_one]
      rw [he]
      exact hRem t ht
    simpa only [w',map_sub,map_add,map_smul,h₀z,h₁z,smul_zero,add_zero,zero_add] using hw'

#print axioms exists_smooth_normalized_displacement
#print axioms LanfordBranchSetup.signed_family_uniform_quadratic_jet
end
end FeigenbaumTangency
