import Witness.RegularSquareChart
import Witness.MultiplicativeCoordinate

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology Interval
noncomputable section

/-- Extend the reciprocal speed as a positive smooth function
that is one outside a bounded interval, preserving it on an
open collar of the physical interval. -/
theorem positive_reciprocal_speed_extension {w : ℝ → ℝ} {lo hi : ℝ} (hI : lo ≤ hi)
    (hw : ContDiff ℝ shapeSmoothOrder w) (hPos : ∀ x ∈ Icc lo hi, 0 < w x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder g ∧ (∀ x, 0 < g x) ∧
      ∃ ε > 0, EqOn g (fun x => (w x)⁻¹) (Icc (lo-ε) (hi+ε)) ∧
        EqOn g 1 (Ioo (lo-2*ε) (hi+2*ε))ᶜ := by
  let G := {x : ℝ | 0 < w x}
  have hGo : IsOpen G := isOpen_lt continuous_const hw.continuous
  obtain ⟨δ,hδ,hG⟩ := isCompact_Icc.exists_thickening_subset_open hGo hPos
  let J := Icc (lo-δ/2) (hi+δ/2)
  let O := Ioo (lo-δ) (hi+δ)
  have hJO : J ⊆ O := by
    intro x hx
    exact ⟨by linarith only [hx.1,hδ],by linarith only [hx.2,hδ]⟩
  have hJlo : lo∈J := ⟨by linarith only [hδ],by linarith only [hI,hδ]⟩
  have hOG : O ⊆ G := by
    intro x hx
    apply hG (Metric.mem_thickening_iff.mpr ?_)
    by_cases hl : x < lo
    · exact ⟨lo,⟨le_rfl,hI⟩,by
        rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hl)]
        linarith only [hx.1]⟩
    · by_cases hh : hi < x
      · exact ⟨hi,⟨hI,le_rfl⟩,by
          rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hh)]
          linarith only [hx.2]⟩
      · exact ⟨x,⟨le_of_not_gt hl,le_of_not_gt hh⟩,by simpa using hδ⟩
  obtain ⟨ρ,hρ,_,hρO,hρRange,hρJ⟩ := exists_interval_plateau isCompact_Icc ⟨lo,hJlo⟩ hJO
  let g := fun x => ρ x*(w x)⁻¹+(1-ρ x)
  have hg : ContDiff ℝ shapeSmoothOrder g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport ρ
    · have hp : 0 < w x := hOG (hρO hx)
      exact (hρ.contDiffAt.mul (hw.contDiffAt.inv hp.ne')).add (contDiffAt_const.sub hρ.contDiffAt)
    · have he : g =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hx] with z hz
        have h0 : ρ z=0 := notMem_support.mp (fun hh => hz (subset_tsupport ρ hh))
        simp [g,h0]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hgPos (x : ℝ) : 0 < g x := by
    rcases eq_or_lt_of_le (hρRange x).1 with hz|hp
    · simp [g,←hz]
    · have hwx : 0 < w x := hOG (hρO (subset_tsupport ρ hp.ne'))
      exact add_pos_of_pos_of_nonneg (mul_pos hp (inv_pos.mpr hwx)) (sub_nonneg.mpr (hρRange x).2)
  refine ⟨g,hg,hgPos,δ/2,half_pos hδ,?_,?_⟩
  · intro x hx
    have hh : ρ x=1 := hρJ hx
    simp [g,hh]
  · intro x hx
    have ho : x∉O := by
      have hδeq : 2*(δ/2)=δ := by ring
      simpa only [O,hδeq] using hx
    have h0 : ρ x=0 := notMem_support.mp fun h => ho (hρO (subset_tsupport ρ h))
    simp [g,h0]

/-- A smooth, increasing translation coordinate through one,
with its associated jointly smooth time map. On a collar
of the physical interval the time map solves the original
positive scalar velocity equation for a short time. -/
structure PositiveVelocityFlow (w : ℝ → ℝ) (lo hi : ℝ) (P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) : Prop where
  primitive_smooth : ContDiff ℝ shapeSmoothOrder P
  primitive_mono : StrictMono P
  primitive_deriv_pos : ∀ x, 0 < deriv P x
  primitive_at_one : P 1=0
  primitive_deriv_on : ∀ x∈Icc lo hi, deriv P x=(w x)⁻¹
  primitive_deriv_near : ∃ ε > 0, EqOn (deriv P) (fun x => (w x)⁻¹) (Icc (lo-ε) (hi+ε))
  smooth : ContDiff ℝ shapeSmoothOrder (fun z : ℝ×ℝ => Φ z.1 z.2)
  translates : ∀ t x, P (Φ t x)=P x+t
  zero_time : ∀ x, Φ 0 x=x
  add_time : ∀ s t x, Φ (s+t) x=Φ s (Φ t x)
  solves_locally : ∃ η > 0, ∀ x∈Icc lo hi, ∀ t∈Ioo (-η) η,
    HasDerivAt (fun α => Φ α x) (w (Φ t x)) t

/-- Construct the actual time map by integrating the
reciprocal speed and translating in the resulting primitive. -/
theorem exists_positive_velocity_flow {w : ℝ → ℝ} {lo hi : ℝ} (hI : lo ≤ hi)
    (hw : ContDiff ℝ shapeSmoothOrder w) (hPos : ∀ x∈Icc lo hi, 0 < w x) :
    ∃ P Φ, PositiveVelocityFlow w lo hi P Φ := by
  obtain ⟨g,hg,hgp,ε,hε,hEq,hTail⟩ := positive_reciprocal_speed_extension hI hw hPos
  let P := fun x => ∫ y in 1..x, g y
  have hG := hg.continuous
  have hPd (x : ℝ) : HasDerivAt P (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hDer : deriv P = g := funext fun x => (hPd x).deriv
  have hPs : ContDiff ℝ shapeSmoothOrder P := by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun x => (hPd x).differentiableAt, hDer.symm ▸ hg⟩
  have hPPos (x : ℝ) : 0 < deriv P x := by rw [hDer]; exact hgp _
  have hMono := strictMono_of_deriv_pos hPPos
  let l := lo-2*ε
  let r := hi+2*ε
  have hlr : l ≤ r := by dsimp [l,r]; linarith only [hI,hε]
  have hPadd (a b : ℝ) :
      P a+(∫ y in a..b, g y) = P b :=
    intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
  have hPleft (x : ℝ) (hx : x ≤ l) : P x = P l + (x-l) := by
    have he : EqOn g 1 (uIcc l x) := fun y hy => hTail (fun ho =>
      (not_lt_of_ge ((uIcc_subset_Icc ⟨hx,le_rfl⟩ ⟨le_rfl,hx⟩ hy).2)) ho.1)
    have hh := hPadd l x
    rw [intervalIntegral.integral_congr he] at hh
    change P l+(∫ _ in l..x, (1:ℝ))=P x at hh
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hh
    exact hh.symm
  have hPright (x : ℝ) (hx : r ≤ x) : P x = P r + (x-r) := by
    have he : EqOn g 1 (uIcc r x) := fun y hy => hTail (fun ho =>
      (not_lt_of_ge ((uIcc_subset_Icc ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hy).1)) ho.2)
    have hh := hPadd r x
    rw [intervalIntegral.integral_congr he] at hh
    change P r+(∫ _ in r..x, (1:ℝ))=P x at hh
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hh
    exact hh.symm
  have hSurj : Surjective P := by
    intro y
    let u := min l (l+y-P l)
    let v := max r (r+y-P r)
    have hu : u ≤ l := min_le_left _ _
    have hv : r ≤ v := le_max_left _ _
    have hUL : P u ≤ y := by
      rw [hPleft u hu]
      have hh : u ≤ l+y-P l := min_le_right _ _
      linarith only [hh]
    have hVR : y ≤ P v := by
      rw [hPright v hv]
      have hh : r+y-P r ≤ v := le_max_right _ _
      linarith only [hh]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (hu.trans (hlr.trans hv))
      hPs.continuous.continuousOn ⟨hUL,hVR⟩
    exact ⟨x,hx⟩
  let Q := invFun P
  have hLeft : LeftInverse Q P := leftInverse_invFun hMono.injective
  have hRight : RightInverse Q P := rightInverse_invFun hSurj
  have hQs : ContDiff ℝ shapeSmoothOrder Q := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    obtain ⟨x,rfl⟩ := hSurj y
    exact contDiffAt_invFun_of_deriv_ne hMono.injective hPs.contDiffAt
      (by simp [shapeSmoothOrder]) (hPPos x).ne'
  have hQd (y : ℝ) : HasDerivAt Q (g (Q y))⁻¹ y := by
    have hd := (hQs.differentiable (by simp [shapeSmoothOrder]) y).hasDerivAt
    have hc := (hPd (Q y)).comp y hd
    have hComp : P ∘ Q = id := funext hRight
    rw [hComp] at hc
    have he : g (Q y) * deriv Q y=1 := hc.unique (hasDerivAt_id y)
    have hh : deriv Q y = (g (Q y))⁻¹ := by
      apply mul_left_cancel₀ (hgp (Q y)).ne'
      rwa [mul_inv_cancel₀ (hgp (Q y)).ne']
    rwa [hh] at hd
  let Φ := fun t x => Q (P x+t)
  have hΦt (t x : ℝ) : HasDerivAt (fun s => Φ s x) (g (Φ t x))⁻¹ t := by
    have hAdd : HasDerivAt (fun s : ℝ => P x+s) 1 t := (hasDerivAt_id t).const_add (P x)
    simpa only [Φ, mul_one] using (hQd (P x+t)).comp t hAdd
  have hTrans (t x : ℝ) : P (Φ t x)=P x+t := hRight _
  have hZero (x : ℝ) : Φ 0 x=x := by simp [Φ,hLeft x]
  have hΦs : ContDiff ℝ shapeSmoothOrder (fun z : ℝ×ℝ => Φ z.1 z.2) :=
    hQs.comp ((hPs.comp contDiff_snd).add contDiff_fst)
  have hNearDer : EqOn (deriv P) (fun x => (w x)⁻¹) (Icc (lo-ε) (hi+ε)) := hDer.symm ▸ hEq
  refine ⟨P,Φ,⟨hPs,hMono,hPPos,by simp [P],?_,⟨ε,hε,hNearDer⟩,hΦs,hTrans,hZero,?_,?_⟩⟩
  · intro x hx
    rw [hDer]
    exact hEq ⟨by linarith only [hx.1,hε],by linarith only [hx.2,hε]⟩
  · intro s t x
    apply hMono.injective
    rw [hTrans,hTrans,hTrans]
    ring
  · let U := (fun z : ℝ×ℝ => Φ z.1 z.2) ⁻¹' Ioo (lo-ε) (hi+ε)
    have hU : IsOpen U := isOpen_Ioo.preimage hΦs.continuous
    have hUI : ({0}:Set ℝ) ×ˢ Icc lo hi ⊆ U := by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      have ht' : t=0 := ht
      change Φ t x ∈ Ioo (lo-ε) (hi+ε)
      rw [ht',hZero]
      exact ⟨by linarith only [hx.1,hε],by linarith only [hx.2,hε]⟩
    obtain ⟨A,B,hA,_,h0,hB,hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hU hUI
    obtain ⟨η,hη,hηA⟩ := Metric.isOpen_iff.mp hA 0 (h0 (mem_singleton _))
    refine ⟨η,hη,fun x hx t ht => ?_⟩
    have htBall : t ∈ Metric.ball 0 η := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ht
    have hNear : Φ t x ∈ Ioo (lo-ε) (hi+ε) :=
      hAB (show (t,x) ∈ A ×ˢ B from ⟨hηA htBall,hB hx⟩)
    have h := hΦt t x
    rw [hEq (Ioo_subset_Icc_self hNear),inv_inv] at h
    exact h

/-- The velocity of the selected odd direction has a
constructed time map on its whole physical interval. -/
theorem PositiveOddDirection.exists_velocity_flow
    {F ψ v b : ℝ → ℝ} {lo hi : ℝ} (hI : lo ≤ hi)
    (D : PositiveOddDirection F ψ (Icc lo hi) v b) :
    ∃ P Φ, PositiveVelocityFlow (v-b) lo hi P Φ :=
  exists_positive_velocity_flow hI (D.smooth_v.sub D.smooth_b) D.positive

/-- With the constructed flow, the equality that realizes
literal multiplication holds at the actual time-map image. -/
theorem PositiveVelocityFlow.realizes_multiplier
    {w P : ℝ → ℝ} {lo hi : ℝ} {Φ : ℝ → ℝ → ℝ} (H : PositiveVelocityFlow w lo hi P Φ)
    (F f : ℝ → ℝ) {pStar eps pValue x : ℝ} (hp : 0<pStar) (heps : eps≠0) (hm : 0<pValue)
    (hShape : f (embedding P pStar eps x)=embedding P pStar eps (F x)/pStar) :
    embedding P pStar eps (Φ (eps*Real.log (pValue/pStar)) (F x))
      = pValue*f (embedding P pStar eps x) :=
  literal_multiplication_at_point P F f hp heps hm hShape (H.translates _ _)

#print axioms positive_reciprocal_speed_extension
#print axioms exists_positive_velocity_flow
#print axioms PositiveVelocityFlow.realizes_multiplier
#print axioms PositiveOddDirection.exists_velocity_flow

end
end FeigenbaumTangency
