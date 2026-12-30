import NT.Analysis.CrackSupport.RefitODE

open Set Filter MeasureTheory
open scoped Interval Topology

namespace MumfordShah
noncomputable section

/-- Finite-energy differentiable fit on one intact interval, with its two
one-sided endpoint values. No continuity of its derivative at or between
the endpoints is required. -/
structure SegmentFit (a b : ℝ) where
  f : ℝ → ℝ
  d : ℝ → ℝ
  cont : ContinuousOn f (Icc a b)
  derivative : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x
  d_int : IntervalIntegrable d volume a b
  sq_int : IntervalIntegrable (fun x => (d x)^2) volume a b

def Piece.segment (u : Piece) (a b : ℝ) : SegmentFit a b where
  f := u.f
  d := u.d
  cont := u.continuous.continuousOn
  derivative x _ := u.derivative x
  d_int := u.continuous_d.intervalIntegrable _ _
  sq_int := (u.continuous_d.pow 2).intervalIntegrable _ _

theorem intervalIntegrable_subsegment {q : ℝ → ℝ} {a b x y : ℝ} (hab : a ≤ b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : IntervalIntegrable q volume a b) :
    IntervalIntegrable q volume x y := by
  have hI : IntegrableOn q (Icc a b) volume := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp h
  refine ((hI.mono_set ?_) : IntegrableOn q (uIcc x y)).intervalIntegrable
  exact uIcc_subset_Icc hx hy

/-- Restrict a finite-energy fit and its actual derivative to a closed
subinterval. The differentiation hypothesis is needed only inside it. -/
def SegmentFit.restrict {a b x y : ℝ} (v : SegmentFit a b) (hab : a≤b)
    (hx : a≤x) (hxy : x≤y) (hy : y≤b) : SegmentFit x y where
  f := v.f
  d := v.d
  cont := v.cont.mono (Icc_subset_Icc hx hy)
  derivative z hz := v.derivative z (Ioo_subset_Ioo hx hy hz)
  d_int := intervalIntegrable_subsegment hab ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ v.d_int
  sq_int := intervalIntegrable_subsegment hab ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ v.sq_int

/-- A differentiable fit on an open segment with integrable derivative
and finite bulk derivative energy has the required endpoint representatives.
This constructs them from an integral without assuming endpoint traces. -/
theorem SegmentFit.of_open {a b : ℝ} (hab : a<b) {f d : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hI : IntervalIntegrable d volume a b) (hS : IntervalIntegrable (fun x => (d x)^2) volume a b) :
    ∃ v : SegmentFit a b, EqOn v.f f (Ioo a b) ∧ v.d = d ∧
      Tendsto f (𝓝[Ioo a b] a) (𝓝 (v.f a)) ∧ Tendsto f (𝓝[Ioo a b] b) (𝓝 (v.f b)) := by
  let m := (a+b)/2
  have hm : m ∈ Ioo a b := by
    constructor <;> dsimp [m] <;> linarith only [hab]
  let F (x : ℝ) := f m + ∫ t in m..x, d t
  have hF : ContinuousOn F (Icc a b) := by
    have hmu : m ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hm
    have he := intervalIntegral.continuousOn_primitive_interval' hI hmu
    rw [uIcc_of_le hab.le] at he
    exact continuousOn_const.add he
  have heq : EqOn F f (Ioo a b) := by
    intro x hx
    have hi := intervalIntegrable_subsegment hab.le (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self hx) hI
    have hsub : uIcc m x ⊆ Ioo a b := by
      intro t ht
      exact ⟨(lt_min hm.1 hx.1).trans_le ht.1, ht.2.trans_lt (max_lt hm.2 hx.2)⟩
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub ht)) hi
    dsimp only [F]
    rw [he]
    ring
  have hFd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (d x) x := by
    have hn : ∀ᶠ y in 𝓝 x, y ∈ Ioo a b := isOpen_Ioo.mem_nhds hx
    exact (hd x hx).congr_of_eventuallyEq (hn.mono heq)
  let v : SegmentFit a b := ⟨F,d,hF,hFd,hI,hS⟩
  refine ⟨v,heq,rfl,?_ ,?_⟩
  · have hc : Tendsto F (𝓝[Ioo a b] a) (𝓝 (F a)) :=
      (hF a ⟨le_rfl,hab.le⟩).mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
    exact hc.congr' (eventually_mem_nhdsWithin.mono fun x hx => heq hx)
  · have hc : Tendsto F (𝓝[Ioo a b] b) (𝓝 (F b)) :=
      (hF b ⟨hab.le,le_rfl⟩).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)
    exact hc.congr' (eventually_mem_nhdsWithin.mono fun x hx => heq hx)

def SegmentFit.bulk {a b : ℝ} (v : SegmentFit a b) (μ : ℝ) (G : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, (v.d t)^2 + μ^2*(v.f t-G t)^2

def SegmentFit.excessDensity {a b : ℝ} (v : SegmentFit a b) (μ : ℝ) (u : Piece) (t : ℝ) : ℝ :=
  (v.d t-u.d t)^2 + μ^2*(v.f t-u.f t)^2

theorem SegmentFit.value_error_integrable {a b : ℝ} (hab : a ≤ b)
    (v : SegmentFit a b) {u : ℝ → ℝ} (hu : Continuous u) :
    IntervalIntegrable (fun t => (v.f t-u t)^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (v.cont.sub hu.continuousOn).pow 2

private theorem SegmentFit.derivative_error_integrable {a b : ℝ}
    (v : SegmentFit a b) (u : Piece) :
    IntervalIntegrable (fun t => (v.d t-u.d t)^2) volume a b := by
  have he : (fun t => (v.d t-u.d t)^2) = fun t => (v.d t)^2 + (u.d t)^2 - 2*(v.d t*u.d t) := by
    funext t
    ring
  rw [he]
  exact (v.sq_int.add ((u.continuous_d.pow 2).intervalIntegrable _ _)).sub
    ((v.d_int.mul_continuousOn u.continuous_d.continuousOn).const_mul 2)

theorem SegmentFit.value_error_le_excess {a b μ : ℝ} (hab : a ≤ b)
    (v : SegmentFit a b) (u : Piece) :
    μ^2 * (∫ t in a..b, (v.f t-u.f t)^2) ≤ ∫ t in a..b, v.excessDensity μ u t := by
  unfold SegmentFit.excessDensity
  rw [intervalIntegral.integral_add (v.derivative_error_integrable u)
    ((v.value_error_integrable hab u.continuous).const_mul (μ^2)),intervalIntegral.integral_const_mul]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall hab fun t => sq_nonneg _)

/-- Exact fitted bulk excess against a general finite-energy fit, with the
boundary flux retained. This applies before or after a seam is identified. -/
theorem SegmentFit.bulk_sub_refit {a b μ : ℝ} (hab : a ≤ b) {G : ℝ → ℝ} (hG : Continuous G)
    (v : SegmentFit a b) {u : Piece} (hu : Fitted μ G u a b) :
    v.bulk μ G - MumfordShah.bulk μ a b G u = (∫ t in a..b, v.excessDensity μ u t) +
      2*(u.d b*(v.f b-u.f b)-u.d a*(v.f a-u.f a)) := by
  let A (t : ℝ) := (u.d t)^2 + μ^2*(u.f t-G t)^2
  let w (t : ℝ) := v.f t-u.f t
  let dw (t : ℝ) := v.d t-u.d t
  let C (t : ℝ) := μ^2*(u.f t-G t)*w t + u.d t*dw t
  have hA : IntervalIntegrable A volume a b := (bulk_continuous μ G hG u).intervalIntegrable _ _
  have hw : ContinuousOn w (Icc a b) := v.cont.sub u.continuous.continuousOn
  have hwU : ContinuousOn w (uIcc a b) := by rwa [uIcc_of_le hab]
  have hdu : Continuous u.d := u.continuous_d
  have hdw : IntervalIntegrable dw volume a b := v.d_int.sub (hdu.intervalIntegrable _ _)
  have hB : IntervalIntegrable (v.excessDensity μ u) volume a b :=
    (v.derivative_error_integrable u).add ((v.value_error_integrable hab u.continuous).const_mul (μ^2))
  have hC : IntervalIntegrable C volume a b :=
    (((continuousOn_const.mul ((u.continuous.sub hG).continuousOn)).mul hwU).intervalIntegrable).add
      (hdw.continuousOn_mul hdu.continuousOn)
  have hFTC : (∫ t in a..b, C t) = u.d b*w b-u.d a*w a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hdu.continuousOn.mul hw) _ hC
    intro x hx
    have wf := (v.derivative x hx).sub (u.derivative x)
    have udf := hu x (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx)
    exact udf.mul wf
  unfold SegmentFit.bulk MumfordShah.bulk
  change (∫ t in a..b, (v.d t)^2+μ^2*(v.f t-G t)^2)-(∫ t in a..b, A t) = _
  have hh : (fun t => (v.d t)^2+μ^2*(v.f t-G t)^2) = fun t => A t + v.excessDensity μ u t + 2*C t := by
    funext t
    dsimp [A,SegmentFit.excessDensity,C,w,dw]
    ring
  rw [hh, intervalIntegral.integral_add (hA.add hB) (hC.const_mul 2),
    intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul, hFTC]
  ring

theorem SegmentFit.nonneg_excess {a b μ : ℝ} (hab : a ≤ b) (v : SegmentFit a b) (u : Piece) :
    0 ≤ ∫ t in a..b, v.excessDensity μ u t := by
  apply intervalIntegral.integral_nonneg_of_forall hab
  intro t; unfold SegmentFit.excessDensity; positivity

/-- Neumann fitting minimizes the real interval bulk energy over all
finite-energy segments in the stated class, with an exact quadratic gap. -/
theorem neumannRefit_weak_excess {μ a b : ℝ} (hμ : 0<μ) (hab : a<b)
    {G : ℝ → ℝ} (hG : Continuous G) (v : SegmentFit a b) :
    v.bulk μ G - bulk μ a b G (neumannRefit μ a b G hG) =
      ∫ t in a..b, v.excessDensity μ (neumannRefit μ a b G hG) t := by
  have h := v.bulk_sub_refit hab.le hG (neumannRefit_fitted μ a b hG)
  obtain ⟨ha,hb⟩ := neumannRefit_endpoints hμ hab hG
  simpa only [ha,hb,zero_mul,sub_self,mul_zero,add_zero] using h

theorem neumannRefit_minimizes_weak {μ a b : ℝ} (hμ : 0<μ) (hab : a<b)
    {G : ℝ → ℝ} (hG : Continuous G) (v : SegmentFit a b) :
    bulk μ a b G (neumannRefit μ a b G hG) ≤ v.bulk μ G := by
  have h := neumannRefit_weak_excess hμ hab hG v
  exact sub_nonneg.mp (h.symm ▸ v.nonneg_excess hab.le _)

/-- The twisted competitor has the same two seam traces up to the specified
shift. The periodic slope thus cancels the seam term in the weak identity. -/
theorem twistedRefit_weak_excess {μ a b Δ : ℝ} (hμ : 0<μ) (hab : a<b)
    {G : ℝ → ℝ} (hG : Continuous G) (v : SegmentFit a b) (hΔ : v.f b-v.f a=Δ) :
    v.bulk μ G - bulk μ a b G (twistedRefit μ a b Δ G hG) =
      ∫ t in a..b, v.excessDensity μ (twistedRefit μ a b Δ G hG) t := by
  let u := twistedRefit μ a b Δ G hG
  have h := v.bulk_sub_refit hab.le hG (twistedRefit_fitted μ a b Δ hG)
  obtain ⟨hval,hd⟩ := twistedRefit_endpoints hμ hab Δ hG
  have he : v.f b-u.f b=v.f a-u.f a := by change u.f b-u.f a=Δ at hval; linarith only [hval,hΔ]
  change _ = _ + 2*(u.d b*(v.f b-u.f b) - u.d a*(v.f a-u.f a)) at h
  change u.d b = u.d a at hd
  rw [he,hd,sub_self,mul_zero,add_zero] at h
  exact h

theorem twistedRefit_minimizes_weak {μ a b Δ : ℝ} (hμ : 0<μ) (hab : a<b)
    {G : ℝ → ℝ} (hG : Continuous G) (v : SegmentFit a b) (hΔ : v.f b-v.f a=Δ) :
    bulk μ a b G (twistedRefit μ a b Δ G hG) ≤ v.bulk μ G := by
  have h := twistedRefit_weak_excess hμ hab hG v hΔ
  exact sub_nonneg.mp (h.symm ▸ v.nonneg_excess hab.le _)

#print axioms SegmentFit.of_open
#print axioms SegmentFit.bulk_sub_refit
#print axioms neumannRefit_weak_excess
#print axioms twistedRefit_weak_excess

end
end MumfordShah
