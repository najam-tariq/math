import NT.DynamicalSystems.AutonomousAttractor.ResponseSectionEmpirical
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductLyapunovVolume

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

open ResponseTriangular

variable (p : Parameter) (i : SmoothResponseChoice) (d : ClockDenominators)
  (line : UnitAddCircle→UnitAddCircle)

local notation "μ₀" => ClockDenominators.sectionHaar
local notation "L" => invariantSectionLift p i line
local notation "R" => ClockDenominators.sectionRotation d (Prod.fst p)
local notation "E" => sectionReturn p d.beta i
local notation "D₀" => sectionBaseHomeomorph p d.beta

/-- The input from pointwise ergodic theory on the rotation, tested by
the measurable graph lifts of all bounded continuous section observables. -/
def RotationGraphEmpirical (a : RotationBase) : Prop :=
  ∀ f : SectionState→ℝ, Continuous f → (∃ A : ℝ, ∀ z, |f z|≤A) →
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (L ((R^[j]) a)))/(n:ℝ)) atTop
      (𝓝 (∫ b, f (L b) ∂μ₀))

variable (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hR : ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p d.beta i d.strict c hB hR
local notation "D" => sourceResponseClock p d c hB hR

include c hB hR in
theorem invariantSectionLift_ae_nat_iterates
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2) :
    ∀ᵐ a ∂μ₀, ∀ n : ℕ, L ((R^[n]) a)=(E^[n]) (L a) := by
  have hBase : MeasurePreserving (D).base μ₀ μ₀ := d.sectionRotation_measurePreserving p.1
  have hReturn : ∀ᵐ a ∂μ₀, L ((D).base a)=(C).base (L a) :=
    invariantSectionLift_ae_return p i d line hCov
  filter_upwards [(D).ae_iterate_semiconj C L hBase hReturn] with a ha n
  have hSource : (D).iterate (n:ℤ) a=(R^[n]) a := by
    simp only [RoofClock.iterate,zpow_natCast,Equiv.Perm.coe_pow]
    rfl
  have h := ha (n:ℤ)
  rwa [hSource,responseClock_iterate_nat] at h

/-- The orbit of a section point whose fiber is outside the stable line
tracks the actual invariant section graph. The determinant estimate
turns the positive norm rates of its line and the unstable line into
convergence in the literal torus metric. -/
theorem sectionEmpiricalLimit_of_split_tracking (q : SectionState)
    {u s : ℂ} (hu : u≠0) (hs : s≠0) (hW : wedge u s≠0)
    (hU : circleLine u hu=line q.1.1) (hAway : q.2.1≠circleLine s hs)
    {Lu Ls : ℝ} (hLu : 0<Lu) (hLs : Ls<0)
    (huG : growthLimit p q.1.1 u Lu) (hsG : growthLimit p q.1.1 s Ls)
    (hCov : ∀ n : ℕ, L ((R^[n]) (q.1.2,q.1.1))=(E^[n]) (L (q.1.2,q.1.1)))
    (hEmp : RotationGraphEmpirical p i d line (q.1.2,q.1.1)) :
    SectionEmpiricalLimit p i d line c hB hR q := by
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective q.2.1
  let v := unitVector r
  have hv : v≠0 := unitVector_ne r
  have hvLine : circleLine v hv=q.2.1 := (circleLine_unitVector r).trans hr
  have hvG : growthLimit p q.1.1 v Lu :=
    growthLimit_of_split_away_from_stable p q.1.1 hu hs hv hW (hvLine ▸ hAway) hLu hLs huG hsG
  let a : RotationBase := (q.1.2,q.1.1)
  let b := sectionBaseRead (L a)
  have hNear : Tendsto (fun n : ℕ =>
      dist (((baseReturn p)^[n]) (sectionBaseRead q).1) (((baseReturn p)^[n]) b.1)) atTop (𝓝 0) := by
    obtain ⟨K,hK,hClose⟩ := exponential_pair_of_growth p q.1.1 v u hv hu
      (half_lt_self hLu) (half_lt_self hLu) hvG huG
    have hExp : Real.exp (-(2:ℝ)*(Lu/2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hExp).const_mul K
    rw [mul_zero] at hh
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hh
    refine Eventually.of_forall fun n => ?_
    change dist (((baseReturn p)^[n]) (q.1.1,q.2.1))
      (((baseReturn p)^[n]) (q.1.1,line q.1.1))≤_
    simpa only [hvLine,hU] using hClose n
  have hGraph (n : ℕ) : sectionGraphPoint p i ((D₀^[n]) b)=L ((R^[n]) a) := by
    change sectionGraphPoint p i ((D₀^[n]) (sectionBaseRead (L a)))=_
    rw [← sectionBaseRead_iterate,← hCov n]
    rfl
  intro f hf hBnd
  have h := hEmp f hf hBnd
  simp only [responseClock_iterate_nat]
  apply section_cesaro_of_graph_tracking p d.beta i q b rfl hNear f hf
  simpa only [hGraph] using h

/-- Real coordinate pairs carry null sets of the two Haar phases to
null sets; the coordinate order in the rotation is clock then base. -/
theorem rotationRead_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (fun a : ℝ×ℝ => ((a.2:UnitAddCircle),(a.1:UnitAddCircle)))
      (volume : Measure (ℝ×ℝ)) μ₀ := by
  have h := MeasureTheory.QuasiMeasurePreserving.prodMap
    unitCircle_real_quasiMeasurePreserving unitCircle_real_quasiMeasurePreserving
  exact h.comp (Measure.measurePreserving_swap
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving

/-- The two measurable line fields and their splitting estimates, plus
the pointwise rotation input, suffice for the exact section empirical
limit on Lebesgue almost every real initial section point. -/
theorem sectionEmpiricalLimit_ae_of_split (stable : UnitAddCircle→UnitAddCircle)
    (hStable : Measurable stable)
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2)
    (hSplit : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      ∃ (u s : ℂ) (hu : u≠0) (hs : s≠0) (Lu Ls : ℝ),
        wedge u s≠0 ∧ circleLine u hu=line θ ∧ circleLine s hs=stable θ ∧
        0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls)
    (hEmp : ∀ᵐ a ∂μ₀, RotationGraphEmpirical p i d line a) :
    ∀ᵐ q ∂(volume : Measure V), SectionEmpiricalLimit p i d line c hB hR (reduceSection q) := by
  let μR : Measure ℝ := volume
  let phase (a : ℝ×ℝ) : RotationBase := ((a.2:UnitAddCircle),(a.1:UnitAddCircle))
  let away (q : V) : Prop := (q.2.1:UnitAddCircle)≠stable (q.1.1:UnitAddCircle)
  have hMP : Measure.QuasiMeasurePreserving (Prod.fst : V→(ℝ×ℝ))
      (volume : Measure V) (volume : Measure (ℝ×ℝ)) := Measure.quasiMeasurePreserving_fst
  have hPhase : Measure.QuasiMeasurePreserving (phase ∘ Prod.fst) (volume : Measure V) μ₀ :=
    rotationRead_quasiMeasurePreserving.comp hMP
  have hBase : Measure.QuasiMeasurePreserving (fun q : V => (q.1.1:UnitAddCircle))
      (volume : Measure V) (volume : Measure UnitAddCircle) := MeasureTheory.QuasiMeasurePreserving.snd hPhase
  have hAway : ∀ᵐ q ∂(volume : Measure V), away q := by
    have hfst : Measurable (fun q : V => q.1.1) := measurable_fst.fst
    have hsnd : Measurable (fun q : V => q.2.1) := measurable_snd.fst
    have hc : Continuous (fun r : ℝ => (r:UnitAddCircle)) := AddCircle.continuous_mk' (1:ℝ)
    have hset : MeasurableSet {q : V | away q} :=
      (measurableSet_eq_fun (hc.measurable.comp hsnd) (hStable.comp (hc.measurable.comp hfst))).compl
    change ∀ᵐ q ∂((μR.prod μR).prod (μR.prod μR)), away q
    apply (Measure.ae_prod_iff_ae_ae hset).2
    apply Eventually.of_forall
    intro a
    have hMP' : Measure.QuasiMeasurePreserving (Prod.fst : ℝ×ℝ→ℝ) (μR.prod μR) μR :=
      Measure.quasiMeasurePreserving_fst
    exact hMP'.ae (volume_ae_avoids_line (stable (a.1:UnitAddCircle)))
  filter_upwards [hPhase.ae hEmp,hPhase.ae (invariantSectionLift_ae_nat_iterates p i d line c hB hR hCov),
    hBase.ae hSplit,hAway] with q hEq hInv hS hA
  obtain ⟨u,s,hu,hs,Lu,Ls,hW,hU,hS,hLu,hLs,huG,hsG⟩ := hS
  have hA' : (reduceSection q).2.1≠circleLine s hs := by rw [hS]; exact hA
  exact sectionEmpiricalLimit_of_split_tracking p i d line c hB hR (reduceSection q) hu hs hW
    hU hA' hLu hLs huG hsG hInv hEq

#print axioms sectionEmpiricalLimit_of_split_tracking
#print axioms sectionEmpiricalLimit_ae_of_split

end
end AutonomousStrange.BaseProjective
