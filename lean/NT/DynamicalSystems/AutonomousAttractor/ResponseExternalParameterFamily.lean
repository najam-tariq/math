import NT.DynamicalSystems.AutonomousAttractor.ResponseParameterField
import NT.DynamicalSystems.AutonomousAttractor.ResponseCompleteProductFlow
import NT.DynamicalSystems.AutonomousAttractor.AutonomousPositiveParameterCylinder

namespace AutonomousStrange.BaseProjective

open Function Filter Set Topology IsManifold MeasureTheory
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

abbrev ExternalFlowParameters := RealParameter×ℝ

def externalLogParameters (z : ExternalFlowParameters) : LogFlowParameters :=
  ((z.1.1,Real.log z.1.2.1,z.1.2.2),z.2)

def externalParameterDomain (ε : ℝ) : Set ExternalFlowParameters :=
  {z | 0<z.1.2.1 ∧ z.2∈Ioo (0:ℝ) ε}

theorem externalParameterDomain_open (ε : ℝ) : IsOpen (externalParameterDomain ε) := by
  change IsOpen ({z : ExternalFlowParameters | 0<z.1.2.1} ∩ Prod.snd ⁻¹' Ioo 0 ε)
  exact (isOpen_lt continuous_const continuous_fst.snd.fst).inter
    (isOpen_Ioo.preimage continuous_snd)

theorem externalLogParameters_smoothAt (z : ExternalFlowParameters) (hz : 0<z.1.2.1) :
    ContDiffAt ℝ chartSmoothOrder externalLogParameters z := by
  have ha : ContDiff ℝ chartSmoothOrder (fun p : ExternalFlowParameters => p.1.2.1) :=
    contDiff_fst.snd.fst
  have hL : ContDiffAt ℝ chartSmoothOrder (fun p : ExternalFlowParameters => Real.log p.1.2.1) z := by
    have h : ContDiffAt ℝ chartSmoothOrder Real.log z.1.2.1 := Real.contDiffAt_log.2 hz.ne'
    exact h.comp z ha.contDiffAt
  exact ((contDiff_fst.fst.contDiffAt).prodMk (hL.prodMk
    contDiff_fst.snd.snd.contDiffAt)).prodMk contDiff_snd.contDiffAt

/-- The vector field coefficients as a function of the four real external
parameters and the point of the prescribed product phase space. -/
def externalProductField (β : ℝ) (i : SmoothResponseChoice) (Q : ℕ→ℕ)
    (w : ExternalFlowParameters×ProductPhaseSpace) : PassageCoordinates :=
  productVectorCoefficients (sectionParameterOfLog (externalLogParameters w.1).1) β i Q w.1.2 w.2

theorem externalProductField_eq_realParameter (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (v : ProductPhaseSpace) (p : RealParameter) (c : ℝ) (hp : 1≤p.2.1) :
    externalProductField β i Q ((p,c),v)=productVectorCoefficients (realParameter p) β i Q c v := by
  have hpos : 0<p.2.1 := zero_lt_one.trans_le hp
  have he : sectionParameterOfLog (externalLogParameters (p,c)).1=realParameter p := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    apply Subtype.ext
    change Real.exp (Real.log p.2.1)=max 1 p.2.1
    rw [Real.exp_log hpos,max_eq_right hp]
  rw [externalProductField,he]

local notation "IP" => (𝓘(ℝ, ExternalFlowParameters))
local notation "IX" => (𝓘(ℝ, PassageCoordinates))
local notation "IL" => (𝓘(ℝ, LogFlowCoordinates))

/-- Joint C∞ regularity on the actual product, including at the
phase seams and under variation of the stretch, twist and roof amplitude. -/
theorem externalProductField_smoothOn (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) {B ε : ℝ}
    (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hRoof : ∀ c∈Ioo (0:ℝ) ε, ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) :
    letI : ChartedSpace PassageCoordinates ProductPhaseSpace := productPhaseChartedSpace
    ContMDiffOn ((IP).prod IX) IX chartSmoothOrder (externalProductField β i Q)
      (externalParameterDomain ε ×ˢ univ) := by
  letI : ChartedSpace PassageCoordinates ProductPhaseSpace := productPhaseChartedSpace
  letI : IsManifold IX chartSmoothOrder ProductPhaseSpace := productPhase_isManifold
  intro w hw
  have hp : 0<w.1.1.2.1 := hw.1.1
  have hc : w.1.2∈Ioo (0:ℝ) ε := hw.1.2
  let v := productRepresentative w.2
  let e := (productChartInv v).symm
  have hwE : w.2∈e.source := by
    change w.2∈passageProject '' Metric.ball v (1/4)
    exact ⟨v,Metric.mem_ball_self (by norm_num),productRepresentative_projects w.2⟩
  have he : e∈maximalAtlas IX chartSmoothOrder ProductPhaseSpace :=
    subset_maximalAtlas ⟨v,rfl⟩
  let lift (z : ExternalFlowParameters×ProductPhaseSpace) : LogFlowCoordinates :=
    (externalLogParameters z.1,e z.2)
  have hLog : ContMDiffAt ((IP).prod IX) IP chartSmoothOrder
      (fun z : ExternalFlowParameters×ProductPhaseSpace => externalLogParameters z.1) w :=
    (externalLogParameters_smoothAt w.1 hp).contMDiffAt.comp w contMDiffAt_fst
  have hChart : ContMDiffAt ((IP).prod IX) IX chartSmoothOrder
      (fun z : ExternalFlowParameters×ProductPhaseSpace => e z.2) w :=
    (contMDiffAt_of_mem_maximalAtlas he hwE).comp w contMDiffAt_snd
  have hLift : ContMDiffAt ((IP).prod IX) IL chartSmoothOrder lift w :=
    hLog.prodMk_space hChart
  have hv := logParameterPeriodicVector_smoothAt β i hQ hB hPulse (lift w) (hRoof _ hc)
  apply ContMDiffAt.contMDiffWithinAt
  refine (hv.contMDiffAt.comp w hLift).congr_of_eventuallyEq ?_
  have hNear : ∀ᶠ z : ExternalFlowParameters×ProductPhaseSpace in 𝓝 w, z.2∈e.source :=
    continuous_snd.continuousAt (e.open_source.mem_nhds hwE)
  filter_upwards [hNear] with z hz
  have hzE : passageProject (e z.2)=z.2 := e.left_inv hz
  change productVectorCoefficients (sectionParameterOfLog (externalLogParameters z.1).1)
    β i Q z.1.2 z.2 = periodicPassageVector (sectionParameterOfLog (externalLogParameters z.1).1)
    β i Q z.1.2 (e z.2)
  calc
    _ = productVectorCoefficients (sectionParameterOfLog (externalLogParameters z.1).1)
      β i Q z.1.2 (passageProject (e z.2)) := by rw [hzE]
    _ = _ := productVectorCoefficients_lift _ β i Q _ _

theorem externalProductField_complete_at (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) {B : ℝ}
    (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (p : ExternalFlowParameters) (hRoof : ∀ x, |cosineRoof Q p.2 x-1|≤(2*(B+1))⁻¹)
    (z : ProductPhaseSpace) : ∃ γ : ℝ→PassageCoordinates, passageProject (γ 0)=z ∧
      ∀ t, HasDerivAt (fun r => (productChartInv (γ t)).symm (passageProject (γ r)))
        (externalProductField β i Q (p,passageProject (γ t))) t :=
  product_complete_trajectory (sectionParameterOfLog (externalLogParameters p).1)
    β i hQ p.2 hB hPulse hRoof z

/-- One open four-real-parameter domain supports the jointly smooth
complete family for any fixed response law and clock. This statement
concerns the family itself, not the size of the dynamical parameter set. -/
theorem externalProductField_complete_family (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) :
    letI : ChartedSpace PassageCoordinates ProductPhaseSpace := productPhaseChartedSpace
    ∃ ε : ℝ, 0<ε ∧ IsOpen (externalParameterDomain ε) ∧
      ContMDiffOn ((IP).prod IX) IX chartSmoothOrder (externalProductField β i Q)
        (externalParameterDomain ε ×ˢ univ) ∧
      ∀ p∈externalParameterDomain ε, ∀ z : ProductPhaseSpace, ∃ γ : ℝ→PassageCoordinates,
        passageProject (γ 0)=z ∧ ∀ t,
          HasDerivAt (fun r => (productChartInv (γ t)).symm (passageProject (γ r)))
            (externalProductField β i Q (p,passageProject (γ t))) t := by
  letI : ChartedSpace PassageCoordinates ProductPhaseSpace := productPhaseChartedSpace
  obtain ⟨B,ε,hB,hε,hPulse,hRoof⟩ := uniform_roof_amplitude_interval hQ
  refine ⟨ε,hε,externalParameterDomain_open ε,
    externalProductField_smoothOn β i hQ hB hPulse hRoof,?_⟩
  intro p hp z
  exact externalProductField_complete_at β i hQ hB hPulse p (hRoof _ hp.2) z

/-- The selected positive-volume cylinder lies in one actual open family
of jointly smooth complete fields, with the same fixed auxiliary data. -/
theorem positive_cylinder_in_smooth_complete_family (initial : ℕ)
    (hTwist : ∀ σ : ℝ, 0<σ → ∃ A : ℝ, 1<A ∧ TwistSliceInput σ A) :
    letI : ChartedSpace PassageCoordinates ProductPhaseSpace := productPhaseChartedSpace
    ∃ (i : SmoothResponseChoice) (d : ClockDenominators), d.q 0=initial+2 ∧ Irrational d.beta ∧
      ∃ σ A ε : ℝ, 0<σ ∧ 1<A ∧ 0<ε ∧ ∃ R : Set RealParameter,
        R⊆admissibleRealParameters σ A ∧ MeasurableSet (R ×ˢ Ioo (0:ℝ) ε) ∧
        0<(volume : Measure ExternalFlowParameters) (R ×ˢ Ioo (0:ℝ) ε) ∧
        R ×ˢ Ioo (0:ℝ) ε ⊆ externalParameterDomain ε ∧
        IsOpen (externalParameterDomain ε) ∧
        ContMDiffOn ((IP).prod IX) IX chartSmoothOrder (externalProductField d.beta i d.q)
          (externalParameterDomain ε ×ˢ univ) ∧
        (∀ p∈externalParameterDomain ε, ∀ z : ProductPhaseSpace, ∃ γ : ℝ→PassageCoordinates,
          passageProject (γ 0)=z ∧ ∀ t,
            HasDerivAt (fun r => (productChartInv (γ t)).symm (passageProject (γ r)))
              (externalProductField d.beta i d.q (p,passageProject (γ t))) t) ∧
        ∀ z∈R, let p := realParameter z
          p∈admissibleProjectiveParameters σ ∧
          (∀ x, ¬ LipschitzNear
            (responseGraph (baseReturn p) (responseChoiceRho i)
              (responseChoiceOn i Prod.fst Prod.snd)) x) ∧
          (∀ x, DenseRange (fun n : ℕ =>
            (ClockMinimalSet.turn (baseReturn p) (d.beta:UnitAddCircle))^[n] x)) ∧
          DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))) := by
  letI : ChartedSpace PassageCoordinates ProductPhaseSpace := productPhaseChartedSpace
  obtain ⟨i,d,hd,hβ,σ,A,B,ε,hσ,hA,hB,hε,hPulse,hRoof,R,hSub,_,hMeas,hPos,hData⟩ :=
    positive_four_parameter_cylinder_of_twist_input initial hTwist
  refine ⟨i,d,hd,hβ,σ,A,ε,hσ,hA,hε,R,hSub,hMeas,hPos,?_,externalParameterDomain_open ε,
    externalProductField_smoothOn d.beta i d.strict hB hPulse hRoof,?_,?_⟩
  · rintro ⟨z,c⟩ ⟨hz,hc⟩
    have hBox : z∈realParameterBox σ A := (hSub hz).1
    exact ⟨(zero_lt_one.trans hA).trans hBox.2.1.1,hc⟩
  · intro p hp z
    exact externalProductField_complete_at d.beta i d.strict hB hPulse p (hRoof _ hp.2) z
  · intro z hz
    have hc : ε/2∈Ioo (0:ℝ) ε := ⟨half_pos hε,half_lt_self hε⟩
    obtain ⟨hp,_,hr,hMin,hDense⟩ := hData z hz (ε/2) hc
    exact ⟨hp,hr,hMin,hDense⟩

#print axioms externalProductField_eq_realParameter
#print axioms externalProductField_smoothOn
#print axioms externalProductField_complete_family
#print axioms positive_cylinder_in_smooth_complete_family

end
end AutonomousStrange.BaseProjective
