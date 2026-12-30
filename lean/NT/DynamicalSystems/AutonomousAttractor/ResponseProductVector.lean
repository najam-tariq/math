import NT.DynamicalSystems.AutonomousAttractor.ResponseProductFlatAtlas

namespace AutonomousStrange.BaseProjective

open Function Filter Set Topology IsManifold
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

theorem periodicPassageVector_eq_of_projection_eq (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {x y : ℝ×V} (h : passageProject x=passageProject y) :
    periodicPassageVector p β i Q c x=periodicPassageVector p β i Q c y := by
  have hPhase : (x.1:UnitAddCircle)=(y.1:UnitAddCircle) :=
    congrArg (Prod.snd : ProductPhaseSpace→UnitAddCircle) h
  have hSect : reduceSection x.2=reduceSection y.2 :=
    congrArg (Prod.fst : ProductPhaseSpace→SectionState) h
  have hz : ((y.1-x.1:ℝ):UnitAddCircle)=0 := by rw [AddCircle.coe_sub,hPhase,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp hz
  have hkR : (k:ℝ)=y.1-x.1 := by simpa only [zsmul_eq_mul,mul_one] using hk
  let d := y.2-x.2
  have hd : SectionDeck d := deck_sub_of_reduceSection_eq hSect
  have he : y=(x.1+(k:ℝ),x.2+d) := by
    apply Prod.ext
    · change y.1=x.1+(k:ℝ)
      linarith only [hkR]
    · change y.2=x.2+(y.2-x.2)
      abel
  calc
    periodicPassageVector p β i Q c x =
        periodicPassageVector p β i Q c (x.1,x.2+d) :=
      (periodicPassageVector_deck p β i Q c x.1 x.2 d hd).symm
    _ = periodicPassageVector p β i Q c (x.1+(k:ℝ),x.2+d) :=
      (periodicPassageVector_phase p β i Q c x.1 (x.2+d) k).symm
    _ = periodicPassageVector p β i Q c y := congrArg _ he.symm

def productRepresentative (z : ProductPhaseSpace) : ℝ×V :=
  (passageProject_openQuotient.surjective z).choose

@[simp] theorem productRepresentative_projects (z : ProductPhaseSpace) :
    passageProject (productRepresentative z)=z :=
  (passageProject_openQuotient.surjective z).choose_spec

/-- The passage field descends to global coefficients in the prescribed
product's flat tangent coordinates. All flat-chart transitions have
identity derivative. -/
def productVectorCoefficients (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (z : ProductPhaseSpace) : ℝ×V :=
  periodicPassageVector p β i Q c (productRepresentative z)

theorem productVectorCoefficients_lift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (z : ℝ×V) :
    productVectorCoefficients p β i Q c (passageProject z)=periodicPassageVector p β i Q c z :=
  periodicPassageVector_eq_of_projection_eq p β i Q c (productRepresentative_projects (passageProject z))

local notation "I" => (𝓘(ℝ, ℝ×V))

theorem productVectorCoefficients_contMDiff (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ)
    {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) :
    letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
    ContMDiff I I chartSmoothOrder (productVectorCoefficients p β i Q c) := by
  letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
  letI : IsManifold I chartSmoothOrder ProductPhaseSpace := productPhase_isManifold
  intro z
  let v := productRepresentative z
  let e := (productChartInv v).symm
  have hz : z∈e.source := by
    change z∈passageProject '' Metric.ball v (1/4)
    exact ⟨v,Metric.mem_ball_self (by norm_num),productRepresentative_projects z⟩
  have he : e∈maximalAtlas I chartSmoothOrder ProductPhaseSpace := by
    apply subset_maximalAtlas
    exact ⟨v,rfl⟩
  have hF : ContMDiff I I chartSmoothOrder (periodicPassageVector p β i Q c) :=
    (periodicPassageVector_contDiff p β i hQ c hB hPulse hR).contMDiff
  refine (hF.contMDiffAt.comp z (contMDiffAt_of_mem_maximalAtlas he hz)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  change productVectorCoefficients p β i Q c w=periodicPassageVector p β i Q c (e w)
  have hEq : passageProject (e w)=w := e.left_inv hw
  calc
    _ = productVectorCoefficients p β i Q c (passageProject (e w)) := by rw [hEq]
    _ = _ := productVectorCoefficients_lift p β i Q c (e w)

theorem passageSolution_phase_mem (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) (t : ℝ)
    (ht : t∈Icc 0 (cosineRoof Q c v.1.2)) :
    (passageSolution p β i Q c hB hPulse hR v t).1∈Icc (0:ℝ) 1 := by
  let g := passageTimeHomeomorph hB hPulse (hR v.1.2)
  obtain ⟨x,hx,he⟩ := (passageTime_maps_unit_interval hB hPulse (hR v.1.2)).surjOn ht
  have hh : g.symm t=x := g.injective (by rw [g.apply_symm_apply]; exact he.symm)
  change g.symm t∈Icc (0:ℝ) 1
  rwa [hh]

/-- The single-passage curve solves the periodically extended field all the
way across the closed physical-time passage, including both endpoints. -/
theorem passageSolution_deriv_periodic (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) (t : ℝ)
    (ht : t∈Icc 0 (cosineRoof Q c v.1.2)) :
    HasDerivAt (passageSolution p β i Q c hB hPulse hR v)
      (periodicPassageVector p β i Q c (passageSolution p β i Q c hB hPulse hR v t)) t := by
  rw [periodicPassageVector_on_unit p β i Q c _
    (passageSolution_phase_mem p β i Q c hB hPulse hR v t ht)]
  exact passageSolution_deriv p β i Q c hB hPulse hR v t

/-- In the flat chart centered at a point on the projected passage,
its velocity is the descended field. -/
theorem projectedPassage_deriv_flat_chart (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) (t : ℝ)
    (ht : t∈Icc 0 (cosineRoof Q c v.1.2)) :
    let γ := passageSolution p β i Q c hB hPulse hR v
    HasDerivAt (fun s => (productChartInv (γ t)).symm (passageProject (γ s)))
      (productVectorCoefficients p β i Q c (passageProject (γ t))) t := by
  let γ := passageSolution p β i Q c hB hPulse hR v
  have hd := passageSolution_deriv_periodic p β i Q c hB hPulse hR v t ht
  dsimp only
  rw [productVectorCoefficients_lift]
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ s : ℝ in 𝓝 t, γ s∈Metric.ball (γ t) (1/4) :=
    hd.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  filter_upwards [hn] with s hs
  exact (productChartInv (γ t)).left_inv hs

#print axioms periodicPassageVector_eq_of_projection_eq
#print axioms productVectorCoefficients_contMDiff
#print axioms passageSolution_deriv_periodic
#print axioms projectedPassage_deriv_flat_chart

end
end AutonomousStrange.BaseProjective
