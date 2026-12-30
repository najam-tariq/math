import NT.DynamicalSystems.AutonomousAttractor.ResponsePeriodicPassage

namespace AutonomousStrange.BaseProjective

open Function Filter Set Topology
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

abbrev ProductPhaseSpace := SectionState × UnitAddCircle

theorem passageProject_openQuotient : IsOpenQuotientMap passageProject := by
  have hPhase : IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (Homeomorph.prodComm UnitAddCircle SectionState).isOpenQuotientMap.comp
    (hPhase.prodMap reduceSection_openQuotient)

theorem passageProject_injective_of_near {x y : ℝ×V} (hd : dist x y<1)
    (he : passageProject x=passageProject y) : x=y := by
  have hp : (x.1:UnitAddCircle)=(y.1:UnitAddCircle) :=
    congrArg (Prod.snd : ProductPhaseSpace→UnitAddCircle) he
  have hS : reduceSection x.2=reduceSection y.2 :=
    congrArg (Prod.fst : ProductPhaseSpace→SectionState) he
  have hDist : dist ((x.2,0):VT) ((y.2,0):VT) < 1 := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact (show dist x.2 y.2≤dist x y from le_max_right _ _).trans_lt hd
  have hr : reduceClock (x.2,0)=reduceClock (y.2,0) :=
    congrArg (fun w : SectionState => (w,(0:ℝ))) hS
  exact Prod.ext (real_eq_of_circle_eq_of_near hp ((show dist x.1 y.1≤dist x y from le_max_left _ _).trans_lt hd))
    (congrArg (Prod.fst : VT→V) (reduceClock_injective_of_near hDist hr))

theorem passageProject_injOn_ball (z : ℝ×V) :
    InjOn passageProject (Metric.ball z (1/4)) := by
  intro x hx y hy h
  have hd := (dist_triangle x z y).trans_lt
    (add_lt_add hx (by rwa [dist_comm]))
  exact passageProject_injective_of_near (hd.trans (by norm_num)) h

/-- The prescribed product is covered by open flat coordinate balls. -/
def productChartInv (z : ℝ×V) : OpenPartialHomeomorph (ℝ×V) ProductPhaseSpace :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((passageProject_injOn_ball z).toPartialEquiv passageProject (Metric.ball z (1/4)))
    passageProject_openQuotient.continuous.continuousOn passageProject_openQuotient.isOpenMap
    Metric.isOpen_ball

@[simp] theorem productChartInv_apply (z w : ℝ×V) : productChartInv z w=passageProject w := rfl
@[simp] theorem productChartInv_source (z : ℝ×V) : (productChartInv z).source=Metric.ball z (1/4) := rfl
@[simp] theorem productChartInv_target (z : ℝ×V) :
    (productChartInv z).target=passageProject '' Metric.ball z (1/4) := rfl

@[implicit_reducible] def productPhaseChartedSpace : ChartedSpace (ℝ×V) ProductPhaseSpace := by
  let pre (x : ProductPhaseSpace) := (passageProject_openQuotient.surjective x).choose
  refine ⟨range (fun v => (productChartInv v).symm),fun x => (productChartInv (pre x)).symm,?_,?_⟩
  · intro x
    change x∈(productChartInv (pre x)).target
    rw [productChartInv_target]
    exact ⟨pre x,Metric.mem_ball_self (by norm_num),(passageProject_openQuotient.surjective x).choose_spec⟩
  · intro x
    exact ⟨pre x,rfl⟩

def passageProjectAddHom : (ℝ×V) →+ ProductPhaseSpace where
  toFun := passageProject
  map_zero' := by simp [passageProject,reduceSection]
  map_add' x y := by simp [passageProject,reduceSection]

theorem passageProject_translate_same {x y : ℝ×V} (h : passageProject x=passageProject y) (v : ℝ×V) :
    passageProject (v+(y-x))=passageProject v := by
  change passageProjectAddHom (v+(y-x))=passageProjectAddHom v
  have he : passageProjectAddHom x=passageProjectAddHom y := h
  rw [map_add,map_sub,he,sub_self,add_zero]

/-- The change of flat representatives is locally a translation with
identity derivative. -/
theorem product_transition_eventually_translate (a b x : ℝ×V)
    (hx : passageProject x∈(productChartInv b).target) :
    (fun z => (productChartInv b).symm (productChartInv a z)) =ᶠ[𝓝 x]
      fun z => z+((productChartInv b).symm (productChartInv a x)-x) := by
  let y := (productChartInv b).symm (passageProject x)
  have hy : y∈(productChartInv b).source := (productChartInv b).map_target hx
  have hxy : passageProject x=passageProject y := ((productChartInv b).right_inv hx).symm
  let G (z : ℝ×V) := z+(y-x)
  have hG : Continuous G := continuous_id.add continuous_const
  have hGx : G x=y := by unfold G; abel
  have hNear : ∀ᶠ v : ℝ×V in 𝓝 x, G v∈(productChartInv b).source :=
    hG.continuousAt.eventually_mem ((productChartInv b).open_source.mem_nhds (hGx.symm ▸ hy))
  filter_upwards [hNear] with v hv
  change (productChartInv b).symm (passageProject v)=G v
  rw [← passageProject_translate_same hxy v]
  exact (productChartInv b).left_inv hv

theorem product_transition_hasFDerivAt (a b x : ℝ×V)
    (hx : passageProject x∈(productChartInv b).target) :
    HasFDerivAt (fun z => (productChartInv b).symm (productChartInv a z))
      (ContinuousLinearMap.id ℝ (ℝ×V)) x :=
  ((hasFDerivAt_id x).add_const _).congr_of_eventuallyEq (product_transition_eventually_translate a b x hx)

theorem productPhase_isManifold :
    letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
    IsManifold (𝓘(ℝ,ℝ×V)) chartSmoothOrder ProductPhaseSpace := by
  letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e∈range (fun v => (productChartInv v).symm) at he
  change e'∈range (fun v => (productChartInv v).symm) at he'
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := he'
  have h : ContDiffOn ℝ chartSmoothOrder (fun z => (productChartInv b).symm (productChartInv a z))
      ((productChartInv a).trans (productChartInv b).symm).source := by
    intro x hx
    have hm : passageProject x∈(productChartInv b).target := hx.2
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
      (product_transition_eventually_translate a b x hm)).contDiffWithinAt
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,preimage_id_eq,
    range_id,inter_univ,id_comp,comp_id,OpenPartialHomeomorph.symm_symm] using h

#print axioms passageProject_openQuotient
#print axioms product_transition_hasFDerivAt
#print axioms productPhase_isManifold

end
end AutonomousStrange.BaseProjective
