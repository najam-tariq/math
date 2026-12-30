import NT.MathematicalPhysics.Aklt.Transfer
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace AKLT

open Set Function Metric MeasureTheory
open scoped Pointwise ENNReal BigOperators

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0:E3) 1

def direction (x : Sphere) : Vec3 := fun i => x.val i

theorem direction_unit (x : Sphere) : dot (direction x) (direction x)=1 := by
  have h : ‖x.val‖=1 := by exact (by simpa only [Metric.mem_sphere,dist_zero_right] using x.property)
  simpa [dot,direction,pow_two] using ((EuclideanSpace.real_norm_sq_eq x.val).symm.trans
    (show ‖x.val‖^2=1 by rw [h,one_pow]))

theorem continuous_direction (i : Fin 3) : Continuous (fun x : Sphere => direction x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val

noncomputable def coordinateIso (σ : Equiv.Perm (Fin 3)) (sgn : Fin 3→ℝ)
    (hs : ∀ i, sgn i^2=1) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (fun i => sgn i*x (σ i))
  invFun x := WithLp.toLp 2 (fun j => sgn (σ.symm j)*x (σ.symm j))
  left_inv x := by
    ext i
    change sgn (σ.symm i)*(sgn (σ.symm i)*x (σ (σ.symm i)))=x i
    rw [σ.apply_symm_apply,← mul_assoc,← sq,hs,one_mul]
  right_inv x := by
    ext i
    change sgn i*(sgn (σ.symm (σ i))*x (σ.symm (σ i)))=x i
    rw [σ.symm_apply_apply,← mul_assoc,← sq,hs,one_mul]
  map_add' x y := by
    ext i
    change sgn i*(x (σ i)+y (σ i)) = sgn i*x (σ i)+sgn i*y (σ i)
    ring
  map_smul' a x := by
    ext i
    change sgn i*(a*x (σ i))=a*(sgn i*x (σ i))
    ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (sgn i*x (σ i))^2)=∑ i, (x i)^2
    simp_rw [mul_pow,hs,one_mul]
    exact Equiv.sum_comp σ (fun i => (x i)^2)

noncomputable def halfIso (i : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  coordinateIso (Equiv.refl _) (fun j => if j=i then 1 else -1)
    (fun j => by change (if j=i then (1:ℝ) else -1)^2=1; split <;> norm_num)

noncomputable def cycleIso : E3 ≃ₗᵢ[ℝ] E3 :=
  coordinateIso (Equiv.addRight (1:Fin 3)) (fun _ => 1) (by simp)

noncomputable def restrictSphere (e : E3 ≃ₗᵢ[ℝ] E3) : Sphere ≃ᵐ Sphere where
  toFun x := ⟨e x.val,by
    have h : ‖x.val‖=1 := by exact (by simpa only [Metric.mem_sphere,dist_zero_right] using x.property)
    simpa only [Metric.mem_sphere,dist_zero_right,e.norm_map,e.symm.norm_map] using h⟩
  invFun x := ⟨e.symm x.val,by
    have h : ‖x.val‖=1 := by exact (by simpa only [Metric.mem_sphere,dist_zero_right] using x.property)
    simpa only [Metric.mem_sphere,dist_zero_right,e.norm_map,e.symm.norm_map] using h⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  measurable_toFun := (e.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (e.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

theorem half_direction (i j : Fin 3) (x : Sphere) :
    direction (restrictSphere (halfIso i) x) j = if j=i then direction x j else -direction x j := by
  change (if j=i then (1:ℝ) else -1)*direction x j=_
  split <;> simp

theorem cycle_direction (i : Fin 3) (x : Sphere) :
    direction (restrictSphere cycleIso x) i = direction x (i+1) := by
  change 1*direction x (i+1)=_
  exact one_mul _

noncomputable def sphereArea : Measure Sphere := (volume : Measure E3).toSphere

theorem sphereArea_preserving (e : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (restrictSphere e) sphereArea sphereArea := by
  let m := restrictSphere e
  have he : MeasurePreserving e volume volume := e.measurePreserving
  refine ⟨m.measurable,?_⟩
  ext S hS
  rw [m.measurableEmbedding.map_apply]
  unfold sphereArea
  rw [Measure.toSphere_apply' _ (m.measurable hS),Measure.toSphere_apply' _ hS]
  have hcone : Ioo (0:ℝ) 1 • ((↑) '' (m ⁻¹' S)) =
      e ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' S)) := by
    ext x
    constructor
    · rintro ⟨t,ht,y,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨t,ht,e a.val,⟨m a,ha,rfl⟩,(e.map_smul t a.val).symm⟩
    · rintro ⟨t,ht,y,⟨b,hb,rfl⟩,heq⟩
      let a := m.symm b
      have ha : m a=b := m.apply_symm_apply b
      refine ⟨t,ht,a.val,⟨a,by simpa only [mem_preimage,ha] using hb,rfl⟩,?_⟩
      apply e.injective
      rw [e.map_smul t a.val]
      change t • (m a).val=e x
      rw [ha]
      exact heq
  rw [hcone]
  congr 1
  exact he.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

noncomputable def sphereUniform : Measure Sphere := (sphereArea univ)⁻¹ • sphereArea

instance sphereUniform_probability : IsProbabilityMeasure sphereUniform where
  measure_univ := by
    have h₀ : sphereArea univ≠0 := by simp [sphereArea,Real.pi_pos]
    have hfin : sphereArea univ≠⊤ :=
      (measure_lt_top ((volume : Measure E3).toSphere) univ).ne
    rw [sphereUniform,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h₀ hfin]

instance sphereUniform_open : sphereUniform.IsOpenPosMeasure where
  open_pos U hU hne := by
    have h₀ : 0< (sphereArea univ)⁻¹ := by
      exact ENNReal.inv_pos.2 (measure_lt_top ((volume : Measure E3).toSphere) univ).ne
    have hs : 0<sphereArea U := hU.measure_pos ((volume : Measure E3).toSphere) hne
    rw [sphereUniform,Measure.smul_apply,smul_eq_mul]
    exact (ENNReal.mul_pos h₀.ne' hs.ne').ne'

theorem sphereUniform_preserving (e : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (restrictSphere e) sphereUniform sphereUniform := by
  let m := restrictSphere e
  have h := sphereArea_preserving e
  refine ⟨m.measurable,?_⟩
  rw [sphereUniform,Measure.map_smul,h.map_eq]

#print axioms sphereUniform_preserving

end AKLT
