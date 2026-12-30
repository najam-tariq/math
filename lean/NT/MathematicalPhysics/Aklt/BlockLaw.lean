import NT.MathematicalPhysics.Aklt.Sphere
import NT.MathematicalPhysics.Aklt.Geometry

namespace AKLT

open Set Function MeasureTheory Filter
open scoped BigOperators ENNReal

abbrev BlockSite (z : ℕ) := Bool × Fin z
abbrev BlockConfig (z : ℕ) := BlockSite z → Sphere

variable (z : ℕ) [NeZero z]

/-- Exactly the internal edges of K_{z,z} minus the pair of ports. -/
def internalEdges : Finset (Fin z × Fin z) := Finset.univ.erase (0,0)

theorem internalEdges_card : (internalEdges z).card = z*z-1 := by
  rw [internalEdges,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

noncomputable def bond (x y : Sphere) : ℝ :=
  1+dot (direction x) (direction y)

theorem bond_nonneg (x y : Sphere) : 0≤bond x y := by
  have h := (abs_le.mp (dot_bound_unit (direction_unit x) (direction_unit y))).1
  unfold bond
  linarith

theorem bond_le_two (x y : Sphere) : bond x y≤2 := by
  have h := (abs_le.mp (dot_bound_unit (direction_unit x) (direction_unit y))).2
  unfold bond
  linarith

noncomputable def blockWeight (t : BlockConfig z) : ℝ :=
  ∏ ij ∈ internalEdges z, bond (t (false,ij.1)) (t (true,ij.2))

theorem blockWeight_nonneg (t : BlockConfig z) : 0≤blockWeight z t :=
  Finset.prod_nonneg (fun _ _ => bond_nonneg _ _)

theorem blockWeight_bound (t : BlockConfig z) : blockWeight z t≤2^(internalEdges z).card := by
  unfold blockWeight
  simpa only [Finset.prod_const] using
    (Finset.prod_le_prod (f:=fun ij : Fin z × Fin z => bond (t (false,ij.1)) (t (true,ij.2)))
      (g:=fun _ => (2:ℝ)) (s:=internalEdges z)
      (fun _ _ => bond_nonneg _ _) (fun _ _ => bond_le_two _ _))

theorem blockWeight_continuous : Continuous (blockWeight z) := by
  unfold blockWeight
  apply continuous_finset_prod
  intro ij _
  unfold bond dot
  apply continuous_const.add
  apply continuous_finset_sum
  intro i _
  exact ((continuous_direction i).comp (continuous_apply (false,ij.1))).mul
    ((continuous_direction i).comp (continuous_apply (true,ij.2)))

noncomputable def blockBase : Measure (BlockConfig z) := Measure.pi (fun _ : BlockSite z => sphereUniform)

instance blockBase_probability : IsProbabilityMeasure (blockBase z) := by
  unfold blockBase
  infer_instance

instance blockBase_full_support : (blockBase z).IsOpenPosMeasure := by
  letI : ∀ _ : BlockSite z, sphereUniform.IsOpenPosMeasure := fun _ => sphereUniform_open
  letI : ∀ _ : BlockSite z, SigmaFinite sphereUniform := fun _ => inferInstance
  exact Measure.pi.isOpenPosMeasure _

noncomputable def blockRaw : Measure (BlockConfig z) :=
  (blockBase z).withDensity fun s => ENNReal.ofReal (blockWeight z s)

theorem blockRaw_mass_pos : 0 < blockRaw z univ := by
  unfold blockRaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_pos_iff_support (blockWeight_continuous z).measurable.ennreal_ofReal]
  have hs : Function.support (fun s => ENNReal.ofReal (blockWeight z s)) =
      {t | 0 < blockWeight z t} := by
    ext t
    simp [Function.mem_support]
  rw [hs]
  have hU : IsOpen {t | 0 < blockWeight z t} := isOpen_lt continuous_const (blockWeight_continuous z)
  apply hU.measure_pos (blockBase z)
  let p : Sphere := ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ),by
    simp⟩
  refine ⟨fun _ => p,?_⟩
  change 0 < blockWeight z (fun _ => p)
  unfold blockWeight
  apply Finset.prod_pos
  intro ij _
  change 0<1+dot (direction p) (direction p)
  rw [direction_unit]
  norm_num

theorem blockRaw_mass_finite : blockRaw z univ≠⊤ := by
  apply ne_of_lt
  unfold blockRaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi := lintegral_mono (μ:=blockBase z)
    (fun s => ENNReal.ofReal_le_ofReal (blockWeight_bound z s))
  exact hi.trans_lt (by simp [lintegral_const])

noncomputable def blockMeasure : Measure (BlockConfig z) := (blockRaw z univ)⁻¹ • blockRaw z

instance blockMeasure_probability : IsProbabilityMeasure (blockMeasure z) where
  measure_univ := by
    rw [blockMeasure,Measure.smul_apply,smul_eq_mul,
      ENNReal.inv_mul_cancel (blockRaw_mass_pos z).ne' (blockRaw_mass_finite z)]

theorem dot_restrictSphere (e : E3 ≃ₗᵢ[ℝ] E3) (x y : Sphere) :
    dot (direction (restrictSphere e x)) (direction (restrictSphere e y)) =
    dot (direction x) (direction y) := by
  have pol (a b : E3) :
      dot (fun i => a i) (fun i => b i) = (‖a+b‖^2-‖a‖^2-‖b‖^2)/2 := by
    rw [EuclideanSpace.real_norm_sq_eq (a+b),EuclideanSpace.real_norm_sq_eq a,
      EuclideanSpace.real_norm_sq_eq b]
    simp only [dot,Fin.sum_univ_three,PiLp.add_apply]
    ring
  change dot (fun i => (e x.val) i) (fun i => (e y.val) i) = dot (fun i => x.val i) (fun i => y.val i)
  rw [pol,pol,← e.map_add,e.norm_map,e.norm_map,e.norm_map]

noncomputable def rotateBlock (e : E3 ≃ₗᵢ[ℝ] E3) : BlockConfig z ≃ᵐ BlockConfig z :=
  MeasurableEquiv.piCongrRight (fun _ => restrictSphere e)

omit [NeZero z] in
theorem rotateBlock_base_preserving (e : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (rotateBlock z e) (blockBase z) (blockBase z) :=
  measurePreserving_pi _ _ (fun _ => sphereUniform_preserving e)

theorem rotateBlock_weight (e : E3 ≃ₗᵢ[ℝ] E3) (t : BlockConfig z) :
    blockWeight z (rotateBlock z e t)=blockWeight z t := by
  unfold blockWeight
  apply Finset.prod_congr rfl
  intro ij _
  change bond (restrictSphere e (t (false,ij.1))) (restrictSphere e (t (true,ij.2)))=_
  rw [bond,bond,dot_restrictSphere]

theorem invariant_density {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (m : α ≃ᵐ α) (hm : MeasurePreserving m μ μ) (w : α→ℝ≥0∞)
    (hi : ∀ x, w (m x)=w x) :
    MeasurePreserving m (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨m.measurable,?_⟩
  ext s hs
  rw [m.measurableEmbedding.map_apply,withDensity_apply _ (m.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator (m.measurable hs),← lintegral_indicator hs]
  have hfun : (fun t => (m ⁻¹' s).indicator w t) = fun t => s.indicator w (m t) := by
    funext t
    by_cases ht : m t∈s
    · have ht' : t∈m ⁻¹' s := ht
      simp [ht,ht',hi]
    · have ht' : t∉m ⁻¹' s := ht
      simp [ht,ht']
  rw [hfun]
  exact (hm.lintegral_map_equiv _ _).symm

theorem rotateBlock_preserving (e : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (rotateBlock z e) (blockMeasure z) (blockMeasure z) := by
  have hh : MeasurePreserving (rotateBlock z e) (blockRaw z) (blockRaw z) :=
    invariant_density _ (rotateBlock_base_preserving z e) _
      (fun x => by rw [rotateBlock_weight])
  refine ⟨hh.measurable,?_⟩
  rw [blockMeasure,Measure.map_smul,hh.map_eq]

/-- The actual free finite block Gibbs measure, with the weight formed
from every internal bond and with no factor across the deleted edge. -/
noncomputable def actualPortLaw : PortLaw (blockMeasure z) where
  L t := direction (t (false,0))
  R t := direction (t (true,0))
  measurable_L i := (continuous_direction i).measurable.comp (measurable_pi_apply _)
  measurable_R i := (continuous_direction i).measurable.comp (measurable_pi_apply _)
  unit_L _ :=  direction_unit _
  unit_R _ :=  direction_unit _
  halfTurn i := rotateBlock z (halfIso i)
  halfInvariant i := rotateBlock_preserving z (halfIso i)
  halfL i _ j :=  half_direction i j _
  halfR i _ j :=  half_direction i j _
  cycle := rotateBlock z cycleIso
  cycleInvariant := rotateBlock_preserving z cycleIso
  cycleL _ i :=  cycle_direction i _
  cycleR _ i :=  cycle_direction i _

theorem actual_chain (r : ℕ) (u v : Sphere) :
    (actualPortLaw z).chainKernel (direction u) r (direction v) =
      1+(actualPortLaw z).coeff^r*dot (direction u) (direction v) ∧
    |(actualPortLaw z).coeff^r| ≤ (1/3:ℝ)^r ∧
    |(actualPortLaw z).chainKernel (direction u) r (direction v)-1| ≤ (1/3:ℝ)^r := by
  refine ⟨(actualPortLaw z).chain_exact r _ _,?_,
    (actualPortLaw z).chain_bound r _ _ (direction_unit u) (direction_unit v)⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (actualPortLaw z).coeff_bound _

#print axioms actualPortLaw
#print axioms actual_chain

end AKLT
