import NT.MathematicalPhysics.Aklt.CubeMixedSpinBounds
import NT.MathematicalPhysics.Aklt.LocalStateDensity

open Complex Finset Matrix AKLT.LocalAlgebra
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace AKLT.FiniteTensor

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The isometric inclusion of normalized physical occupation vectors
into the raw spin-half word space. -/
noncomputable def occupationEmbedding (V : Type*) [Fintype V] [LinearOrder V] (z : ℕ) :
    Matrix (RawWord V z) (Occupancy V z) ℂ :=
  fun w a => if upKey w=a then (occupationScale a:ℂ)⁻¹ else 0

theorem occupationScale_pos {z : ℕ} (a : Occupancy V z) : 0 < occupationScale a := by
  unfold occupationScale
  apply Real.sqrt_pos.mpr
  exact_mod_cast Finset.card_pos.mpr
    ⟨representative a,(mem_upBucket a _).mpr (upKey_representative a)⟩

private theorem occupationScale_sq {z : ℕ} (a : Occupancy V z) :
    (occupationScale a:ℂ)*(occupationScale a:ℂ) = ((upBucket a).card:ℂ) := by
  exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) (upBucket a).card))

theorem occupationEmbedding_isometry (V : Type*) [Fintype V] [LinearOrder V] (z : ℕ) :
    (occupationEmbedding V z)ᴴ * occupationEmbedding V z=1 := by
  classical
  ext a b
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases he : a=b
  · subst b
    simp only [if_true,conjTranspose_apply]
    have hf (k : RawWord V z) :
        star (occupationEmbedding V z k a)*occupationEmbedding V z k a =
        if k∈upBucket a then (occupationScale a:ℂ)⁻¹*(occupationScale a:ℂ)⁻¹ else 0 := by
      simp only [occupationEmbedding,mem_upBucket]
      split_ifs <;> simp
    simp_rw [hf]
    rw [←Finset.sum_filter]
    have hfilter : (univ.filter fun k : RawWord V z => k∈upBucket a)=upBucket a := by ext k; simp
    rw [hfilter,sum_const,nsmul_eq_mul,←occupationScale_sq]
    have hpos : (occupationScale a:ℂ)≠0 := ofReal_ne_zero.mpr (occupationScale_pos a).ne'
    field_simp
  · rw [if_neg he]
    apply sum_eq_zero
    intro k _
    by_cases hk : upKey k=a
    · have hj : upKey k≠b := fun hu => he (hk.symm.trans hu)
      simp [occupationEmbedding,conjTranspose_apply,hj]
    · simp [occupationEmbedding,conjTranspose_apply,hk]

noncomputable def expandOccupationDensity {z : ℕ} (D : Matrix (Occupancy V z) (Occupancy V z) ℂ) :
    Matrix (RawWord V z) (RawWord V z) ℂ :=
  occupationEmbedding V z * D * (occupationEmbedding V z)ᴴ

theorem expandOccupationDensity_positive {z : ℕ} (D : Matrix (Occupancy V z) (Occupancy V z) ℂ)
    (hD : D.PosSemidef) : (expandOccupationDensity D).PosSemidef :=
  hD.mul_mul_conjTranspose_same (occupationEmbedding V z)

theorem expandOccupationDensity_trace {z : ℕ} (D : Matrix (Occupancy V z) (Occupancy V z) ℂ) :
    (expandOccupationDensity D).trace=D.trace := by
  unfold expandOccupationDensity
  rw [trace_mul_cycle,occupationEmbedding_isometry,one_mul]

theorem expandOccupationDensity_entry {z : ℕ} (D : Matrix (Occupancy V z) (Occupancy V z) ℂ)
    (w w' : RawWord V z) :
    expandOccupationDensity D w w' =
      (occupationScale (upKey w):ℂ)⁻¹ * D (upKey w) (upKey w') *
        (occupationScale (upKey w'):ℂ)⁻¹ := by
  classical
  have hleft (a : Occupancy V z) : (occupationEmbedding V z*D) w a =
      (occupationScale (upKey w):ℂ)⁻¹*D (upKey w) a := by
    rw [Matrix.mul_apply,sum_eq_single (upKey w)]
    · simp [occupationEmbedding]
    · intro j _ hj
      simp [occupationEmbedding,Ne.symm hj]
    · simp
  unfold expandOccupationDensity
  rw [Matrix.mul_apply,sum_eq_single (upKey w')]
  · rw [hleft]
    simp [conjTranspose_apply,occupationEmbedding]
  · intro j _ hj
    simp [conjTranspose_apply,occupationEmbedding,Ne.symm hj]
  · simp

theorem expandOccupationDensity_localSymmetry {z : ℕ} (D : Matrix (Occupancy V z) (Occupancy V z) ℂ)
    (j : RawWord V z) : LocalSymmetry (fun i => expandOccupationDensity D i j) := by
  apply (localSymmetry_iff_counts _).mpr
  intro w w' h
  have he := (upKey_eq_iff w w').mpr h
  rw [expandOccupationDensity_entry,expandOccupationDensity_entry,he]

/-- Compress an actual raw operator to the physical spin-z/2 tensor
basis, without changing its expectation in an expanded density. -/
noncomputable def compressOccupation {z : ℕ} (H : Matrix (RawWord V z) (RawWord V z) ℂ) :
    Matrix (Occupancy V z) (Occupancy V z) ℂ :=
  (occupationEmbedding V z)ᴴ * H * occupationEmbedding V z

theorem raw_trace_expandOccupationDensity {z : ℕ}
    (H : Matrix (RawWord V z) (RawWord V z) ℂ) (D : Matrix (Occupancy V z) (Occupancy V z) ℂ) :
    (H*expandOccupationDensity D).trace=(compressOccupation H*D).trace := by
  unfold expandOccupationDensity compressOccupation
  rw [←Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The Cartesian observable on the actual local occupation space. -/
noncomputable def occupationCartesianOperator {z : ℕ} (op : V → Option (Fin 3)) :
    Matrix (Occupancy V z) (Occupancy V z) ℂ :=
  fun i j => ∏ v, cartesianInsertion z (op v) (i v) (j v)

theorem mixedCartesianExpectation_expand {z : ℕ} (D : Matrix (Occupancy V z) (Occupancy V z) ℂ)
    (op : V → Option (Fin 3)) :
    mixedCartesianExpectation (expandOccupationDensity D) op =
      (occupationCartesianOperator op * D).trace.re := by
  unfold mixedCartesianExpectation
  apply congrArg Complex.re
  change _ = ∑ i : Occupancy V z, ∑ j : Occupancy V z, _ * D j i
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [expandOccupationDensity_entry,upKey_representative,upKey_representative]
  have hi : (occupationScale i:ℂ)≠0 := ofReal_ne_zero.mpr (occupationScale_pos i).ne'
  have hj : (occupationScale j:ℂ)≠0 := ofReal_ne_zero.mpr (occupationScale_pos j).ne'
  unfold occupationCartesianOperator
  field_simp

/-- Send an actual positive finite state functional on the physical
occupation space to its raw-word density. -/
noncomputable def rawDensityOfState {z : ℕ} (φ : MatrixState (Occupancy V z)) :
    Matrix (RawWord V z) (RawWord V z) ℂ := expandOccupationDensity φ.density

theorem rawDensityOfState_positive {z : ℕ} (φ : MatrixState (Occupancy V z)) :
    (rawDensityOfState φ).PosSemidef := expandOccupationDensity_positive _ φ.density_positive

theorem rawDensityOfState_trace_one {z : ℕ} (φ : MatrixState (Occupancy V z)) :
    (rawDensityOfState φ).trace=1 :=
  (expandOccupationDensity_trace _).trans φ.density_trace_one

theorem rawDensityOfState_localSymmetry {z : ℕ} (φ : MatrixState (Occupancy V z)) (j : RawWord V z) :
    LocalSymmetry (fun i => rawDensityOfState φ i j) := expandOccupationDensity_localSymmetry _ j

theorem rawDensityOfState_energy {z : ℕ} (φ : MatrixState (Occupancy V z))
    (H : Matrix (RawWord V z) (RawWord V z) ℂ) :
    (H*rawDensityOfState φ).trace = φ.eval (compressOccupation H) :=
  (raw_trace_expandOccupationDensity H _).trans (φ.trace_density _).symm

theorem rawDensityOfState_cartesian {z : ℕ} (φ : MatrixState (Occupancy V z))
    (op : V → Option (Fin 3)) :
    mixedCartesianExpectation (rawDensityOfState φ) op =
      (φ.eval (occupationCartesianOperator op)).re :=
  (mixedCartesianExpectation_expand _ op).trans (congrArg Complex.re (φ.trace_density _)).symm

#print axioms rawDensityOfState_energy
#print axioms rawDensityOfState_cartesian

#print axioms occupationEmbedding_isometry
#print axioms expandOccupationDensity_localSymmetry
#print axioms raw_trace_expandOccupationDensity
#print axioms mixedCartesianExpectation_expand

end AKLT.FiniteTensor
