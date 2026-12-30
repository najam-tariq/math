import NT.QuantumInformation.BellInjection.PhysicalCutPurity
import NT.QuantumInformation.BellInjection.IsometryMoment

open Finset Matrix
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Insert a fixed input-reference vector without assuming the
reservoir is mixed. Columns retain all amplitudes of the reservoir. -/
def appendInputVector (a : X→ℂ) : Matrix (X×Y) Y ℂ :=
  fun x y => if x.2=y then a x.1 else 0

lemma appendInputVector_gram (a : X→ℂ) (h : euclideanSize a=1) :
    (appendInputVector (Y := Y) a)ᴴ*appendInputVector (Y := Y) a=(1 : Matrix Y Y ℂ) := by
  ext y z
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have he (x : X) (b : Y) :
      star (appendInputVector a (x,b) y)*appendInputVector a (x,b) z =
        if b=y then (if y=z then star (a x)*a x else 0) else 0 := by
    by_cases hy : b=y
    · subst b
      simp only [appendInputVector,if_true,mul_ite,mul_zero]
    · simp [appendInputVector,hy]
  simp only [Matrix.conjTranspose_apply,he,Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.one_apply]
  by_cases hyz : y=z
  · rw [if_pos hyz]
    have ha := coordinate_inner_eq a a
    rw [inner_self_eq_norm_sq_to_K] at ha
    change (euclideanSize a:ℂ)^2=∑ x,star (a x)*a x at ha
    simp only [if_pos hyz,← ha,h,Complex.ofReal_one,one_pow]
  · simp [hyz]

lemma appendInputVector_outer (a : X→ℂ) (x y : X×Y) :
    ((appendInputVector (Y := Y) a)*(appendInputVector (Y := Y) a)ᴴ : Matrix (X×Y) (X×Y) ℂ) x y =
      if x.2=y.2 then outer a a x.1 y.1 else 0 := by
  rw [Matrix.mul_apply]
  have he (b : Y) : appendInputVector a x b*star (appendInputVector a y b) =
      if x.2=b then (if x.2=y.2 then outer a a x.1 y.1 else 0) else 0 := by
    by_cases h : x.2=b
    · subst b
      by_cases hh : x.2=y.2 <;> simp [appendInputVector,outer,hh,eq_comm]
    · simp [appendInputVector,h]
  simp only [Matrix.conjTranspose_apply,he,Finset.sum_ite_eq,Finset.mem_univ,if_true]

variable (d : ℕ) [NeZero d]
variable {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J]

abbrev ReservoirBasis (d : ℕ) (J : Type*) (m : ℕ) := Site d × BathBasis J m
abbrev ReferencedPhysical (R : Type*) (d : ℕ) (J : Type*) (m : ℕ) := R×PhysicalBasis d J m

def injectionLayout (R J : Type*) (m : ℕ) :
    ReferencedPhysical R d J m ≃ (R×Site d)×ReservoirBasis d J m where
  toFun x := ((x.1,x.2.1.1),(x.2.1.2,x.2.2))
  invFun y := (y.1.1,((y.1.2,y.2.1),y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def reservoirInjection (m : ℕ) (ψ : R×Site d→ℂ) :
    Matrix (ReferencedPhysical R d J m) (ReservoirBasis d J m) ℂ :=
  (appendInputVector ψ).submatrix (injectionLayout d R J m) id

theorem reservoirInjection_gram (m : ℕ) (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ=1) :
    (reservoirInjection d (J := J) m ψ)ᴴ*reservoirInjection d (J := J) m ψ=(1 : Matrix (ReservoirBasis d J m) (ReservoirBasis d J m) ℂ) := by
  ext a b
  rw [Matrix.mul_apply]
  change (∑ x : ReferencedPhysical R d J m,
    star (appendInputVector (Y := ReservoirBasis d J m) ψ ((injectionLayout d R J m) x) a)*
      appendInputVector (Y := ReservoirBasis d J m) ψ ((injectionLayout d R J m) x) b) = _
  rw [(injectionLayout d R J m).sum_comp (fun x =>
    star (appendInputVector (Y := ReservoirBasis d J m) ψ x a)*appendInputVector (Y := ReservoirBasis d J m) ψ x b)]
  exact congrArg (fun W : Matrix (ReservoirBasis d J m) (ReservoirBasis d J m) ℂ => W a b)
    (appendInputVector_gram (Y := ReservoirBasis d J m) ψ hψ)

lemma reservoirInjection_outer_apply (m : ℕ) (ψ : R×Site d→ℂ) (x y : ReferencedPhysical R d J m) :
    ((reservoirInjection d (J := J) m ψ)*(reservoirInjection d (J := J) m ψ)ᴴ : Matrix (ReferencedPhysical R d J m) (ReferencedPhysical R d J m) ℂ) x y =
      if x.2.1.2=y.2.1.2 ∧ x.2.2=y.2.2 then outer ψ ψ (x.1,x.2.1.1) (y.1,y.2.1.1) else 0 := by
  change ((appendInputVector (Y := ReservoirBasis d J m) ψ)*(appendInputVector (Y := ReservoirBasis d J m) ψ)ᴴ : Matrix ((R×Site d)×ReservoirBasis d J m) ((R×Site d)×ReservoirBasis d J m) ℂ) (injectionLayout d R J m x)
    (injectionLayout d R J m y) = _
  rw [appendInputVector_outer]
  simp only [injectionLayout,Equiv.coe_fn_mk,Prod.mk.injEq]

/-- The maximally mixed input to the pure reservoir injection map
is precisely the prepared mixed-reservoir density used for the
physical evolution estimates. -/
theorem reservoirInjection_average (m : ℕ) [NeZero m] (ψ : R×Site d→ℂ)
    (x y : ReferencedPhysical R d J m) :
    averageIsometryOutput (reservoirInjection d m ψ) x y =
      physicalPreparedBlock d m (referenceSlice d (outer ψ ψ) x.1 y.1) x.2 y.2 := by
  unfold averageIsometryOutput physicalPreparedBlock
  rw [Matrix.smul_apply,smul_eq_mul,reservoirInjection_outer_apply,Matrix.blockDiagonal_apply]
  by_cases hB : x.2.2=y.2.2
  · by_cases hC : x.2.1.2=y.2.1.2
    · have hBath : Fintype.card (BathBasis J m)=(2*m)^Fintype.card J := by
        rw [Fintype.card_fun,bathSite_card]
      simp only [hB,hC,and_self,if_true,Matrix.smul_apply,smul_eq_mul,appendMixedHub,referenceSlice,
        uniformBathMass,Fintype.card_prod,hBath,ZMod.card,Nat.cast_mul,Nat.cast_pow,mul_inv,div_eq_mul_inv]
      ring
    · simp [hB,hC,appendMixedHub,Matrix.smul_apply]
  · simp [hB]

lemma physicalUnitary_gram (m : ℕ) (g t : ℝ) :
    (NormedSpace.exp (evolutionScalar t • physicalHamiltonian d (J := J) m g))ᴴ*
      NormedSpace.exp (evolutionScalar t • physicalHamiltonian d (J := J) m g)=1 := by
  rw [physical_evolution_blocks,Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul]
  simp only [bellEvolution_unitary]
  exact Matrix.blockDiagonal_one

def referencedPropagator (m : ℕ) (g t : ℝ) :
    Matrix (ReferencedPhysical R d J m) (ReferencedPhysical R d J m) ℂ :=
  (Matrix.blockDiagonal (fun _ : R => NormedSpace.exp (evolutionScalar t • physicalHamiltonian d (J := J) m g))).submatrix
    (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem referencedPropagator_gram (m : ℕ) (g t : ℝ) :
    (referencedPropagator d (R := R) (J := J) m g t)ᴴ*referencedPropagator d m g t=1 := by
  unfold referencedPropagator
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul]
  simp only [physicalUnitary_gram]
  have hb : Matrix.blockDiagonal (fun _ : R => (1 : Matrix (PhysicalBasis d J m) (PhysicalBasis d J m) ℂ))=1 :=
    Matrix.blockDiagonal_one
  rw [hb,Matrix.submatrix_one_equiv]

def pureReservoirOutput (m : ℕ) (g t : ℝ) (ψ : R×Site d→ℂ) :
    Matrix (ReferencedPhysical R d J m) (ReservoirBasis d J m) ℂ :=
  referencedPropagator d m g t*reservoirInjection d m ψ

/-- The actual pure-reservoir map is an isometry for every normalized
input with its reference, at every time. No random-state hypothesis
is used in this identity. -/
theorem pureReservoirOutput_gram (m : ℕ) (g t : ℝ) (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ=1) :
    (pureReservoirOutput d (J := J) m g t ψ)ᴴ*pureReservoirOutput d (J := J) m g t ψ=(1 : Matrix (ReservoirBasis d J m) (ReservoirBasis d J m) ℂ) := by
  unfold pureReservoirOutput
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (referencedPropagator d (R := R) (J := J) m g t)ᴴ,
    referencedPropagator_gram,Matrix.one_mul,reservoirInjection_gram d m ψ hψ]

#print axioms reservoirInjection_average
#print axioms pureReservoirOutput_gram

end
end FastScramblers
