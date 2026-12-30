import NT.QuantumInformation.BellInjection.MixedBathEvolution

open Finset Matrix
open scoped BigOperators Classical Matrix
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]

def uniformBathMass (J : Type*) [Fintype J] (m : ℕ) : ℂ :=
  (((2*m:ℕ):ℂ)^Fintype.card J)⁻¹

/-- A slice of the input across reference labels: the input matrix is
on A, while C and all spectators are maximally mixed. -/
def physicalPreparedBlock {J : Type*} [Fintype J] (m : ℕ)
    (M : Matrix (Site d) (Site d) ℂ) :
    Matrix (PhysicalBasis d J m) (PhysicalBasis d J m) ℂ :=
  Matrix.blockDiagonal (fun _ : BathBasis J m => uniformBathMass J m • appendMixedHub d M)

def physicalMixedEvolution {J : Type*} [Fintype J] (m : ℕ) (g t : ℝ)
    (M : Matrix (Site d) (Site d) ℂ) :
    Matrix (PhysicalBasis d J m) (PhysicalBasis d J m) ℂ :=
  let U := NormedSpace.exp (evolutionScalar t • physicalHamiltonian d (J := J) m g)
  U*physicalPreparedBlock d m M*Uᴴ

lemma physicalMixedEvolution_blocks {J : Type*} [Fintype J] (m : ℕ) (g t : ℝ)
    (M : Matrix (Site d) (Site d) ℂ) :
    physicalMixedEvolution d (J := J) m g t M =
      Matrix.blockDiagonal (fun σ : BathBasis J m => uniformBathMass J m •
        (bellEvolution d (g*t*bathField σ)*appendMixedHub d M*(bellEvolution d (g*t*bathField σ))ᴴ)) := by
  unfold physicalMixedEvolution physicalPreparedBlock
  simp only [physical_evolution_blocks,Matrix.blockDiagonal_conjTranspose]
  rw [← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
  congr 1
  funext σ
  simp only [Pi.mul_apply,mul_smul_comm,smul_mul_assoc,Pi.star_apply,Matrix.star_eq_conjTranspose]

lemma bathField_sum {V H : Type*} [Fintype V] [Fintype H] {m : ℕ}
    (σ : BathBasis V m) (τ : BathBasis H m) :
    bathField (Sum.elim σ τ)=bathField σ+bathField τ := by
  unfold bathField
  rw [Fintype.sum_sum_type]
  rfl

lemma uniformBathMass_sum (V H : Type*) [Fintype V] [Fintype H] (m : ℕ) :
    uniformBathMass (V⊕H) m=uniformBathMass V m*uniformBathMass H m := by
  unfold uniformBathMass
  rw [Fintype.card_sum,pow_add,mul_inv]

/-- Retain the two hubs and the visible bath coordinates, taking an
ordinary partial trace over the hidden physical coordinates. -/
def observedBathBlock {V H : Type*} [Fintype H] {m : ℕ}
    (M : Matrix (PhysicalBasis d (V⊕H) m) (PhysicalBasis d (V⊕H) m) ℂ)
    (σ τ : BathBasis V m) : Matrix (Hubs d) (Hubs d) ℂ :=
  fun x y => ∑ ξ : BathBasis H m, M (x,Sum.elim σ ξ) (y,Sum.elim τ ξ)

/-- Before tracing either hub, the reduced observed bath state is
block diagonal. Each visible string's block has its exact uniform
weight, times the normalized hidden-phase average. -/
theorem physical_hidden_trace {V H : Type*} [Fintype V] [Fintype H]
    (m : ℕ) (g t : ℝ) (M : Matrix (Site d) (Site d) ℂ) (σ τ : BathBasis V m) :
    observedBathBlock d (physicalMixedEvolution d (J := V⊕H) m g t M) σ τ =
      if σ=τ then uniformBathMass V m •
        hiddenAveragedEvolution d H m g t (bathField σ) (appendMixedHub d M) else 0 := by
  rw [physicalMixedEvolution_blocks]
  by_cases h : σ=τ
  · subst τ
    rw [if_pos rfl]
    ext x y
    unfold observedBathBlock hiddenAveragedEvolution
    simp only [Matrix.blockDiagonal_apply_eq,bathField_sum,uniformBathMass_sum,Matrix.smul_apply,
      smul_eq_mul,Matrix.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    unfold uniformBathMass
    ring
  · rw [if_neg h]
    ext x y
    unfold observedBathBlock
    rw [Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro ξ _
    have hx : Sum.elim σ ξ≠Sum.elim τ ξ := fun he =>
      h (funext fun v => congrFun he (Sum.inl v))
    exact Matrix.blockDiagonal_apply_ne _ _ _ hx

theorem physical_hidden_trace_reference {R V H : Type*} [Fintype V] [Fintype H]
    (m : ℕ) (g t : ℝ) (ρ : Matrix (R×Site d) (R×Site d) ℂ)
    (r s : R) (σ : BathBasis V m) :
    observedBathBlock d (physicalMixedEvolution d (J := V⊕H) m g t (referenceSlice d ρ r s)) σ σ =
      uniformBathMass V m •
        hiddenAveragedEvolution d H m g t (bathField σ) (appendMixedHub d (referenceSlice d ρ r s)) := by
  rw [physical_hidden_trace,if_pos rfl]

#print axioms physical_hidden_trace
#print axioms physical_hidden_trace_reference

end
end FastScramblers
