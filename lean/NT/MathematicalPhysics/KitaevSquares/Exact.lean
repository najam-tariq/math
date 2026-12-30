import NT.MathematicalPhysics.KitaevSquares.Obstruction
import NT.MathematicalPhysics.KitaevSquares.Diagonal

namespace LocalSquares

open scoped InnerProductSpace

noncomputable section

/-- Euclidean lattice distance in the source locality condition. -/
def latticeDistance (j x : Site) : ℝ :=
  Real.sqrt (((j.1-x.1).natAbs:ℝ)^2+((j.2-x.2).natAbs:ℝ)^2)

theorem cheb_le_euclidean (j x : Site) : (cheb j x:ℝ)≤latticeDistance j x := by
  have hh : (((j.1-x.1).natAbs:ℝ)^2+((j.2-x.2).natAbs:ℝ)^2)≥0 := by positivity
  unfold cheb latticeDistance
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · exact (Real.le_sqrt (by positivity) hh).mpr (by linarith [sq_nonneg ((j.2-x.2).natAbs:ℝ)])
  · exact (Real.le_sqrt (by positivity) hh).mpr (by linarith [sq_nonneg ((j.1-x.1).natAbs:ℝ)])

def fastEuclideanX (Y : Site→Op) : Prop :=
  ∀ b : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ j x, ‖comm (Y j) (X {x})‖≤C/(1+latticeDistance j x)^b

theorem sourceX_implies_fastX {Y : Site→Op} (h : fastEuclideanX Y) : fastX Y := by
  intro b
  obtain ⟨C,hC,hB⟩ := h b
  refine ⟨C,hC,fun j x=>(hB j x).trans ?_⟩
  apply div_le_div_of_nonneg_left hC (by positivity)
  have hj := cheb_le_euclidean j x
  gcongr

/-- Equality of all shifted diagonal energies is already impossible.
In particular the argument allows non-diagonal bounded operators Y. -/
theorem no_exact_squares (Y : Site→Op) (hY : ∀ j, Y j vacuum=0)
    (hX : fastEuclideanX Y) :
    ¬ ∀ F : Config, HasSum (fun j=>‖Y j (ket F)‖^2) (energy F) := by
  intro h
  obtain ⟨A,hA⟩ := operatorProfile Y hY (sourceX_implies_fastX hX)
  apply no_profile_exact A
  intro k s
  simpa only [Profile.samplePower,hA] using h (sample k s)

/-- Values of a candidate Heisenberg commutator on the vacuum can be compared
without choosing any additive scalar for the infinite Hamiltonian. -/
def FlipGeneratorOnVacuum (D : Config→Op) : Prop :=
  ∀ F, D F vacuum = (energy F:ℂ) • ket F

theorem generator_matrixElement {D : Config→Op} (h : FlipGeneratorOnVacuum D) (F : Config) :
    matrixElement F (D F)=energy F := by
  rw [matrixElement_apply,h F,inner_smul_right,inner_ket,ket]
  simp only [lp.single_apply_self,mul_one,Complex.ofReal_re]

/-- The necessary vacuum action is fixed by the concrete diagonal Hamiltonian
on the two vectors in the commutator, independent of additive constants. -/
theorem concrete_flip_action (D : Config→Op)
    (hD : ∀ F : Config, ∀ a b c : GNS, HGraph a b → HGraph (X F a) c →
      D F a = c-X F b) :
    FlipGeneratorOnVacuum D := by
  intro F
  have hk : HGraph (X F vacuum) ((energy F:ℂ) • ket F) := by
    rw [X_vacuum]
    exact graph_ket F
  rw [hD F vacuum 0 _ graph_vacuum hk,map_zero,sub_zero]

theorem no_local_generator_squares (Y : Site→Op) (hY : ∀ j, Y j vacuum=0)
    (hX : fastEuclideanX Y) (D : Config→Op) (hD : FlipGeneratorOnVacuum D) :
    ¬ ∀ F : Config, HasSum (fun j=>comm (square (Y j)) (X F)) (D F) := by
  intro h
  apply no_exact_squares Y hY hX
  intro F
  have h' := ((h F).mapL (matrixElementC F)).mapL Complex.reCLM
  change HasSum (fun j=>matrixElement F (comm (square (Y j)) (X F)))
    (matrixElement F (D F)) at h'
  simpa only [square_flip_energy _ (hY _),generator_matrixElement hD] using h'

#print axioms no_exact_squares
#print axioms no_local_generator_squares

end
end LocalSquares
