import NT.GeometryAndTopology.TraceIndecomposability.Chart

namespace FGTrace

variable {I R Charts : Type*} [DecidableEq I] [CommRing R]

abbrev Monodromy (R : Type*) [CommRing R] :=
  SurfaceGroup →* Matrix.SpecialLinearGroup (Fin 2) R

def xTrace (ρ : Monodromy R) : R := ((ρ cuffA).val).trace
def yTrace (ρ : Monodromy R) : R := ((ρ cuffB).val).trace
def zTrace (ρ : Monodromy R) : R :=
  -(((ρ cuffA).val) * ((ρ cuffB).val)).trace

def tracePower (ρ : Monodromy R) (w : SurfaceGroup) (n : ℕ) : R :=
  (((ρ w)^n).val).trace

theorem tracePower_witness (ρ : Monodromy R) :
    tracePower ρ witnessLoop 2 = first (xTrace ρ) (zTrace ρ) +
      second (xTrace ρ) (yTrace ρ) (zTrace ρ) := by
  calc
    _ = traceLoop ((ρ cuffA).val) ((ρ cuffB).val) := by
      simp [tracePower,witnessLoop,traceLoop,pow_two,map_mul,map_inv]
    _ = _ := trace_split _ _ (ρ cuffA).prop (ρ cuffB).prop rfl rfl (by simp [zTrace])

/-- The determinant-one trace of the second power does not depend on which
projectively equivalent determinant-one lift is used. -/
theorem even_trace_projective (A : Mat₂ R) (u : R) (hA : A.det = 1)
    (hu : (u • A).det = 1) : ((u • A)*(u • A)).trace = (A*A).trace := by
  have hs : u^2 = 1 := by
    simpa [Matrix.det_smul,hA] using hu
  rw [trace_square,trace_square,hu,hA,Matrix.trace_smul]
  change (u * A.trace)^2 - 2 * 1 = A.trace^2 - 2 * 1
  rw [mul_pow,hs,one_mul]

/-- Only the marked rank-two atlas, its chosen positive lift signs, and its
shear pullbacks are inputs. These are the geometric representation data
for the source; chart positivity of the two functions is not an input. -/
structure TraceModel (I R Charts : Type*) [DecidableEq I] [CommRing R] where
  ρ : Monodromy R
  chosenChart : Charts
  chart : Charts → ShearChart I R (xTrace ρ) (yTrace ρ) (zTrace ρ)

def PositiveInAtlas (D : TraceModel I R Charts) (f : R) : Prop :=
  ∀ C : Charts, ∃ q : Laurent I, Positive q ∧ (D.chart C).embed (doubleLaurent q) = f

def Splits (D : TraceModel I R Charts) (f : R) : Prop :=
  ∃ g h : R, g ≠ 0 ∧ h ≠ 0 ∧ PositiveInAtlas D g ∧ PositiveInAtlas D h ∧ f = g+h

theorem rank_two_square_decomposition (D : TraceModel I R Charts) :
    witnessLoop ≠ 1 ∧ ¬ Peripheral witnessLoop ∧ Splits D (tracePower D.ρ witnessLoop 2) := by
  refine ⟨nonperipheral_witness.1,nonperipheral_witness.2,?_,?_,?_,?_,?_,?_,?_⟩
  · exact first (xTrace D.ρ) (zTrace D.ρ)
  · exact second (xTrace D.ρ) (yTrace D.ρ) (zTrace D.ρ)
  · exact (D.chart D.chosenChart).first_ne_zero
  · exact (D.chart D.chosenChart).second_ne_zero
  · intro C; exact (D.chart C).first_integral
  · intro C; exact (D.chart C).second_integral
  · exact tracePower_witness D.ρ

/-- The indecomposability implication in Conjecture 9.1, restricted even
to nontrivial nonperipheral curves and power two in rank two. -/
def RankTwoTraceAtomicity (D : TraceModel I R Charts) : Prop :=
  ∀ w : SurfaceGroup, w ≠ 1 → ¬ Peripheral w → ¬ Splits D (tracePower D.ρ w 2)

theorem not_rank_two_trace_atomicity (D : TraceModel I R Charts) :
    ¬ RankTwoTraceAtomicity D := by
  intro h
  obtain ⟨hne,hnp,hs⟩ := rank_two_square_decomposition D
  exact h witnessLoop hne hnp hs

#print axioms even_trace_projective
#print axioms rank_two_square_decomposition
#print axioms not_rank_two_trace_atomicity

end FGTrace
