/- Frozen reference for family 039. Keep separate from the candidate import graph. -/
import NT.MathematicalPhysics.KitaevSquares.Exact
import NT.MathematicalPhysics.KitaevSquares.LocalTerms
import NT.MathematicalPhysics.KitaevSquares.FiniteFlip
import NT.MathematicalPhysics.KitaevSquares.QuantumReset

namespace LocalSquares

open scoped InnerProductSpace

noncomputable section

theorem positive_graph {u v : GNS} (h : HGraph u v) : 0≤(inner ℂ u v).re := by
  have hr : HasSum (fun F : Config=>(inner ℂ (u F) (v F)).re) (inner ℂ u v).re :=
    (lp.hasSum_inner u v).mapL Complex.reCLM
  rw [←hr.tsum_eq]
  apply tsum_nonneg
  intro F
  have en : 0≤energy F := by
    by_cases hF : F=∅
    · simp [hF,energy_vacuum]
    · exact zero_le_one.trans (energy_gap hF)
  rw [h F,RCLike.inner_apply]
  rw [show (energy F:ℂ)*u F*starRingEnd ℂ (u F) =
       (energy F:ℂ)*(u F*starRingEnd ℂ (u F)) by ring,
      Complex.mul_conj,←Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonneg en (Complex.normSq_nonneg _)

theorem X_disjoint_comp {D E : Config} (h : Disjoint D E) :
    (X D).comp (X E)=X (D∪E) := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext F
  change u (toggle E (toggle D F))=u (toggle (D∪E) F)
  apply congrArg (fun G : Config=>u G)
  ext x
  simp only [mem_toggle,Finset.mem_union]
  have he : x∈D → x∉E := fun hd he=>Finset.disjoint_left.mp h hd he
  tauto

theorem exact_flip_generator_on_vacuum : FlipGeneratorOnVacuum localFlipGenerator :=
  concrete_flip_action _ (fun D _ _ _ hab hc=>localFlipGenerator_is_commutator D hab hc)

/-- Counterexample to the stronger exact-representation clause in D.1.2.
No rapidly local vacuum annihilators give the same local generator, even
when equality ignores all additive constants. -/
theorem exact_local_squares_false (Y : Site→Op) (hY : ∀ j, Y j vacuum=0)
    (hX : fastEuclideanX Y) :
    ¬ ∀ F : Config, HasSum (fun j=>comm (square (Y j)) (X F)) (localFlipGenerator F) :=
  no_local_generator_squares Y hY hX _ exact_flip_generator_on_vacuum

#print axioms exact_local_squares_false
#print axioms no_exact_squares
#print axioms positive_graph
#print axioms kraus_unique_product
end
end LocalSquares
