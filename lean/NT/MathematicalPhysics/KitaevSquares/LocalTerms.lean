import NT.MathematicalPhysics.KitaevSquares.Hamiltonian

namespace LocalSquares

open Finset

noncomputable section

/-- The constant shift is carried by the unique cheap bond only. -/
def normalizedBond {m : ℕ} (s : Spin m) (e : V m) : ℝ :=
  weight e*bit (bad s e)-bit (lastEdge e)

theorem normalizedBond_bound {m : ℕ} (s : Spin m) (e : V m) :
    |normalizedBond s e|≤2 := by
  unfold normalizedBond weight bit
  cases he : lastEdge e <;> cases hb : bad s e <;> norm_num [he,hb]

theorem unique_cheap {m : ℕ} (hm : 0<m) (e : V m) :
    lastEdge e = decide (e=last hm) := by
  unfold lastEdge
  apply decide_eq_decide.mpr
  constructor
  · intro h; apply Fin.ext; dsimp [last]; omega
  · intro h; subst e; dsimp [last]; omega

theorem perimeter_as_local_terms {m : ℕ} (hm : 0<m) (s : Spin m) :
    perimeterEnergy hm s=(∑ e : V m, normalizedBond s e)+bit (s (pin hm)) := by
  have hsum : ∑ e : V m, bit (lastEdge e)=1 := by
    simp_rw [unique_cheap hm,bit,decide_eq_true_iff]
    rw [sum_ite_eq',if_pos (mem_univ _)]
  unfold perimeterEnergy normalizedBond
  rw [sum_sub_distrib,hsum]
  ring

theorem vacuum_each_bond {m : ℕ} (e : V m) :
    normalizedBond (zeroSpin (m:=m)) e=0 := by
  unfold normalizedBond weight zeroSpin bad
  cases h : lastEdge e <;> norm_num [h,bit]

theorem cage_terms_nearest (k : ℕ) (e : V (width k)) :
    gridAdjacent (embedded k e) (embedded k (next e)) :=
  (translated_adjacent (xOrigin k) _ _).mpr (sq_walk e)

def interactionPresent (x y : Site) : Prop :=
  Bond x y ∨ (gridAdjacent x y ∧ ¬ Bond x y)

theorem full_grid_interaction (x y : Site) : interactionPresent x y↔gridAdjacent x y := by
  classical
  constructor
  · rintro (h|h)
    · exact bond_adjacent h
    · exact h.1
  · intro h
    by_cases he : Bond x y
    · exact Or.inl he
    · exact Or.inr ⟨h,he⟩

#print axioms perimeter_as_local_terms

end
end LocalSquares
