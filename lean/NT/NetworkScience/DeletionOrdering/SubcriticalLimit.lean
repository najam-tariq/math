import NT.NetworkScience.DeletionOrdering.FiniteAbsence
import NT.NetworkScience.DeletionOrdering.Reversal
import NT.NetworkScience.DeletionOrdering.Depth

open Set Filter Finset
open scoped Topology BigOperators

namespace Newman
noncomputable section

/-- Chance that a retained uniformly sampled seed has a forward
branch reaching beyond depth d in the generating-function model. -/
def rootedReach (P : Kernel Type3) (s : Type3→Chance) (d : ℕ) : ℝ :=
  ∑ i, vertex i * (s i:ℝ) * success (degree i) (P.reach excess s d i)

theorem rootedReach_tendsto (P : Kernel Type3) (s : Type3→Chance) :
    Tendsto (rootedReach P s) atTop (𝓝 (giantMass P s)) := by
  unfold rootedReach giantMass success
  apply tendsto_finset_sum
  intro i _
  exact tendsto_const_nhds.mul
    (tendsto_const_nhds.sub ((tendsto_const_nhds.sub (P.tendsto_reach_survival excess s i)).pow _))

/-- Exact discharge of the subcritical limiting argument if the given
ensembles converge on the bounded-radius event. The only ensemble
input beyond the degree bound and growth is local convergence. -/
theorem subcritical_from_local_limit
    {V Ω : ℕ→Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, DecidableEq (V n)] [∀ n, Fintype (Ω n)]
    (G : ∀ n, Ω n→SimpleGraph (V n)) [∀ n o, DecidableRel (G n o).Adj]
    (w : ∀ n, Ω n→ℝ) (hw : ∀ n o, 0≤w n o)
    (D : ℕ) (hD : ∀ n o v, (G n o).degree v≤D)
    (hSize : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (P : Kernel Type3) (s : Type3→Chance) (hP : giantMass P s = 0)
    (hLocal : ∀ d, Tendsto (fun n => expectedDistant (G n) (w n) d) atTop (𝓝 (rootedReach P s d)))
    {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => linearProbability (G n) (w n) ε) atTop (𝓝 0) :=
  absence_of_giant_of_local_decay G w hw D hD hSize (rootedReach P s) hLocal
    (hP ▸ rootedReach_tendsto P s) hε

#print axioms subcritical_from_local_limit

end
end Newman
