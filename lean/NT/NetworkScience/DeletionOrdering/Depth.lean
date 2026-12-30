import NT.NetworkScience.DeletionOrdering.Branching

open Set Filter Finset
open scoped Topology BigOperators

namespace Newman
noncomputable section

namespace Kernel

variable {I : Type*} [Fintype I]

/-- The recursion for reaching depth n. The terminal test at depth zero
succeeds without examining any more stubs. -/
def reach (P : Kernel I) (k : I→ℕ) (s : I→Chance) : ℕ → I → Chance
  | 0 => fun _ => oneChance
  | n+1 => P.step k s (P.reach k s n)

lemma reach_anti (P : Kernel I) (k : I→ℕ) (s : I→Chance) :
    Antitone (P.reach k s) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact fun i => (P.reach k s 1 i).2.2
  | succ n h => exact (P.step k s).monotone h

lemma survival_le_reach (P : Kernel I) (k : I→ℕ) (s : I→Chance) (n : ℕ) :
    P.survival k s ≤ P.reach k s n := by
  induction n with
  | zero => exact fun i => (P.survival k s i).2.2
  | succ n ih =>
    change _ ≤ P.step k s (P.reach k s n)
    have he : P.step k s (P.survival k s) = P.survival k s := (P.step k s).map_gfp
    exact he.ge.trans ((P.step k s).monotone ih)

lemma response_tendsto (P : Kernel I) (k : I→ℕ) (s : I→Chance)
    {β : Type*} {l : Filter β} {x : β→I→Chance} {v : I→Chance}
    (h : ∀ j, Tendsto (fun a => (x a j:ℝ)) l (𝓝 (v j:ℝ))) (i : I) :
    Tendsto (fun a => P.response k s (x a) i) l (𝓝 (P.response k s v i)) := by
  unfold response success
  apply tendsto_finset_sum
  intro j _
  exact tendsto_const_nhds.mul
    (tendsto_const_nhds.sub ((tendsto_const_nhds.sub (h j)).pow _))

/-- The greatest fixed point is selected by decreasing depth probabilities. -/
theorem tendsto_reach_survival (P : Kernel I) (k : I→ℕ) (s : I→Chance) (i : I) :
    Tendsto (fun n => (P.reach k s n i:ℝ)) atTop (𝓝 (P.survival k s i:ℝ)) := by
  let z (j : I) := ⨅ n : ℕ, (P.reach k s n j:ℝ)
  have hb (j : I) : BddBelow (range fun n => (P.reach k s n j:ℝ)) :=
    ⟨0, by rintro _ ⟨n,rfl⟩; exact (P.reach k s n j).2.1⟩
  have hz₀ (j : I) : 0 ≤ z j := le_ciInf fun n => (P.reach k s n j).2.1
  have hz₁ (j : I) : z j ≤ 1 := (ciInf_le (hb j) 0).trans (P.reach k s 0 j).2.2
  let v (j : I) : Chance := ⟨z j,hz₀ j,hz₁ j⟩
  have hl (j : I) : Tendsto (fun n => (P.reach k s n j:ℝ)) atTop (𝓝 (v j:ℝ)) :=
    tendsto_atTop_ciInf (fun _ _ h => P.reach_anti k s h j) (hb j)
  have hv (j : I) : (v j:ℝ)=P.response k s v j := by
    have hd := P.response_tendsto k s hl j
    have hs : Tendsto (fun n => (P.reach k s (n+1) j:ℝ)) atTop (𝓝 (v j:ℝ)) :=
      (hl j).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hs hd
  have hle : v ≤ P.survival k s := P.le_survival k s v (fun j => (hv j).le)
  have hge : P.survival k s ≤ v := by
    intro j
    change (P.survival k s j:ℝ) ≤ z j
    exact le_ciInf (fun n => P.survival_le_reach k s n j)
  rw [le_antisymm hge hle]
  exact hl i

#print axioms tendsto_reach_survival

end Kernel

end
end Newman
