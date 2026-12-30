import NT.Combinatorics.ComparableSorting.GreedyFailure
import NT.Combinatorics.ComparableSorting.GreedyMatching

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] (N : A → Finset A)

theorem failure_on_three {a b c : A}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hba : a∈N b) (hcb : b∈N c) (hac' : c∉N a) :
    GreedyFailure N [b,c,a] ({a,b,c}:Finset A) := by
  have hA : a∈N b ∩ ({a,b,c}:Finset A) := Finset.mem_inter.mpr ⟨hba,by simp⟩
  refine GreedyFailure.next _ _ _ _ hA ?_
  have hB : b∈N c ∩ (({a,b,c}:Finset A).erase a) :=
    Finset.mem_inter.mpr ⟨hcb,Finset.mem_erase.mpr ⟨hab.symm,by simp⟩⟩
  refine GreedyFailure.next _ _ _ _ hB ?_
  apply GreedyFailure.stuck
  ext i
  simp only [Finset.mem_inter,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,
    iff_false]
  rintro ⟨hi,h1,h2,h3⟩
  rcases h3 with ha | hb | hc
  · exact h2 ha
  · exact h1 hb
  · exact hac' (hc ▸ hi)

theorem failure_after_diagonal (prefixRows tail : List A) (C : Finset A)
    (hn : prefixRows.Nodup) (hC : prefixRows.toFinset ⊆ C)
    (hN : ∀ x ∈ prefixRows, x∈N x) (h : GreedyFailure N tail (C \ prefixRows.toFinset)) :
    GreedyFailure N (prefixRows++tail) C := by
  induction prefixRows generalizing C with
  | nil => simpa using h
  | cons i pre ih =>
    have hi : i∈C := hC (List.mem_toFinset.mpr (List.mem_cons_self ..))
    refine GreedyFailure.next _ _ _ _ (Finset.mem_inter.mpr
      ⟨hN i (List.mem_cons_self ..),hi⟩) ?_
    have hnd := (List.nodup_cons.mp hn).2
    have hi' := (List.nodup_cons.mp hn).1
    have hsub : pre.toFinset ⊆ C.erase i := by
      intro x hx
      have hx' := List.mem_toFinset.mp hx
      exact Finset.mem_erase.mpr ⟨fun he => hi' (he ▸ hx'),hC
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hx'))⟩
    have he : C.erase i \ pre.toFinset = C \ (i::pre).toFinset := by
      ext j
      simp only [Finset.mem_sdiff,Finset.mem_erase,List.mem_toFinset,List.mem_cons,not_or]
      tauto
    exact ih _ hnd hsub (fun j hj => hN j (List.mem_cons_of_mem _ hj)) (he.symm ▸ h)

#print axioms failure_on_three
#print axioms failure_after_diagonal

end
end ComparableSorting
