import NT.NetworkScience.SynchronizationScore.Degree

namespace DCB
open Finset
noncomputable section

theorem left_root_degree_three {h k : ℕ} (hh : 0<h) :
    letI : DecidableRel (network h k).Adj := Classical.decRel _
    (network h k).degree (root h k false)=3 := by
  classical
  let c₀ : Link h := ⟨⟨0,hh⟩,⟨0,by change 0 < (2:ℕ)^1; decide⟩⟩
  let c₁ : Link h := ⟨⟨0,hh⟩,⟨1,by change 1 < (2:ℕ)^1; decide⟩⟩
  let b := root h k true
  let a₀ := head (treeArc (k:=k) false c₀)
  let a₁ := head (treeArc (k:=k) false c₁)
  let v := root h k false
  have ht₀ : tail (treeArc (k:=k) false c₀)=v := by
    simp [tail,treeArc,v,root,rootLayer,parentLayer,c₀]
  have ht₁ : tail (treeArc (k:=k) false c₁)=v := by
    simp [tail,treeArc,v,root,rootLayer,parentLayer,c₁]
  have hb : (network h k).Adj v b := network_arc bridge
  have h₀ : (network h k).Adj v a₀ := ht₀ ▸ network_arc (treeArc false c₀)
  have h₁ : (network h k).Adj v a₁ := ht₁ ▸ network_arc (treeArc false c₁)
  have hb₀ : b≠a₀ := by
    intro h'
    have he : ((tail (bridge : Arc h k)),head (bridge : Arc h k)) =
        (tail (treeArc false c₀),head (treeArc false c₀)) :=
      Prod.ext ht₀.symm h'
    have hh' := endpoints_injective h k he
    cases hh'
  have hb₁ : b≠a₁ := by
    intro h'
    have he : ((tail (bridge : Arc h k)),head (bridge : Arc h k)) =
        (tail (treeArc false c₁),head (treeArc false c₁)) :=
      Prod.ext ht₁.symm h'
    have hh' := endpoints_injective h k he
    cases hh'
  have h₀₁ : a₀≠a₁ := by
    intro h'
    have he : ((tail (treeArc false c₀ : Arc h k)),head (treeArc false c₀ : Arc h k)) =
        (tail (treeArc false c₁),head (treeArc false c₁)) :=
      Prod.ext (ht₀.trans ht₁.symm) h'
    have hh' := endpoints_injective h k he
    have heq : c₀=c₁ := by simpa [treeArc] using hh'
    have hi := congrArg (fun c : Link h=>c.2.val) heq
    change 0=1 at hi
    omega
  let S : Finset (Vertex h k) := {b,a₀,a₁}
  have hS : S.card=3 := by
    rw [show S=insert b (insert a₀ {a₁}) by rfl,
      Finset.card_insert_of_notMem (by simp [hb₀,hb₁]),
      Finset.card_insert_of_notMem (by simp [h₀₁])]
    simp
  have hsub : S ⊆ (network h k).neighborFinset v := by
    intro x hx
    have hx' : x=b ∨ x=a₀ ∨ x=a₁ := by simpa [S] using hx
    rcases hx' with rfl|rfl|rfl
    · exact (SimpleGraph.mem_neighborFinset _ _ _).2 hb
    · exact (SimpleGraph.mem_neighborFinset _ _ _).2 h₀
    · exact (SimpleGraph.mem_neighborFinset _ _ _).2 h₁
  have hl := card_le_card hsub
  rw [hS] at hl
  exact le_antisymm (network_degree_at_most_three hh v) hl

#print axioms left_root_degree_three

end
end DCB
