import NT.Combinatorics.DickeyRosenberg.StrictFork

namespace DickeyRosenberg
open Set

theorem no_transport_preimage {A C : Tree} {cap cap' : ℕ} {I I' : Set ℕ}
    (hA : A ≼ₕ C) (hc : cap' = cap) (hI : I'=I) (y : Filled C cap I)
    (hY : ∀ x : Filled A cap I, (hA cap I).some x ≠ y)
    (x : Filled A cap' I') :
    ((hA cap' I').some x).val ≠ y.val := by
  subst cap'
  subst I'
  exact fun h => hY x (Subtype.ext h)

theorem serialStrict_forkLeft {A C : Tree} (hS : serialStrict A C) (hA : A ≼ₕ C) (B : Tree) :
    serialStrict (.fork A B) (.fork C B) := by
  let X := Tree.fork A B
  let Y := Tree.fork C B
  have hSize : Y.internal=X.internal := by dsimp [X,Y,Tree.internal]; rw [hS.1]
  refine ⟨hSize.symm,?_⟩
  intro b cap hcap
  let S := edgeSlots b X.internal
  let z := b+C.internal+B.internal+1
  let I := edgeSlots (b+B.internal) A.internal
  have hz : z=b+X.internal := by
    dsimp [z,X,Tree.internal]
    rw [hS.1]
    omega
  have hp : b+B.internal+A.internal<z := by
    dsimp [z]
    rw [hS.1]
    omega
  let eA := (hA z I).some
  have hlt := hS.2 (b+B.internal) z hp
  have hmiss : ¬ Function.Surjective eA := by
    intro h
    exact (not_le_of_gt hlt) (Nat.card_le_card_of_surjective eA h)
  obtain ⟨y,hy⟩ : ∃ y : Filled C z I, ∀ x : Filled A z I, eA x ≠ y := by
    unfold Function.Surjective at hmiss
    push Not at hmiss
    exact hmiss
  have hyZ : 0<z := by dsimp [z]; omega
  have hzc : z<cap := hz.trans_lt hcap
  have hRb : b+B.internal < z := by dsimp [z]; omega
  let g : Filled Y cap S := ⟨graft z y.val (serial B b),
    graft_filling hyZ hzc y.property.1 (serial_filling B b z hRb), by
      rw [used_graft,y.property.2,serial_used]
      ext k
      change k∈{z} ∪ I ∪ Ioc b (b+B.internal) ↔ k∈Ioc b (b+X.internal)
      simp only [mem_union,mem_singleton_iff,mem_Ioc,I,edgeSlots]
      dsimp [X,Tree.internal,z]
      -- Both subtree intervals and the last singleton form one consecutive interval.
      have he := hS.1
      omega⟩
  let e : Filled X cap S → Filled Y cap S := mapFork hA (dominates_refl B)
  apply cap_card_strict e (mapFork_injective hA _)
  intro hs
  obtain ⟨f,hf⟩ := hs g
  let J := used A.positions (limb f.val false)
  have hF := split_filling f.property.1
  let x : Filled A (f.val []) J := ⟨_,hF.2.2.1,rfl⟩
  let out := (hA (f.val []) J).some x
  let JR := used B.positions (limb f.val true)
  let xr : Filled B (f.val []) JR := ⟨_,hF.2.2.2,rfl⟩
  let outR := ((dominates_refl B) (f.val []) JR).some xr
  have hh : graft (f.val []) out.val outR.val =
      graft z y.val (serial B b) := congrArg Subtype.val hf
  obtain ⟨hEq,hL,_⟩ := graft_inj hh
  have hI : J=I := out.property.2.symm.trans ((congrArg (used C.positions) hL).trans y.property.2)
  exact no_transport_preimage hA hEq hI y hy x hL

theorem serialStrict_forkRight {A C : Tree} (hS : serialStrict A C) (hA : A ≼ₕ C) (B : Tree) :
    serialStrict (.fork B A) (.fork B C) := by
  apply serialStrict_pre (fork_swap B A)
  · simp [Tree.internal,Nat.add_comm]
  · apply serialStrict_trans (serialStrict_forkLeft hS hA B) (fork_swap C B)
    simp [Tree.internal,Nat.add_comm]

theorem not_subset_of_join_size_lt {A B : Tree} (h : A.size < (A.join B).size) :
    ∃ p, p∈B.positions ∧ p∉A.positions := by
  obtain ⟨p,hp,hn⟩ := position_outside h
  rw [Tree.positions_join] at hp
  exact ⟨p,hp.resolve_left hn,hn⟩

theorem serialStrict_historyCount {A B : Tree} (hs : serialStrict A B) :
    historyCount A A.internal < historyCount B A.internal := by
  have h := hs.2 0 (A.internal+1) (by omega)
  have he : edgeSlots 0 A.internal = eventSlots A.internal := by
    ext j
    simp only [edgeSlots,eventSlots,mem_Ioc,mem_Icc,Nat.zero_add]
    omega
  rwa [he] at h

end DickeyRosenberg
