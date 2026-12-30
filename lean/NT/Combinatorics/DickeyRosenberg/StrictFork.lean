import NT.Combinatorics.DickeyRosenberg.StrictMoves

namespace DickeyRosenberg
open Set

theorem closed_root {A : Set Position} (hA : Closed A) {p : Position} (hp : p∈A) : []∈A := by
  induction p with
  | nil => exact hp
  | cons b p ih => exact ih (hA hp)

theorem first_exclusive {A B : Set Position} (hA : Closed A)
    (hR : []∈B) {p : Position} (hp : p∈A) (hn : p∉B) :
    ∃ q : Position, q∈A ∩ B ∧ ∃ b : Bool, b::q∈A ∧ b::q∉B := by
  classical
  induction p with
  | nil => exact (hn hR).elim
  | cons bit p ih =>
    have h := hA hp
    by_cases hP : p∈B
    · exact ⟨p,⟨h,hP⟩,bit,hp,hn⟩
    · exact ih h hP

theorem serialStrict_outer {A B : Tree}
    (hAex : ∃ p, p∈A.positions ∧ p∉B.positions)
    (hBex : ∃ p, p∈B.positions ∧ p∉A.positions) :
    serialStrict (.fork A B) (.fork (A.join B) (A.meet B)) := by
  let X := Tree.fork A B
  let Y := Tree.fork (A.join B) (A.meet B)
  have hSize : Y.internal=X.internal := by
    have hs := A.sizes_join_meet B
    simp only [Tree.size_eq_internal] at hs
    dsimp [X,Y,Tree.internal]
    omega
  refine ⟨hSize.symm,?_⟩
  intro b cap hcap
  let S := edgeSlots b X.internal
  let e : Filled X cap S → Filled Y cap S := polarForkMap A B
  have he : Function.Injective e := polarForkMap_injective A B
  apply cap_card_strict e he
  intro hs
  let g : Filled Y cap S := ⟨serial Y b,serial_filling Y b cap (by rwa [hSize]),
    by simp only [serial_used,hSize,S,edgeSlots]⟩
  obtain ⟨f,hf⟩ := hs g
  let q : Pair := ⟨limb f.val false,limb f.val true⟩
  let q' := q.polarize A.positions B.positions
  let D := (A.meet B).internal
  have heq : graft (f.val []) q'.left q'.right =
      graft (b+(A.join B).internal+D+1)
        (serial (A.join B) (b+D)) (serial (A.meet B) b) := congrArg Subtype.val hf
  obtain ⟨hz,heL,heR⟩ := graft_inj heq
  have hUL (p : Position) (hp : p∈A.positions ∪ B.positions) : b+D<q'.left p := by
    rw [heL]
    have hu : serial (A.join B) (b+D) p ∈
        used (A.join B).positions (serial (A.join B) (b+D)) :=
      ⟨p,by rwa [Tree.positions_join],rfl⟩
    rw [serial_used] at hu
    exact hu.1
  have hUR (p : Position) (hp : p∈A.positions ∩ B.positions) : q'.right p≤b+D := by
    rw [heR]
    have hu : serial (A.meet B) b p ∈ used (A.meet B).positions (serial (A.meet B) b) :=
      ⟨p,by rwa [Tree.positions_meet],rfl⟩
    rw [serial_used] at hu
    exact hu.2
  have hlow (p : Position) (hp : p∈A.positions ∩ B.positions) : q.low p=q'.right p := by
    rw [←(Pair.polarized_sort q hp).1]
    exact min_eq_right ((hUR p hp).trans (hUL p (Or.inl hp.1)).le)
  have hhigh (p : Position) (hp : p∈A.positions ∩ B.positions) : q.high p=q'.left p := by
    rw [←(Pair.polarized_sort q hp).2]
    exact max_eq_left ((hUR p hp).trans (hUL p (Or.inl hp.1)).le)
  have hlink (u : Position) (hu : u∈A.positions ∩ B.positions) :
      Relation.EqvGen (q.Link A.positions B.positions) u [] := by
    induction u with
    | nil => exact .refl _
    | cons bit p ih =>
      have hp : p∈A.positions ∩ B.positions := ⟨A.closed hu.1,B.closed hu.2⟩
      have hl : q.Link A.positions B.positions p (bit::p) := by
        refine ⟨hp,hu,⟨bit,rfl⟩,?_⟩
        rw [hlow p hp,hhigh _ hu]
        exact ((hUR p hp).trans_lt (hUL _ (Or.inl hu.1))).le
      exact .trans _ _ _ (.symm _ _ (.rel _ _ hl)) (ih hp)
  obtain ⟨p,hp,hpn⟩ := hAex
  obtain ⟨r,hr,hrn⟩ := hBex
  obtain ⟨u,hu,bit,hU,hUn⟩ := first_exclusive A.closed (closed_root B.closed hr) hp hpn
  obtain ⟨v,hv,bit',hV,hVn⟩ := first_exclusive B.closed (closed_root A.closed hp) hr hrn
  have huv : Relation.EqvGen (q.Link A.positions B.positions) u v :=
    .trans _ _ _ (hlink u hu) (.symm _ _ (hlink v ⟨hv.2,hv.1⟩))
  obtain ⟨_,_,hL,hR⟩ := split_filling f.property.1
  have huvEq := Pair.linked_highRight (f := q) hL hR huv
  have hU' := hUL (bit::u) (Or.inl hU)
  have heU : q'.left (bit::u)=q.left (bit::u) := Pair.left_same hU (fun h => hUn h.1)
  have huR : q.low u < q.left (bit::u) := by
    rw [hlow u hu,←heU]
    exact (hUR u hu).trans_lt hU'
  have huEdge : q.left (bit::u)<q.left u := hL.edge bit u hU
  have hV' := hUL (bit'::v) (Or.inr hV)
  have heV : q'.left (bit'::v)=q.right (bit'::v) := Pair.left_of_not_mem hVn
  have hvR : q.low v < q.right (bit'::v) := by
    rw [hlow v ⟨hv.2,hv.1⟩,←heV]
    exact (hUR v ⟨hv.2,hv.1⟩).trans_lt hV'
  have hvEdge : q.right (bit'::v)<q.right v := hR.edge bit' v hV
  have hBad : ¬ q.left u<q.right u := by unfold Pair.low at huR; omega
  have hGood : q.left v<q.right v := by unfold Pair.low at hvR; omega
  exact hBad (huvEq.mpr hGood)

#print axioms serialStrict_outer
end DickeyRosenberg
