import NT.Combinatorics.DickeyRosenberg.Fillings

namespace DickeyRosenberg
open Set

theorem Pair.fields {f g : Pair} (h₁ : f.left=g.left) (h₂ : f.right=g.right) : f=g := by
  cases f
  cases g
  simp_all

theorem graft_inj {z z' : ℕ} {f g f' g' : Position → ℕ}
    (he : graft z f g = graft z' f' g') : z=z' ∧ f=f' ∧ g=g' := by
  refine ⟨?_,?_,?_⟩
  · simpa using congrFun he []
  · funext p; simpa using congrFun he (p++[false])
  · funext p; simpa using congrFun he (p++[true])

noncomputable def mapFork {A B C D : Tree} {cap : ℕ} {S : Set ℕ}
    (hA : A ≼ₕ C) (hB : B ≼ₕ D) (f : Filled (.fork A B) cap S) :
    Filled (.fork C D) cap S := by
  let z := f.val []
  let a := limb f.val false
  let b := limb f.val true
  have h := split_filling f.property.1
  let c := (hA z (used A.positions a)).some ⟨a,h.2.2.1,rfl⟩
  let d := (hB z (used B.positions b)).some ⟨b,h.2.2.2,rfl⟩
  refine ⟨graft z c.val d.val,graft_filling h.1 h.2.1 c.property.1 d.property.1,?_⟩
  rw [used_graft,c.property.2,d.property.2,← used_fork]
  exact f.property.2

theorem mapFork_injective {A B C D : Tree} (hA : A ≼ₕ C) (hB : B ≼ₕ D) {cap : ℕ} {S : Set ℕ} :
    Function.Injective (mapFork hA hB (cap := cap) (S := S)) := by
  intro f g he
  have hf := split_filling f.property.1
  have hg := split_filling g.property.1
  have hEq := graft_inj (congrArg Subtype.val he)
  have hz : f.val []=g.val [] := hEq.1
  let Fa : Filled A (f.val []) (used A.positions (limb f.val false)) := ⟨_,hf.2.2.1,rfl⟩
  let Ga : Filled A (g.val []) (used A.positions (limb g.val false)) := ⟨_,hg.2.2.1,rfl⟩
  let Fb : Filled B (f.val []) (used B.positions (limb f.val true)) := ⟨_,hf.2.2.2,rfl⟩
  let Gb : Filled B (g.val []) (used B.positions (limb g.val true)) := ⟨_,hg.2.2.2,rfl⟩
  let a := (hA (f.val []) (used A.positions (limb f.val false))).some Fa
  let a' := (hA (g.val []) (used A.positions (limb g.val false))).some Ga
  let b := (hB (f.val []) (used B.positions (limb f.val true))).some Fb
  let b' := (hB (g.val []) (used B.positions (limb g.val true))).some Gb
  have ha : a.val=a'.val := hEq.2.1
  have hb : b.val=b'.val := hEq.2.2
  have haS := a.property.2.symm.trans ((congrArg (used C.positions) ha).trans a'.property.2)
  have hbS := b.property.2.symm.trans ((congrArg (used D.positions) hb).trans b'.property.2)
  have liftBack (X Y : Tree) (h : X ≼ₕ Y)
      {z z' : ℕ} {I I' : Set ℕ} (hz : z=z') (hi : I=I')
      (x : Filled X z I) (x' : Filled X z' I')
      (he : ((h z I).some x).val=((h z' I').some x').val) : x.val=x'.val := by
    subst z'
    subst I'
    exact congrArg Subtype.val ((h z I).some.injective (Subtype.ext he))
  have ea : limb f.val false = limb g.val false := liftBack A C hA hz haS Fa Ga ha
  have eb : limb f.val true = limb g.val true := liftBack B D hB hz hbS Fb Gb hb
  apply Subtype.ext
  rw [←graft_of_limbs f.val, ←graft_of_limbs g.val, hz,ea,eb]

theorem dominates_fork {A B C D : Tree} (hA : A ≼ₕ C) (hB : B ≼ₕ D) :
    Tree.fork A B ≼ₕ Tree.fork C D :=
  fun _ _ => ⟨⟨mapFork hA hB,mapFork_injective hA hB⟩⟩

theorem fork_swap (A B : Tree) : Tree.fork A B ≼ₕ Tree.fork B A := by
  intro cap S
  refine ⟨⟨(fun f => ?_),?_⟩⟩
  · have h := split_filling f.property.1
    refine ⟨graft (f.val []) (limb f.val true) (limb f.val false),
      graft_filling h.1 h.2.1 h.2.2.2 h.2.2.1,?_⟩
    rw [used_graft,union_right_comm,← used_fork]
    exact f.property.2
  · intro f g he
    have h := graft_inj (congrArg Subtype.val he)
    apply Subtype.ext
    rw [←graft_of_limbs f.val, ←graft_of_limbs g.val, h.1,h.2.2,h.2.1]

theorem to_mirror (A : Tree) : A ≼ₕ A.mirror := by
  induction A with
  | leaf => exact dominates_refl _
  | fork A B ha hb =>
    exact dominates_trans (fork_swap A B) (dominates_fork hb ha)

theorem from_mirror (A : Tree) : A.mirror ≼ₕ A := by
  simpa only [A.mirror_involutive] using to_mirror A.mirror

noncomputable def polarForkMap (A B : Tree) {cap : ℕ} {S : Set ℕ} (f : Filled (.fork A B) cap S) :
    Filled (.fork (A.join B) (A.meet B)) cap S := by
  let z := f.val []
  let q : Pair := ⟨limb f.val false,limb f.val true⟩
  let q' := q.polarize A.positions B.positions
  have h := split_filling f.property.1
  have hL := h.2.2.1
  have hR := h.2.2.2
  have hLR := Pair.polarized_valid (f := q) A.closed B.closed (Nat.le_refl z) hL hR
  have hL' := hLR.1
  have hR' := hLR.2
  rw [←Tree.positions_join] at hL'
  rw [←Tree.positions_meet] at hR'
  refine ⟨graft z q'.left q'.right,graft_filling h.1 h.2.1 hL' hR',?_⟩
  rw [used_graft,union_assoc,used_polarized (f := q) (Nat.le_refl z) hL hR,←union_assoc,←used_fork]
  exact f.property.2

theorem polarForkMap_injective (A B : Tree) {cap : ℕ} {S : Set ℕ} :
    Function.Injective (polarForkMap A B (cap := cap) (S := S)) := by
  intro f g he
  let Q (x : Position → ℕ) : Pair := ⟨limb x false, limb x true⟩
  let Z (x : Position → ℕ) := (Q x).polarize A.positions B.positions
  have hh : graft (f.val []) (Z f.val).left (Z f.val).right =
      graft (g.val []) (Z g.val).left (Z g.val).right := congrArg Subtype.val he
  obtain ⟨hz,hL,hR⟩ := graft_inj hh
  have hfg : Z f.val = Z g.val := Pair.fields hL hR
  obtain ⟨_,_,hfL,hfR⟩ := split_filling f.property.1
  obtain ⟨_,_,hgL,hgR⟩ := split_filling g.property.1
  rw [←hz] at hgL hgR
  have hrec : Q f.val=Q g.val := Pair.polarized_injective hfL hfR hgL hgR hfg
  have h₁ := congrArg Pair.left hrec
  have h₂ := congrArg Pair.right hrec
  apply Subtype.ext
  change limb f.val false = limb g.val false at h₁
  change limb f.val true = limb g.val true at h₂
  rw [←graft_of_limbs f.val, ←graft_of_limbs g.val, hz, h₁, h₂]

theorem polarize_fork (A B : Tree) : Tree.fork A B ≼ₕ Tree.fork (A.join B) (A.meet B) :=
  fun _ _ => ⟨⟨polarForkMap A B,polarForkMap_injective A B⟩⟩

noncomputable def polarInnerMap (A B C : Tree) {cap : ℕ} {S : Set ℕ}
    (f : Filled (.fork A (.fork B C)) cap S) :
    Filled (.fork (A.join B) (.fork (A.meet B) C)) cap S := by
  let z := f.val []
  let t := limb f.val true
  let y := t []
  let q : Pair := ⟨limb f.val false,limb t false⟩
  let q' := q.polarize A.positions B.positions
  have h := split_filling f.property.1
  have hL := h.2.2.1
  have hY := split_filling h.2.2.2
  have hR := hY.2.2.1
  have hLR := Pair.polarized_valid (f := q) A.closed B.closed hY.2.1.le hL hR
  have hL' := hLR.1
  have hR' := hLR.2
  rw [←Tree.positions_join] at hL'
  rw [←Tree.positions_meet] at hR'
  refine ⟨graft z q'.left (graft y q'.right (limb t true)),
    graft_filling h.1 h.2.1 hL' (graft_filling hY.1 hY.2.1 hR' hY.2.2.2),?_⟩
  have hAB := used_polarized (f := q) hY.2.1.le hL hR
  rw [used_graft,used_graft,← f.property.2,used_fork,used_fork (f := t)]
  change ({z} ∪ used (A.join B).positions q'.left) ∪
    (({y} ∪ used (A.meet B).positions q'.right) ∪ used C.positions (limb t true)) =
    ({z} ∪ used A.positions q.left) ∪ (({y} ∪ used B.positions q.right) ∪ used C.positions (limb t true))
  rw [show ∀ X Y : Set ℕ, ({z} ∪ X) ∪ (({y} ∪ Y) ∪ used C.positions (limb t true)) =
    ({z} ∪ {y}) ∪ ((X∪Y)∪used C.positions (limb t true)) from by intro X Y; ac_rfl,
    show ∀ X Y : Set ℕ, ({z} ∪ X) ∪ (({y} ∪ Y) ∪ used C.positions (limb t true)) =
    ({z} ∪ {y}) ∪ ((X∪Y)∪used C.positions (limb t true)) from by intro X Y; ac_rfl]
  rw [hAB]

/-- Polarize an outer limb with a grandchild, leaving the other grandchild
and both ancestor slots unchanged. -/
theorem polarInnerMap_injective (A B C : Tree) {cap : ℕ} {S : Set ℕ} :
    Function.Injective (polarInnerMap A B C (cap := cap) (S := S)) := by
  intro f g he
  let Q (x : Position → ℕ) : Pair := ⟨limb x false, limb (limb x true) false⟩
  let Z (x : Position → ℕ) := (Q x).polarize A.positions B.positions
  have hh : graft (f.val []) (Z f.val).left
      (graft (limb f.val true []) (Z f.val).right (limb (limb f.val true) true)) =
    graft (g.val []) (Z g.val).left
      (graft (limb g.val true []) (Z g.val).right (limb (limb g.val true) true)) :=
    congrArg Subtype.val he
  obtain ⟨hz,hL,hI⟩ := graft_inj hh
  obtain ⟨hy,hR,hC⟩ := graft_inj hI
  have hfg : Z f.val = Z g.val := Pair.fields hL hR
  obtain ⟨_,_,hfL,hTmpf⟩ := split_filling f.property.1
  obtain ⟨_,_,hgL,hTmpg⟩ := split_filling g.property.1
  obtain ⟨_,_,hfR,_⟩ := split_filling hTmpf
  obtain ⟨_,_,hgR,_⟩ := split_filling hTmpg
  rw [←hz] at hgL
  rw [←hy] at hgR
  have hrec : Q f.val=Q g.val := Pair.polarized_injective hfL hfR hgL hgR hfg
  have h₁ := congrArg Pair.left hrec
  have h₂ := congrArg Pair.right hrec
  change limb f.val false = limb g.val false at h₁
  change limb (limb f.val true) false = limb (limb g.val true) false at h₂
  have hT : limb f.val true = limb g.val true := by
    rw [←graft_of_limbs (limb f.val true), ←graft_of_limbs (limb g.val true), hy, h₂, hC]
  apply Subtype.ext
  rw [←graft_of_limbs f.val, ←graft_of_limbs g.val, hz, h₁, hT]

theorem polarize_inner (A B C : Tree) :
    Tree.fork A (.fork B C) ≼ₕ Tree.fork (A.join B) (.fork (A.meet B) C) :=
  fun _ _ => ⟨⟨polarInnerMap A B C,polarInnerMap_injective A B C⟩⟩

#print axioms polarize_inner
end DickeyRosenberg
