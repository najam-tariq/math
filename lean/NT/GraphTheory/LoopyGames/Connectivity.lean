import NT.GraphTheory.LoopyGames.Profile
import Mathlib.Logic.Relation

namespace KNSV

open List

def Same (s : State) (u v : Nat) : Prop :=
  ∃ b∈s, b.has u=true ∧ b.has v=true

def InTouched (s : State) (e : Edge) (u : Nat) : Prop :=
  Same s e.1 u ∨ Same s e.2 u

theorem Same_symm {s : State} {u v : Nat} (h : Same s u v) : Same s v u := by
  obtain ⟨b,hb,hu,hv⟩ := h
  exact ⟨b,hb,hv,hu⟩

private theorem foldMask_has (l : List Nat) (i : Nat) :
    (l.foldr Nat.lor 0).testBit i = l.any (fun a => a.testBit i) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    change (a ||| (as.foldr Nat.lor 0)).testBit i =
      (a.testBit i || as.any (fun a => a.testBit i))
    rw [Nat.testBit_lor,ih]

theorem aggregate_has (s : State) (i : Nat) :
    (aggregate s).has i=true ↔ ∃ b∈s,b.has i=true := by
  simpa only [aggregate,Block.has,foldMask_has,List.any_map,Function.comp_def] using
    (List.any_eq_true (l:=s) (p:=fun b => b.vertices.testBit i))

theorem has_in_touched (s : State) (e : Edge) (u : Nat) :
    (aggregate (s.filter (touches e))).has u=true ↔ InTouched s e u := by
  rw [aggregate_has]
  simp only [List.mem_filter,touches,Bool.or_eq_true]
  constructor
  · rintro ⟨b,⟨hb,hu | hv⟩,hw⟩
    · exact Or.inl ⟨b,hb,hu,hw⟩
    · exact Or.inr ⟨b,hb,hv,hw⟩
  · rintro (⟨b,hb,ht,hu⟩ | ⟨b,hb,ht,hu⟩)
    · exact ⟨b,⟨hb,Or.inl ht⟩,hu⟩
    · exact ⟨b,⟨hb,Or.inr ht⟩,hu⟩

theorem contract_same (s : State) (e : Edge) (u v : Nat) :
    Same (contract e s) u v ↔ Same s u v ∨ (InTouched s e u ∧ InTouched s e v) := by
  constructor
  · rintro ⟨b,hb,hu,hv⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inr ⟨(has_in_touched _ _ _).mp hu,(has_in_touched _ _ _).mp hv⟩
    · exact Or.inl ⟨b,(List.mem_filter.mp hb).1,hu,hv⟩
  · rintro (⟨b,hb,hu,hv⟩ | ⟨hu,hv⟩)
    · by_cases ht : touches e b=true
      · have hm : b∈s.filter (touches e) := List.mem_filter.mpr ⟨hb,ht⟩
        exact ⟨_,List.mem_cons_self,(aggregate_has _ _).mpr ⟨b,hm,hu⟩,
          (aggregate_has _ _).mpr ⟨b,hm,hv⟩⟩
      · have hm : b∈s.filter (fun b => !(touches e b)) :=
          List.mem_filter.mpr ⟨hb,by simp [ht]⟩
        exact ⟨b,List.mem_cons_of_mem _ hm,hu,hv⟩
    · exact ⟨_,List.mem_cons_self,(has_in_touched _ _ _).mpr hu,(has_in_touched _ _ _).mpr hv⟩

theorem bump_same (s : State) (e : Edge) (u v : Nat) :
    Same (s.map (bump e)) u v ↔ Same s u v := by
  have he (b : Block) (j : Nat) : (bump e b).has j = b.has j := by
    unfold bump
    split <;> rfl
  simp only [Same,List.mem_map]
  constructor
  · rintro ⟨b,⟨c,hc,rfl⟩,hu,hv⟩
    exact ⟨c,hc,by simpa only [he] using hu,by simpa only [he] using hv⟩
  · rintro ⟨b,hb,hu,hv⟩
    exact ⟨bump e b,⟨b,hb,rfl⟩,he b u ▸ hu,he b v ▸ hv⟩

def Connected (A : List Edge) (u v : Nat) : Prop :=
  Relation.EqvGen (fun a b : Nat => (a,b)∈A) u v

theorem Connected_equiv (A : List Edge) : Equivalence (Connected A) :=
  Relation.EqvGen.is_equivalence _

theorem initial_same (n u v : Nat) : Same (initial n) u v ↔ u=v ∧ u<n := by
  have hs (i j : Nat) : (singleton i).has j=true ↔ i=j := by
    simp [singleton,Block.has,Nat.one_shiftLeft,Nat.testBit_two_pow]
  constructor
  · rintro ⟨b,hb,hu,hv⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    have hu' := (hs _ _).mp hu
    have hv' := (hs _ _).mp hv
    subst u
    subst v
    exact ⟨rfl,List.mem_range.mp hi⟩
  · rintro ⟨rfl,hu⟩
    exact ⟨singleton u,List.mem_map.mpr ⟨u,List.mem_range.mpr hu,rfl⟩,
      (hs _ _).mpr rfl,(hs _ _).mpr rfl⟩

private theorem connected_nil {u v : Nat} : Connected [] u v ↔ u=v := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => simp at h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih hj => exact ih.trans hj
  · rintro rfl
    exact Relation.EqvGen.refl _

private def Joined (A : List Edge) (e : Edge) (u : Nat) : Prop :=
  Connected A e.1 u ∨ Connected A e.2 u

private theorem connected_cons (A : List Edge) (e : Edge) (u v : Nat) :
    Connected (e::A) u v ↔ Connected A u v ∨ (Joined A e u ∧ Joined A e v) := by
  let R := Connected A
  let J := Joined A e
  have hEq := Connected_equiv A
  have jt {a b : Nat} (hh : J a) (hab : R a b) : J b := by
    rcases hh with ht | ht
    · exact Or.inl (hEq.trans ht hab)
    · exact Or.inr (hEq.trans ht hab)
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases List.mem_cons.mp hab with he | he
      · have h₁ : a=e.1 := congrArg Prod.fst he
        have h₂ : b=e.2 := congrArg Prod.snd he
        subst a
        subst b
        exact Or.inr ⟨Or.inl (hEq.refl _),Or.inr (hEq.refl _)⟩
      · exact Or.inl (Relation.EqvGen.rel _ _ he)
    | refl a => exact Or.inl (hEq.refl _)
    | symm a b _ ih =>
      rcases ih with h | ⟨h₁,h₂⟩
      · exact Or.inl (hEq.symm h)
      · exact Or.inr ⟨h₂,h₁⟩
    | trans a b c _ _ ih hh =>
      rcases ih with h | ⟨h₁,h₂⟩ <;> rcases hh with g | ⟨h₃,h₄⟩
      · exact Or.inl (hEq.trans h g)
      · exact Or.inr ⟨jt h₃ (hEq.symm h),h₄⟩
      · exact Or.inr ⟨h₁,jt h₂ g⟩
      · exact Or.inr ⟨h₁,h₄⟩
  · have inc {a b : Nat} (h : R a b) : Connected (e::A) a b :=
      Relation.EqvGen.mono (fun _ _ h => List.mem_cons_of_mem _ h) h
    have hE : Connected (e::A) e.1 e.2 := Relation.EqvGen.rel _ _ (List.mem_cons_self)
    let hs := Connected_equiv (e::A)
    rintro (h | ⟨hu,hv⟩)
    · exact inc h
    · have turn (x : Nat) (hx : J x) : Connected (e::A) e.1 x := by
        rcases hx with hl | hr
        · exact inc hl
        · exact hs.trans hE (inc hr)
      exact hs.trans (hs.symm (turn _ hu)) (turn _ hv)

def ModelsConnectivity (n : Nat) (A : List Edge) (s : State) : Prop :=
  ∀ u<n, ∀ v<n, Same s u v ↔ Connected A u v

theorem initial_connectivity (n : Nat) : ModelsConnectivity n [] (initial n) := by
  intro u hu v _
  simp [initial_same,connected_nil,hu]

theorem contraction_connectivity {n : Nat} {A : List Edge} {s : State} {e : Edge}
    (h : ModelsConnectivity n A s) (hu : e.1<n) (hv : e.2<n) :
    ModelsConnectivity n (e::A) (contract e s) := by
  intro u hu' v hv'
  rw [contract_same,connected_cons,h u hu' v hv']
  simp [InTouched,Joined,h _ hu _ hu',h _ hv _ hu',h _ hu _ hv',h _ hv _ hv']

theorem bump_connectivity {n : Nat} {A : List Edge} {s : State}
    (h : ModelsConnectivity n A s) (e : Edge) : ModelsConnectivity n A (s.map (bump e)) := by
  intro u hu v hv
  rw [bump_same,h u hu v hv]

theorem active_iff_connected {n : Nat} {A : List Edge} {s : State} {e : Edge}
    (h : ModelsConnectivity n A s) (hu : e.1<n) (hv : e.2<n) :
    s.any (spans e)=true ↔ Connected A e.1 e.2 := by
  rw [← h e.1 hu e.2 hv,List.any_eq_true]
  simp only [spans,Bool.and_eq_true,Same]

#print axioms contraction_connectivity
#print axioms active_iff_connected

end KNSV
