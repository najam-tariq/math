import NT.GraphTheory.LoopyGames.Profile

namespace KNSV

open List

private def forgetBlock (m : Nat) (b : Block) : Block :=
  { b with vertices := b.vertices &&& m }

private theorem forget_map (m : Nat) (s : State) : forget m s=s.map (forgetBlock m) := rfl

private theorem forget_has {m v : Nat} (h : m.testBit v=true) (b : Block) :
    (forgetBlock m b).has v=b.has v := by
  simp [forgetBlock,Block.has,h]

private theorem forget_touches {m : Nat} {e : Edge} (h₁ : m.testBit e.1=true)
    (h₂ : m.testBit e.2=true) (b : Block) : touches e (forgetBlock m b)=touches e b := by
  simp [touches,forget_has h₁,forget_has h₂]

private theorem forget_spans {m : Nat} {e : Edge} (h₁ : m.testBit e.1=true)
    (h₂ : m.testBit e.2=true) (b : Block) : spans e (forgetBlock m b)=spans e b := by
  simp [spans,forget_has h₁,forget_has h₂]

private theorem forget_bump {m : Nat} {e : Edge} (h₁ : m.testBit e.1=true)
    (h₂ : m.testBit e.2=true) (b : Block) :
    bump e (forgetBlock m b)=forgetBlock m (bump e b) := by
  unfold bump
  rw [forget_spans h₁ h₂]
  split <;> rfl

private theorem foldMask_land (l : List Nat) (m : Nat) :
    (l.map (fun a => a &&& m)).foldr Nat.lor 0=l.foldr Nat.lor 0 &&& m := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.foldr_cons,ih]
    apply Nat.eq_of_testBit_eq
    intro i
    change (((a &&& m) ||| ((as.foldr Nat.lor 0) &&& m))).testBit i =
      (((a ||| (as.foldr Nat.lor 0)) &&& m)).testBit i
    simp only [Nat.testBit_lor,Nat.testBit_land]
    cases m.testBit i <;> simp

private theorem forget_aggregate (m : Nat) (s : State) :
    aggregate (s.map (forgetBlock m))=forgetBlock m (aggregate s) := by
  unfold aggregate forgetBlock
  simp only [List.map_map,Function.comp_def]
  congr 1
  change (s.map (fun b => b.vertices &&& m)).foldr Nat.lor 0 =
    (s.map Block.vertices).foldr Nat.lor 0 &&& m
  simpa only [List.map_map,Function.comp_def] using foldMask_land (s.map Block.vertices) m

private theorem forget_contract {m : Nat} {e : Edge} (h₁ : m.testBit e.1=true)
    (h₂ : m.testBit e.2=true) (s : State) :
    contract e (forget m s)=forget m (contract e s) := by
  simp only [contract,forget_map,List.filter_map,List.map_cons,Function.comp_def,
    forget_touches h₁ h₂,forget_aggregate]

private theorem forget_steps {m : Nat} {e : Edge} (h₁ : m.testBit e.1=true)
    (h₂ : m.testBit e.2=true) (s : State) :
    steps e (forget m s)=(steps e s).map (forget m) := by
  have he : (forget m s).any (spans e)=s.any (spans e) := by
    simp only [forget_map,List.any_map,Function.comp_def,forget_spans h₁ h₂]
  simp only [steps,he]
  split
  · simp only [forget_map,List.map_cons,List.map_nil,List.map_map,Function.comp_def,forget_bump h₁ h₂]
  · simp only [List.map_cons,List.map_nil,forget_contract h₁ h₂]

private theorem aggregate_perm {s t : State} (h : s.Perm t) : aggregate s=aggregate t := by
  unfold aggregate
  haveI : LeftCommutative Nat.lor := ⟨fun a b c => by
    change a ||| (b ||| c) = b ||| (a ||| c)
    rw [← Nat.lor_assoc,Nat.lor_comm a b,Nat.lor_assoc]⟩
  rw [(h.map Block.vertices).foldr_eq 0,(h.map Block.size).sum_eq,(h.map Block.activity).sum_eq]

private theorem contract_perm (e : Edge) {s t : State} (h : s.Perm t) :
    (contract e s).Perm (contract e t) := by
  unfold contract
  rw [aggregate_perm (h.filter (touches e))]
  exact (h.filter _).cons _

def weight (w : State → Nat) (s : State) (es : List Edge) : Nat :=
  ((exhaustive es s).map w).sum

private theorem sum_map_flatMap {α β : Type*} (f : α → List β) (w : β → Nat) (l : List α) :
    ((l.flatMap f).map w).sum = (l.map fun a => ((f a).map w).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append,ih]

private theorem weight_step (w : State → Nat) (e : Edge) (es : List Edge) (s : State) :
    weight w s (e::es)=((steps e s).map fun t => weight w t es).sum := by
  simp only [weight,exhaustive]
  exact sum_map_flatMap (exhaustive es) w (steps e s)

theorem weight_perm (w : State → Nat)
    (h : ∀ {s t}, s.Perm t → w s=w t) (es : List Edge)
    {s t : State} (hst : s.Perm t) : weight w s es=weight w t es := by
  induction es generalizing s t with
  | nil => simpa [weight,exhaustive] using h hst
  | cons e es ih =>
    rw [weight_step,weight_step]
    unfold steps
    rw [hst.any_eq]
    split
    · simp [ih (hst.map (bump e))]
    · simp [ih hst,ih (contract_perm _ hst)]

private theorem edgeMask_has (e : Edge) :
    (edgeMask e).testBit e.1=true ∧ (edgeMask e).testBit e.2=true := by
  simp [edgeMask,Nat.one_shiftLeft,Nat.testBit_two_pow]

theorem liveMask_has {es : List Edge} {e : Edge} (h : e∈es) :
    (liveMask es).testBit e.1=true ∧ (liveMask es).testBit e.2=true := by
  induction es with
  | nil => simp at h
  | cons a es ih =>
    rcases List.mem_cons.mp h with ha | he
    · subst a
      have hb := edgeMask_has e
      change (edgeMask e ||| liveMask es).testBit e.1=true ∧
        (edgeMask e ||| liveMask es).testBit e.2=true
      simp [hb.1,hb.2]
    · have hb := ih he
      change (edgeMask a ||| liveMask es).testBit e.1=true ∧
        (edgeMask a ||| liveMask es).testBit e.2=true
      simp [hb.1,hb.2]

theorem weight_forget (w : State → Nat)
    (hw : ∀ m s, w (forget m s)=w s) (es : List Edge) {m : Nat}
    (h : ∀ e∈es,m.testBit e.1=true ∧ m.testBit e.2=true) (s : State) :
    weight w (forget m s) es=weight w s es := by
  induction es generalizing s with
  | nil => simpa [weight,exhaustive] using hw m s
  | cons e es ih =>
    have he := h e (List.mem_cons_self)
    have he' : ∀ e'∈es,m.testBit e'.1=true ∧ m.testBit e'.2=true :=
      fun e' he' => h e' (List.mem_cons_of_mem _ he')
    rw [weight_step,weight_step,forget_steps he.1 he.2,List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    exact ih he' t

theorem weight_advance (w : State → Nat) (hw : ∀ m s,w (forget m s)=w s)
    (hp : ∀ {s t},s.Perm t → w s=w t) (e : Edge) (es : List Edge) (s : State) :
    ((advance e es s).map fun t => weight w t es).sum=weight w s (e::es) := by
  rw [weight_step]
  unfold advance
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  exact (weight_perm w hp es (List.perm_insertionSort _ _)).trans
    (weight_forget w hw es (fun _ => liveMask_has) t)

def weighted {K : Type*} (w : K → Nat) (rows : List (K × Nat)) : Nat :=
  (rows.map fun (s,n) => n*w s).sum

private theorem squash_weighted {K : Type*} [DecidableEq K]
    (w : K → Nat) (rows : List (K × Nat)) : weighted w (squash rows)=weighted w rows := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s,n⟩ := p
    cases h : squash ps with
    | nil =>
      simp [squash,h,weighted] at ih ⊢
      simp [← ih]
    | cons x xs =>
      obtain ⟨t,m⟩ := x
      by_cases he : s=t
      · subst t
        simp only [squash,h,if_true,weighted,List.map_cons,List.sum_cons] at ih ⊢
        rw [add_mul,Nat.add_assoc,ih]
      · simp only [squash,h,if_neg he,weighted,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih]

private theorem stepTable_weight (w : State → Nat) (e : Edge) (es : List Edge) (T : Table) :
    weighted w (stepTable e es T)=
      weighted (fun s => ((advance e es s).map w).sum) T := by
  unfold stepTable
  rw [squash_weighted]
  have h : weighted w (sortRows (T.flatMap fun (s,n) => (advance e es s).map fun t => (t,n))) =
      weighted w (T.flatMap fun (s,n) => (advance e es s).map fun t => (t,n)) :=
    by
      unfold weighted sortRows
      exact ((List.mergeSort_perm _ _).map (fun q : State×Nat => q.2*w q.1)).sum_eq
  rw [h]
  unfold weighted
  rw [sum_map_flatMap]
  congr 1
  apply List.map_congr_left
  rintro ⟨s,n⟩ _
  simp only [List.map_map,Function.comp_def]
  rw [← List.sum_map_mul_left]

theorem certificateEval (w : State → Nat) (hf : ∀ m s,w (forget m s)=w s)
    (hp : ∀ {s t},s.Perm t → w s=w t) (es : List Edge) (T : Table) :
    weighted w (certificateRun es T)=weighted (fun s => weight w s es) T := by
  induction es generalizing T with
  | nil => simp [certificateRun,weight,exhaustive]
  | cons e es ih =>
    rw [certificateRun,ih,stepTable_weight]
    simpa only [weight_advance w hf hp]

theorem as_weighted {K : Type*} [BEq K] (key : State→K) (k : K) (T : Table) :
    tableCount key k T=weighted (fun s => if key s==k then 1 else 0) T := by
  induction T with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s,n⟩ := p
    by_cases h : key s==k <;> simp [tableCount,weighted,h] at ih ⊢ <;> omega

theorem length_as_sum {K : Type*} [BEq K] (key : State→K) (k : K) (L : List State) :
    (L.filter fun s => key s==k).length=(L.map fun s => if key s==k then 1 else 0).sum := by
  induction L with
  | nil => rfl
  | cons s ss ih =>
    by_cases h : key s==k <;> simp [h,ih] <;> omega

theorem tableCount_correct {K : Type*} [BEq K] (key : State→K)
    (hf : ∀ m s,key (forget m s)=key s) (hp : ∀ {s t},s.Perm t → key s=key t)
    (k : K) (n : Nat) (es : List Edge) :
    tableCount key k (table n es)=
      ((exhaustive es (initial n)).filter (fun s => key s==k)).length := by
  let w : State→Nat := fun s => if key s==k then 1 else 0
  have hfw : ∀ m s,w (forget m s)=w s := fun m s => by simp [w,hf]
  have hpw : ∀ {s t},s.Perm t → w s=w t := fun {_ _} h => by simp [w,hp h]
  rw [as_weighted]
  change weighted w (table n es)=_
  unfold table
  rw [certificateEval w hfw hpw]
  simp only [weighted,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_mul,add_zero]
  have hfperm : (canonical (forget (liveMask es) (initial n))).Perm (forget (liveMask es) (initial n)) :=
    List.perm_insertionSort _ _
  rw [weight_perm w hpw es hfperm,weight_forget w hfw es (fun _ => liveMask_has)]
  exact (length_as_sum key k _).symm

#print axioms tableCount_correct

end KNSV
