import NT.NetworkScience.SynchronizationScore.Network

namespace DCB
open Finset
open scoped BigOperators

def address {h k : ℕ} : Vertex h k → ℕ
  | .inl (_,v) => v.2.val
  | .inr (a,_) => a.val

private theorem address_path {h k : ℕ} (a : Fin (2^h)) (j : ℕ) :
    address (pathVertex (k:=k) a j)=a.val := by
  unfold pathVertex
  split
  · rfl
  · split <;> rfl

theorem rank_address_injective (h k : ℕ) :
    Function.Injective (fun v : Vertex h k => (rank v,address v)) := by
  rintro (⟨s,x⟩|⟨a,j⟩) (⟨t,y⟩|⟨b,i⟩) he
  all_goals
    have hr := congrArg Prod.fst he
    have ha := congrArg Prod.snd he
  · obtain ⟨d,x⟩ := x
    obtain ⟨e,y⟩ := y
    have hd := d.isLt
    have he' := e.isLt
    have hl := pathLength_pos k
    cases s <;> cases t
    · change d.val=e.val at hr
      have hh : d=e := Fin.ext hr
      subst e
      have ha' : x=y := Fin.ext ha
      exact congrArg (fun x => Sum.inl (false,(⟨d,x⟩ : Layer h))) ha'
    · change d.val=h+pathLength k+(h-e.val) at hr
      omega
    · change h+pathLength k+(h-d.val)=e.val at hr
      omega
    · change h+pathLength k+(h-d.val)=h+pathLength k+(h-e.val) at hr
      have hh : d=e := Fin.ext (by omega)
      subst e
      have ha' : x=y := Fin.ext ha
      exact congrArg (fun x=>Sum.inl (true,(⟨d,x⟩ : Layer h))) ha'
  · have hx := x.1.isLt
    have hi := i.isLt
    cases s
    · change x.1.val=h+1+i.val at hr
      omega
    · change h+pathLength k+(h-x.1.val)=h+1+i.val at hr
      omega
  · have hy := y.1.isLt
    have hj := j.isLt
    cases t
    · change h+1+j.val=y.1.val at hr
      omega
    · change h+1+j.val=h+pathLength k+(h-y.1.val) at hr
      omega
  · change h+1+j.val=h+1+i.val at hr
    have hj : j=i := Fin.ext (by omega)
    have hb : a=b := Fin.ext ha
    cases hj; cases hb; rfl

private theorem link_eq {h : ℕ} {c d : Link h}
    (h1 : c.1.val=d.1.val) (h2 : c.2.val=d.2.val) : c=d := by
  obtain ⟨i,a⟩ := c
  obtain ⟨j,b⟩ := d
  have h' : i=j := Fin.ext h1
  subst j
  have he : a=b := Fin.ext h2
  cases he
  rfl

theorem rank_tail_bridge (h k : ℕ) : rank (tail (bridge : Arc h k))=0 := rfl
theorem rank_head_bridge (h k : ℕ) : rank (head (bridge : Arc h k))=h+pathLength k+h := by
  change h+pathLength k+(h-0)=_
  omega

theorem rank_path_tail {h k : ℕ} (a : Fin (2^h)) (j : Fin (pathLength k)) :
    rank (tail (pathArc a j))=h+j.val := rank_path a j.isLt.le

theorem rank_path_head {h k : ℕ} (a : Fin (2^h)) (j : Fin (pathLength k)) :
    rank (head (pathArc a j))=h+(j.val+1) := rank_path a j.isLt

theorem rank_nonbridge {h k : ℕ} {e : Arc h k} (he : e≠bridge) :
    rank (head e)=rank (tail e)+1 := by
  rcases e with u | (⟨s,c⟩|⟨a,j⟩)
  · cases u
    exact (he rfl).elim
  · cases s
    · rfl
    · have hc := c.1.isLt
      change h+pathLength k+(h-c.1.val)=h+pathLength k+(h-(c.1.val+1))+1
      omega
  · change rank (head (pathArc a j))=rank (tail (pathArc a j))+1
    rw [rank_path_tail,rank_path_head]
    omega

theorem rank_bounded {h k : ℕ} (v : Vertex h k) : rank v≤h+pathLength k+h := by
  rcases v with ⟨s,a⟩|⟨a,j⟩
  · have ha := a.1.isLt
    cases s
    · change a.1.val≤h+pathLength k+h
      omega
    · change h+pathLength k+(h-a.1.val)≤h+pathLength k+h
      omega
  · have hj := j.isLt
    change h+1+j.val≤h+pathLength k+h
    omega

theorem endpoints_injective (h k : ℕ) :
    Function.Injective (fun e : Arc h k => (tail e,head e)) := by
  intro e f H
  have ht : tail e=tail f := congrArg Prod.fst H
  have hh : head e=head f := congrArg Prod.snd H
  have hrt := congrArg rank ht
  have hrh := congrArg rank hh
  have hM : 1<pathLength k := by unfold pathLength; omega
  by_cases he : e=bridge
  · by_contra hn
    have hf : f≠bridge := fun hf => hn (he.trans hf.symm)
    have hstep := rank_nonbridge hf
    rw [he,rank_tail_bridge] at hrt
    rw [he,rank_head_bridge] at hrh
    omega
  by_cases hf : f=bridge
  · have hstep := rank_nonbridge he
    rw [hf,rank_tail_bridge] at hrt
    rw [hf,rank_head_bridge] at hrh
    omega
  rcases e with z | (⟨s,c⟩|⟨a,i⟩)
  · cases z; exact (he rfl).elim
  · rcases f with z | (⟨t,d⟩|⟨b,j⟩)
    · cases z; exact (hf rfl).elim
    · have hc := c.1.isLt
      have hd := d.1.isLt
      cases s <;> cases t
      · change c.1.val=d.1.val at hrt
        have he' : c.2.val=d.2.val := congrArg address hh
        rw [link_eq hrt he']
      · change c.1.val=h+pathLength k+(h-(d.1.val+1)) at hrt
        omega
      · change h+pathLength k+(h-(c.1.val+1))=d.1.val at hrt
        omega
      · change h+pathLength k+(h-(c.1.val+1))=h+pathLength k+(h-(d.1.val+1)) at hrt
        have he' : c.2.val=d.2.val := congrArg address ht
        rw [link_eq (by omega) he']
    · have hc := c.1.isLt
      have hj := j.isLt
      change rank (tail (treeArc s c))=rank (tail (pathArc b j)) at hrt
      rw [rank_path_tail] at hrt
      cases s
      · change c.1.val=h+j.val at hrt
        omega
      · change h+pathLength k+(h-(c.1.val+1))=h+j.val at hrt
        omega
  · rcases f with z | (⟨t,d⟩|⟨b,j⟩)
    · cases z; exact (hf rfl).elim
    · have hd := d.1.isLt
      have hi := i.isLt
      change rank (tail (pathArc a i))=rank (tail (treeArc t d)) at hrt
      rw [rank_path_tail] at hrt
      cases t
      · change h+i.val=d.1.val at hrt
        omega
      · change h+i.val=h+pathLength k+(h-(d.1.val+1)) at hrt
        omega
    · change rank (tail (pathArc a i))=rank (tail (pathArc b j)) at hrt
      rw [rank_path_tail,rank_path_tail] at hrt
      have hj : i=j := Fin.ext (by omega)
      have hab := congrArg address ht
      change address (pathVertex (k:=k) a i.val)=address (pathVertex (k:=k) b j.val) at hab
      rw [address_path,address_path] at hab
      have ha : a=b := Fin.ext hab
      cases hj; cases ha; rfl

/-- A graph edge cannot be duplicated by reversing the orientation. -/
theorem endpoints_not_reversed {h k : ℕ} {e f : Arc h k}
    (ht : tail e=head f) (hh : head e=tail f) : False := by
  have he := rank_step e
  have hf := rank_step f
  rw [ht,hh] at he
  exact (not_lt_of_gt hf) he

/-- Outgoing child addresses double and append a bit; a path preserves
the leaf address; the right tree drops the last bit. -/
theorem nonbridge_addresses {h k : ℕ} {e : Arc h k} (he : e≠bridge) :
    let r := rank (tail e)
    if r<h then address (head e)/2=address (tail e)
    else if r<h+pathLength k then address (head e)=address (tail e)
    else address (tail e)/2=address (head e) := by
  rcases e with z | (⟨s,c⟩|⟨a,j⟩)
  · cases z; exact (he rfl).elim
  · have hc := c.1.isLt
    cases s
    · change (if c.1.val<h then c.2.val/2=c.2.val/2 else _)
      rw [if_pos hc]
    · have hb : ¬h+pathLength k+(h-(c.1.val+1))<h := by omega
      have hc' : ¬h+pathLength k+(h-(c.1.val+1))<h+pathLength k := by omega
      change (if h+pathLength k+(h-(c.1.val+1))<h then _
        else if h+pathLength k+(h-(c.1.val+1))<h+pathLength k then _
        else c.2.val/2=c.2.val/2)
      rw [if_neg hb,if_neg hc']
  · change (if rank (tail (pathArc a j))<h then _
      else if rank (tail (pathArc a j))<h+pathLength k then
        address (pathVertex (k:=k) a (j.val+1))=address (pathVertex (k:=k) a j.val) else _)
    rw [rank_path_tail,if_neg (by omega),if_pos (by have hj:=j.isLt; omega),address_path,address_path]

#print axioms endpoints_injective
#print axioms nonbridge_addresses

end DCB
