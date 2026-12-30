import NT.NetworkScience.SynchronizationScore.Path
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace DCB

abbrev Layer (h : ℕ) := Σ d : Fin (h+1), Fin (2^d.val)
abbrev Link (h : ℕ) := Σ d : Fin h, Fin (2^(d.val+1))
abbrev Vertex (h k : ℕ) := (Bool × Layer h) ⊕ (Fin (2^h) × Fin (pathLength k-1))
abbrev Arc (h k : ℕ) := Unit ⊕ ((Bool × Link h) ⊕ (Fin (2^h) × Fin (pathLength k)))

def rootLayer (h : ℕ) : Layer h := ⟨⟨0,by omega⟩,⟨0,by change 0<(2:ℕ)^0; decide⟩⟩

def leafLayer (h : ℕ) (a : Fin (2^h)) : Layer h := ⟨Fin.last h,a⟩

def childLayer {h : ℕ} (c : Link h) : Layer h :=
  ⟨⟨c.1.val+1,by have hh:=c.1.isLt; omega⟩,c.2⟩

def parentLayer {h : ℕ} (c : Link h) : Layer h :=
  ⟨⟨c.1.val,by have hh:=c.1.isLt; omega⟩,
    ⟨c.2.val/2,by
      change c.2.val/2 < 2^c.1.val
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      calc
        c.2.val < 2^(c.1.val+1) := c.2.isLt
        _ = 2^c.1.val*2 := pow_succ _ _⟩⟩

def treeVertex {h k : ℕ} (side : Bool) (u : Layer h) : Vertex h k := Sum.inl (side,u)

def root (h k : ℕ) (side : Bool) : Vertex h k := treeVertex side (rootLayer h)

def pathVertex {h k : ℕ} (a : Fin (2^h)) (j : ℕ) : Vertex h k :=
  if j=0 then treeVertex false (leafLayer h a)
  else if hj : j<pathLength k then Sum.inr (a,⟨j-1,by
    have hk : 1<pathLength k := by unfold pathLength; omega
    omega⟩)
  else treeVertex true (leafLayer h a)

def bridge {h k : ℕ} : Arc h k := Sum.inl ()
def treeArc {h k : ℕ} (side : Bool) (c : Link h) : Arc h k := Sum.inr (Sum.inl (side,c))
def pathArc {h k : ℕ} (a : Fin (2^h)) (j : Fin (pathLength k)) : Arc h k :=
  Sum.inr (Sum.inr (a,j))

def tail {h k : ℕ} : Arc h k → Vertex h k
  | .inl _ => root h k false
  | .inr (.inl (s,c)) => if s then treeVertex true (childLayer c) else treeVertex false (parentLayer c)
  | .inr (.inr (a,j)) => pathVertex a j.val

def head {h k : ℕ} : Arc h k → Vertex h k
  | .inl _ => root h k true
  | .inr (.inl (s,c)) => if s then treeVertex true (parentLayer c) else treeVertex false (childLayer c)
  | .inr (.inr (a,j)) => pathVertex a (j.val+1)

def rank {h k : ℕ} : Vertex h k → ℕ
  | .inl (false,u) => u.1.val
  | .inl (true,u) => h+pathLength k+(h-u.1.val)
  | .inr (_,j) => h+1+j.val

@[simp] theorem rank_left {h k : ℕ} (x : Layer h) : rank (treeVertex (k:=k) false x)=x.1.val :=
  rfl

@[simp] theorem rank_right {h k : ℕ} (x : Layer h) :
    rank (treeVertex (k:=k) true x)=h+pathLength k+(h-x.1.val) := rfl

theorem rank_path {h k : ℕ} (a : Fin (2^h)) {j : ℕ} (hj : j≤pathLength k) :
    rank (pathVertex (k:=k) a j)=h+j := by
  unfold pathVertex
  split
  · rename_i hz; subst j; simp [leafLayer]
  · rename_i hn
    split
    · rename_i hl
      change h+1+(j-1)=h+j
      omega
    · rename_i hl
      have he : j=pathLength k := by omega
      simp [he,leafLayer]

theorem rank_step {h k : ℕ} (e : Arc h k) : rank (tail e)<rank (head e) := by
  rcases e with z | e
  · change 0 < h+pathLength k+(h-0)
    have hp := pathLength_pos k
    omega
  · rcases e with p | p
    · obtain ⟨s,c⟩ := p
      have hc : c.1.val<h := c.1.isLt
      cases s
      · change c.1.val<c.1.val+1; omega
      · change h+pathLength k+(h-(c.1.val+1))<h+pathLength k+(h-c.1.val)
        omega
    · obtain ⟨a,j⟩ := p
      change rank (pathVertex a j.val)<rank (pathVertex a (j.val+1))
      rw [rank_path a j.isLt.le,rank_path a j.isLt]
      omega

theorem distinct_endpoints {h k : ℕ} (e : Arc h k) : tail e≠head e := by
  intro he
  have hh := rank_step e
  rw [he] at hh
  exact (lt_irrefl _) hh

def network (h k : ℕ) : SimpleGraph (Vertex h k) where
  Adj u v := ∃ e : Arc h k,(tail e=u ∧ head e=v) ∨ (tail e=v ∧ head e=u)
  symm := fun _ _ ⟨e,he⟩ => ⟨e,he.symm⟩
  loopless := ⟨fun v ⟨e,he⟩ => (distinct_endpoints e)
    (he.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))⟩

theorem network_arc {h k : ℕ} (e : Arc h k) : (network h k).Adj (tail e) (head e) :=
  ⟨e,Or.inl ⟨rfl,rfl⟩⟩

private theorem tree_parent_adj {h k : ℕ} (s : Bool) (c : Link h) :
    (network h k).Adj (treeVertex s (childLayer c)) (treeVertex s (parentLayer c)) := by
  cases s
  · exact ⟨treeArc false c,Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨treeArc true c,Or.inl ⟨rfl,rfl⟩⟩

theorem tree_reachable {h k : ℕ} (s : Bool) (v : Layer h) :
    (network h k).Reachable (treeVertex s v) (root h k s) := by
  have H (d : ℕ) : ∀ (hd : d<h+1) (a : Fin (2^d)),
      (network h k).Reachable (treeVertex s ⟨⟨d,hd⟩,a⟩) (root h k s) := by
    induction d with
    | zero =>
      intro hd a
      have ha : a=⟨0,by decide⟩ := Fin.ext (by have hx:=a.isLt; change a.val<1 at hx; omega)
      subst a
      exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro hd a
      let c : Link h := ⟨⟨d,by omega⟩,a⟩
      have Hc := (tree_parent_adj (k:=k) s c).reachable
      exact Hc.trans (ih (by omega) (parentLayer c).2)
  exact H v.1.val v.1.isLt v.2

theorem path_reachable {h k : ℕ} (a : Fin (2^h)) (j : ℕ) (hj : j≤pathLength k) :
    (network h k).Reachable (pathVertex a j) (treeVertex false (leafLayer h a)) := by
  induction j with
  | zero => simpa [pathVertex] using (SimpleGraph.Reachable.refl (G:=network h k)
      (treeVertex false (leafLayer h a)))
  | succ j ih =>
    let e : Arc h k := pathArc a ⟨j,by omega⟩
    exact (network_arc e).symm.reachable.trans (ih (by omega))

theorem network_connected (h k : ℕ) : (network h k).Connected := by
  haveI : Nonempty (Vertex h k) := ⟨root h k false⟩
  have reach (x : Vertex h k) : (network h k).Reachable x (root h k false) := by
    rcases x with p|p
    · obtain ⟨s,v⟩:=p
      cases s
      · exact tree_reachable false v
      · exact (tree_reachable true v).trans (network_arc (bridge : Arc h k)).symm.reachable
    · obtain ⟨a,j⟩ := p
      have he : pathVertex (k:=k) a (j.val+1)=Sum.inr (a,j) := by
        unfold pathVertex
        simp only [Nat.succ_ne_zero,if_false]
        rw [dif_pos (by have hh:=j.isLt; omega)]
        rfl
      rw [← he]
      exact (path_reachable a _ (by have hh:=j.isLt; omega)).trans
        (tree_reachable false (leafLayer h a))
  exact ⟨fun u v => (reach u).trans (reach v).symm⟩

theorem vertex_count (h k : ℕ) :
    Fintype.card (Vertex h k)=2*(2^(h+1)-1)+2^h*(pathLength k-1) := by
  have hh : ∑ d : Fin (h+1), 2^d.val=2^(h+1)-1 := by
    induction h with
    | zero => norm_num [Fin.sum_univ_succ]
    | succ h ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      rw [ih,pow_succ (2:ℕ) (h+1)]
      have hn : 0<2^(h+1) := Nat.two_pow_pos _
      omega
  change Fintype.card ((Bool×Layer h) ⊕ (Fin (2^h) × Fin (pathLength k-1)))=_
  simp [Layer,Fintype.card_sigma,hh]

#print axioms network_connected
#print axioms vertex_count

end DCB
