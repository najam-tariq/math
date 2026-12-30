import NT.MathematicalPhysics.Aklt.Lattice

namespace AKLT.Site

open Set Function SimpleGraph
open scoped BigOperators

variable {d r : ℕ}

theorem bipartite : (lattice d r).IsBipartite := by
  exact ⟨(ZMod.finEquiv 2).symm ∘ color, fun h =>
    fun hh => opposite_of_adj h ((ZMod.finEquiv 2).symm.injective hh)⟩

def translate (w : Base d) : Site d r → Site d r
  | hub x => hub (w+x)
  | node x i k s a => node (w+x) i k s a

theorem translate_adj (w : Base d) {u v : Site d r} :
    (lattice d r).Adj (translate w u) (translate w v) ↔ (lattice d r).Adj u v := by
  change Adj _ _ ↔ Adj _ _
  cases u with
  | hub x =>
    cases v with
    | hub y => rfl
    | node y i k s a => cases s <;> simp [translate,Adj,hubPort,add_assoc]
  | node x i k s a =>
    cases v with
    | hub y => cases s <;> simp [translate,Adj,hubPort,add_assoc]
    | node y j l t b => simp [translate,Adj]

noncomputable def translation (w : Base d) : lattice d r ≃g lattice d r where
  toEquiv :=
    { toFun := translate w
      invFun := translate (-w)
      left_inv := by rintro (x|⟨x,i,k,s,a⟩) <;> simp [translate,← add_assoc]
      right_inv := by rintro (x|⟨x,i,k,s,a⟩) <;> simp [translate,← add_assoc] }
  map_rel_iff' := translate_adj w

abbrev Cell (d r : ℕ) := Option (Axis d × Layer r × Bool × PortIndex d)

def cellCoordinates : Site d r ≃ Base d × Cell d r where
  toFun
    | hub x => (x,none)
    | node x i k s a => (x,some (i,k,s,a))
  invFun
    | (x,none) => hub x
    | (x,some (i,k,s,a)) => node x i k s a
  left_inv := by rintro (x|⟨x,i,k,s,a⟩) <;> rfl
  right_inv := by rintro ⟨x,(_|⟨i,k,s,a⟩)⟩ <;> rfl

theorem translation_cells (w : Base d) (v : Site d r) :
    cellCoordinates (translate w v) = (w+(cellCoordinates v).1,(cellCoordinates v).2) := by
  cases v <;> rfl

theorem finite_cell_count : Fintype.card (Cell d r) = 1+(d+1)*(r+1)*2*(2*d+2) := by
  simp [Nat.mul_assoc,Nat.add_comm]

theorem hub_start (x : Base d) (i : Axis d) :
    (lattice d r).Adj (hub x) (node x i first false 0) := by
  change hubPort x x i first false 0
  simp [hubPort]

theorem hub_end (x : Base d) (i : Axis d) :
    (lattice d r).Adj (node x i last true 0) (hub (x+unit i)) := by
  change hubPort (x+unit i) x i last true 0
  simp [hubPort]

theorem internal (x : Base d) (i : Axis d) (k : Layer r)
    (a b : PortIndex d) (h : ¬(a=0 ∧ b=0)) :
    (lattice d r).Adj (node x i k false a) (node x i k true b) :=
  ⟨rfl,rfl,Or.inl ⟨rfl,h⟩⟩

theorem bridge (x : Base d) (i : Axis d) (k : Fin r) :
    (lattice d r).Adj (node x i k.castSucc true 0) (node x i k.succ false 0) :=
  ⟨rfl,rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩

theorem one_ne_port_zero : (1:PortIndex d) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 1 % (2*d+2) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  contradiction

theorem inside_piece (x : Base d) (i : Axis d) (k : Layer r)
    (s : Bool) (a : PortIndex d) :
    (lattice d r).Reachable (node x i k false 0) (node x i k s a) := by
  have h01 := internal x i k 0 1 (fun h => one_ne_port_zero h.2)
  have h11 := internal x i k 1 1 (fun h => one_ne_port_zero h.1)
  have h10 := internal x i k 1 0 (fun h => one_ne_port_zero h.1)
  cases s
  · have ha1 := internal x i k a 1 (fun h => one_ne_port_zero h.2)
    exact h01.reachable.trans ha1.symm.reachable
  · by_cases ha : a=0
    · subst a
      exact h01.reachable.trans (h11.symm.reachable.trans h10.reachable)
    · exact (internal x i k 0 a (fun h => ha h.2)).reachable

theorem reaches_left_port (x : Base d) (i : Axis d) (k : Layer r) :
    (lattice d r).Reachable (hub x) (node x i k false 0) := by
  induction k using Fin.induction with
  | zero => exact (hub_start x i).reachable
  | succ k ih => exact ih.trans ((inside_piece x i k.castSucc true 0).trans (bridge x i k).reachable)

theorem reaches_site (x : Base d) (i : Axis d) (k : Layer r) (s : Bool) (a : PortIndex d) :
    (lattice d r).Reachable (hub x) (node x i k s a) :=
  (reaches_left_port x i k).trans (inside_piece x i k s a)

theorem reaches_step (x : Base d) (i : Axis d) :
    (lattice d r).Reachable (hub x) (hub (x+unit i)) :=
  (reaches_site x i last true 0).trans (hub_end x i).reachable

theorem reaches_hub (x y : Base d) : (lattice d r).Reachable (hub x) (hub y) := by
  classical
  let H : AddSubgroup (Base d) :=
   {carrier := {z | ∀ t : Base d, (lattice d r).Reachable (hub t) (hub (t+z))}
    zero_mem' := by intro v; simpa only [add_zero] using (SimpleGraph.Reachable.refl (G:=lattice d r) (hub v))
    add_mem' := by
      intro u v hu hv t
      change ∀ t, (lattice d r).Reachable (hub t) (hub (t+u)) at hu
      change ∀ t, (lattice d r).Reachable (hub t) (hub (t+v)) at hv
      exact add_assoc t u v ▸ (hu t).trans (hv (t+u))
    neg_mem' := by
      intro u hu t
      change ∀ t, (lattice d r).Reachable (hub t) (hub (t+u)) at hu
      simpa only [add_assoc,neg_add_cancel,add_zero] using (hu (t+-u)).symm }
  have hu (i : Axis d) : unit i ∈ H := fun t => reaches_step t i
  have hg (z : Base d) : z ∈ H := by
    have hz : (∑ i : Axis d, z i • unit i) = z := by
      ext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp [unit]
      · intro i _ hi
        simp [unit,Pi.single_eq_of_ne hi.symm]
      · simp
    rw [← hz]
    exact H.sum_mem (fun i _ => H.zsmul_mem (hu i) (z i))
  have hy : ∀ t, (lattice d r).Reachable (hub t) (hub (t+(y-x))) := hg (y-x)
  rw [show y=x+(y-x) by abel]
  exact hy x

def anchor : Site d r → Base d
  | hub x => x
  | node x _ _ _ _ => x

theorem from_anchor (v : Site d r) : (lattice d r).Reachable (hub (anchor v)) v := by
  cases v with
  | hub x => exact SimpleGraph.Reachable.rfl
  | node x i k s a => exact reaches_site x i k s a

theorem connected : (lattice d r).Connected := by
  refine { preconnected := ?_, nonempty := ⟨hub 0⟩ }
  intro v w
  exact (from_anchor v).symm.trans ((reaches_hub (anchor v) (anchor w)).trans (from_anchor w))

/-- The actual periodic decorated graph: all degrees are high, with
the exact finite translation cell and a connected bipartition. -/
theorem decorated_lattice (d r : ℕ) :
    (lattice d r).Connected ∧ (lattice d r).IsBipartite ∧
    (∀ v, Nat.card ((lattice d r).neighborSet v)=2*(d+1)) ∧
    Fintype.card (Cell d r)=1+(d+1)*(r+1)*2*(2*d+2) :=
  ⟨connected,bipartite,degree_exact,finite_cell_count⟩

#print axioms decorated_lattice
#print axioms translation

end AKLT.Site
