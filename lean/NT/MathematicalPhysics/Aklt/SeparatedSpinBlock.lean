import NT.MathematicalPhysics.Aklt.SpinExpectationReality

open Finset Matrix Complex
open scoped BigOperators

namespace AKLT.Site

variable {d r : ℕ}

private theorem adj_anchor_step {u v : Site d r} (h : (lattice d r).Adj u v) (j : Axis d) :
    |anchor u j-anchor v j|≤1 := by
  change Adj u v at h
  cases u with
  | hub x =>
    cases v with
    | hub y => exact False.elim h
    | node y i k b a =>
      change hubPort x y i k b a at h
      cases b
      · have hx : x=y := h.2.2
        simp [anchor,hx]
      · have hx : x=y+unit i := h.2.2
        simp only [anchor,hx,Pi.add_apply,CoarseRegion.unit_apply]
        split_ifs <;> norm_num
  | node x i k b a =>
    cases v with
    | hub y =>
      change hubPort y x i k b a at h
      cases b
      · have hx : y=x := h.2.2
        simp [anchor,hx]
      · have hx : y=x+unit i := h.2.2
        simp only [anchor,hx,Pi.add_apply,CoarseRegion.unit_apply]
        split_ifs <;> norm_num
    | node y l k' b' a' =>
      have hx : x=y := h.1
      simp [anchor,hx]

private theorem walk_anchor_le_length {x y : Site d r} (p : (lattice d r).Walk x y) (j : Axis d) :
    |anchor x j-anchor y j|≤(p.length:ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w h p hp =>
    have h₁ := adj_anchor_step h j
    have h₂ := abs_sub_le (anchor u j) (anchor v j) (anchor w j)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

/-- Each physical edge changes a coarse anchor coordinate by at most
one. In particular a large coordinate gap gives genuine physical
graph separation. -/
theorem anchor_coordinate_le_dist (x y : Site d r) (j : Axis d) :
    |anchor x j-anchor y j|≤((lattice d r).dist x y:ℤ) := by
  obtain ⟨p,hp⟩ := (connected (d:=d) (r:=r)).exists_walk_length_eq_dist x y
  simpa only [hp] using walk_anchor_le_length p j

/-- The site of the prescribed translation-cell type at a given anchor. -/
def cellSite (c : Cell d r) (x : Base d) : Site d r :=
  cellCoordinates.symm (x,c)

@[simp] theorem anchor_cellSite (c : Cell d r) (x : Base d) :
    anchor (cellSite c x)=x := by
  rcases c with _|⟨i,k,b,a⟩ <;> rfl

@[simp] theorem translate_cellSite (c : Cell d r) (x w : Base d) :
    translate w (cellSite c x)=cellSite c (w+x) := by
  rcases c with _|⟨i,k,b,a⟩ <;> rfl

noncomputable def separatedOffset (d margin gap j : ℕ) : Base d :=
  (fun _ => (margin:ℤ)+2) + (j*gap:ℕ) • unit (0 : Axis d)

theorem separatedOffset_apply (d margin gap j : ℕ) (i : Axis d) :
    separatedOffset d margin gap j i=(margin:ℤ)+2+(if i=0 then (j*gap:ℕ) else 0) := by
  classical
  simp [separatedOffset,Pi.add_apply,CoarseRegion.unit_apply,nsmul_eq_mul]

theorem separated_cellSite_distance (c : Cell d r) (m g : ℕ) {i j : ℕ} (hij : i≠j) :
    g ≤ (lattice d r).dist (cellSite c (separatedOffset d m g i))
      (cellSite c (separatedOffset d m g j)) := by
  have h := anchor_coordinate_le_dist (cellSite c (separatedOffset d m g i))
    (cellSite c (separatedOffset d m g j)) (0 : Axis d)
  simp only [anchor_cellSite,separatedOffset_apply,if_true] at h
  rcases lt_or_gt_of_ne hij with hi|hj
  · have hmul : i*g+g ≤ j*g := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right g hi
    rw [abs_of_nonpos (by omega)] at h
    omega
  · have hmul : j*g+g ≤ i*g := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right g hj
    rw [abs_of_nonneg (by omega)] at h
    omega

#print axioms anchor_coordinate_le_dist
#print axioms separated_cellSite_distance

end AKLT.Site

namespace AKLT.CoarseRegion

open Site

/-- A finite set of arbitrarily many separated observations of one
cell type, all with the required face margin in an explicit fixed
host cube. The offsets are nonnegative. -/
theorem separated_cellSite_host_cube (d r m g B : ℕ) (c : Cell d r) :
    ∃ N, ∃ p : Fin B → PhysicalProbe (cube d N) r,
      (∀ i, (regionIndex (cube d N) r (p i)).val=cellSite c (separatedOffset d m g i.val)) ∧
      ∀ i j, (m:ℤ)+1 ≤ anchor (regionIndex (cube d N) r (p i)).val j ∧
        anchor (regionIndex (cube d N) r (p i)).val j+(m:ℤ)+1 < (N:ℤ) := by
  let N := 2*m+B*g+4
  let x (i : Fin B) := cellSite c (separatedOffset d m g i.val)
  have h (i : Fin B) (j : Axis d) :
      (m:ℤ)+1≤anchor (x i) j ∧ anchor (x i) j+(m:ℤ)+1<(N:ℤ) := by
    simp only [x,anchor_cellSite,separatedOffset_apply]
    have hmul : i.val*g≤B*g := Nat.mul_le_mul_right _ i.isLt.le
    dsimp only [N]
    split_ifs <;> push_cast <;> omega
  let v (i : Fin B) : Region (cube d N) r :=
    ⟨x i,mem_region_cube_of_anchor_margin N (x i) (fun j => by have hi := h i j; omega)⟩
  let p (i : Fin B) := (regionIndex (cube d N) r).symm (v i)
  have hp (i : Fin B) : regionIndex (cube d N) r (p i)=v i :=
    (regionIndex (cube d N) r).apply_symm_apply (v i)
  exact ⟨N,p,fun i => congrArg Subtype.val (hp i),fun i j => by rw [hp]; exact h i j⟩

#print axioms separated_cellSite_host_cube

end AKLT.CoarseRegion
