import NT.MathematicalPhysics.Aklt.Geometry

open Finset
open scoped BigOperators

namespace AKLT.Site

variable {d r : ℕ}

private theorem dist_of_edge {u v : Site d r} (h : (lattice d r).Adj u v) :
    (lattice d r).dist u v ≤ 1 :=
  SimpleGraph.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

theorem dist_inside_piece (x : Base d) (i : Axis d) (k : Layer r)
    (s : Bool) (a : PortIndex d) :
    (lattice d r).dist (node x i k false 0) (node x i k s a) ≤ 3 := by
  have h01 := internal x i k 0 1 (fun h => one_ne_port_zero h.2)
  have h11 := internal x i k 1 1 (fun h => one_ne_port_zero h.1)
  have h10 := internal x i k 1 0 (fun h => one_ne_port_zero h.1)
  cases s
  · have ha1 := internal x i k a 1 (fun h => one_ne_port_zero h.2)
    have h : (lattice d r).dist (node x i k false 0) (node x i k false a) ≤ 2 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons h01 (.cons ha1.symm .nil))
    exact h.trans (by decide)
  · by_cases ha : a=0
    · subst a
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h01 (.cons h11.symm (.cons h10 .nil)))
    · exact (dist_of_edge (internal x i k 0 a (fun h => ha h.2))).trans (by decide)

theorem dist_left_port (x : Base d) (i : Axis d) (k : Layer r) :
    (lattice d r).dist (hub x) (node x i k false 0) ≤ 4*k.val+1 := by
  induction k using Fin.induction with
  | zero => exact dist_of_edge (hub_start x i)
  | succ k ih =>
    have h := (connected (d:=d) (r:=r)).dist_triangle
      (u:=hub x) (v:=node x i k.castSucc false 0) (w:=node x i k.succ false 0)
    have h' := (connected (d:=d) (r:=r)).dist_triangle
      (u:=node x i k.castSucc false 0) (v:=node x i k.castSucc true 0) (w:=node x i k.succ false 0)
    have hi := dist_inside_piece x i k.castSucc true 0
    have hb := dist_of_edge (bridge x i k)
    simp only [Fin.val_castSucc,Fin.val_succ] at *
    omega

def hubStepLength (r : ℕ) : ℕ := 4*r+5

theorem dist_anchor_le (v : Site d r) :
    (lattice d r).dist (hub (anchor v)) v ≤ hubStepLength r := by
  cases v with
  | hub => simp [anchor]
  | node x i k s a =>
    have h := (connected (d:=d) (r:=r)).dist_triangle
      (u:=hub x) (v:=node x i k false 0) (w:=node x i k s a)
    have hr := k.isLt
    have hL := dist_left_port x i k
    have hP := dist_inside_piece x i k s a
    change (lattice d r).dist (hub x) (node x i k s a) ≤ 4*r+5
    omega

theorem dist_hub_step (x : Base d) (i : Axis d) :
    (lattice d r).dist (hub x) (hub (x+unit i)) ≤ hubStepLength r := by
  have h := (connected (d:=d) (r:=r)).dist_triangle
    (u:=hub x) (v:=node x i last true 0) (w:=hub (x+unit i))
  have h' := (connected (d:=d) (r:=r)).dist_triangle
    (u:=hub x) (v:=node x i last false 0) (w:=node x i last true 0)
  have hL := dist_left_port (r:=r) x i last
  have hi := dist_inside_piece (r:=r) x i last true 0
  have hb := dist_of_edge (hub_end (r:=r) x i)
  simp only [hubStepLength,last,Fin.val_last] at *
  omega

private theorem dist_hub_nsmul (x : Base d) (i : Axis d) (n : ℕ) :
    (lattice d r).dist (hub x) (hub (x+n • unit i)) ≤ hubStepLength r*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,←add_assoc, Nat.mul_succ]
    exact ((connected (d:=d) (r:=r)).dist_triangle
      (u:=hub x) (v:=hub (x+n • unit i)) (w:=hub (x+n • unit i+unit i))).trans
      (Nat.add_le_add ih (dist_hub_step _ _))

private theorem dist_hub_zsmul (x : Base d) (i : Axis d) (z : ℤ) :
    (lattice d r).dist (hub x) (hub (x+z • unit i)) ≤ hubStepLength r*z.natAbs := by
  rcases z with n|n
  · simpa only [Int.ofNat_eq_natCast,natCast_zsmul,Int.natAbs_natCast] using dist_hub_nsmul (r:=r) x i n
  · rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by simp [Int.negSucc_eq],
      neg_zsmul,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast,SimpleGraph.dist_comm]
    have he : x + -((n+1) • unit i) + (n+1) • unit i = x := by abel
    simpa only [he] using dist_hub_nsmul (r:=r) (x + -((n+1) • unit i)) i (n+1)

theorem dist_hubs_l1 (x y : Base d) :
    (lattice d r).dist (hub x) (hub y) ≤
      hubStepLength r * ∑ i : Axis d, (y i-x i).natAbs := by
  classical
  let z := y-x
  have hsum : (∑ i : Axis d, z i • unit i)=z := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [unit]
    · intro i _ hi
      simp [unit,Pi.single_eq_of_ne hi.symm]
    · simp
  have h (S : Finset (Axis d)) : ∀ a : Base d,
      (lattice d r).dist (hub a) (hub (a+∑ i∈S, z i • unit i)) ≤
        hubStepLength r * ∑ i∈S, (z i).natAbs := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      intro a
      rw [sum_insert hi,sum_insert hi,←add_assoc,Nat.mul_add]
      exact ((connected (d:=d) (r:=r)).dist_triangle
        (u:=hub a) (v:=hub (a+z i • unit i)) (w:=hub ((a+z i • unit i)+∑ j∈S, z j • unit j))).trans
        (Nat.add_le_add (dist_hub_zsmul a i (z i)) (ih _))
  have hx : x+z=y := by unfold z; abel
  have hfin := h univ x
  rw [hsum,hx] at hfin
  exact hfin

/-- Quantitative comparison with graph distance on the literal decorated
lattice. The two endpoint offsets cost at most one coarse step each. -/
theorem distance_le_anchor_l1 (u v : Site d r) :
    (lattice d r).dist u v ≤ hubStepLength r *
      (2+∑ i : Axis d, (anchor v i-anchor u i).natAbs) := by
  have h := (connected (d:=d) (r:=r)).dist_triangle
    (u:=u) (v:=hub (anchor u)) (w:=v)
  have h' := (connected (d:=d) (r:=r)).dist_triangle
    (u:=hub (anchor u)) (v:=hub (anchor v)) (w:=v)
  have hu := dist_anchor_le u
  have hv := dist_anchor_le v
  have hh := dist_hubs_l1 (r:=r) (anchor u) (anchor v)
  rw [SimpleGraph.dist_comm] at hu
  rw [Nat.mul_add,Nat.mul_succ,Nat.mul_one]
  omega

/-- A lower bound on actual graph distance gives a large difference
along at least one coarse coordinate, with explicit constants. -/
theorem large_graph_distance_has_coordinate (u v : Site d r) (n : ℕ)
    (h : hubStepLength r * (2+(d+1)*n) < (lattice d r).dist u v) :
    ∃ i : Axis d, (n:ℤ)+1 ≤ |anchor u i-anchor v i| := by
  classical
  by_contra hn
  push Not at hn
  have hs (i : Axis d) : (anchor v i-anchor u i).natAbs ≤ n := by
    have hi := hn i
    rw [abs_sub_comm,← Int.natCast_natAbs] at hi
    omega
  have hsum : ∑ i : Axis d, (anchor v i-anchor u i).natAbs ≤ (d+1)*n := by
    calc
      _ ≤ ∑ _ : Axis d, n := sum_le_sum (fun i _ => hs i)
      _ = _ := by simp
  exact (not_lt_of_ge ((distance_le_anchor_l1 u v).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsum _)))) h

#print axioms distance_le_anchor_l1
#print axioms large_graph_distance_has_coordinate

end AKLT.Site
