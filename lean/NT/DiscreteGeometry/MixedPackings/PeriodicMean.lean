import NT.DiscreteGeometry.MixedPackings.PeriodicAlgebra

open Set Finset

namespace TSStack
noncomputable section

def siteBasisEquiv : Z3 ≃ Site :=
  Equiv.ofBijective (fun z => ⟨basisVector z,(D3_basis _).mpr ⟨z,rfl⟩⟩)
    ⟨fun _ _ h => basisVector_injective (congrArg Subtype.val h),fun u => by
      obtain ⟨z,hz⟩ := (D3_basis u.1).mp u.2
      exact ⟨z,Subtype.ext hz⟩⟩

def basisCoordinates (z : Z3) (hz : D3 z) : Z3 := siteBasisEquiv.symm ⟨z,hz⟩

theorem basisCoordinates_e (i : Fin 3) (hi : D3 (rootBasis i)) :
    basisCoordinates (rootBasis i) hi=e i :=
  siteBasisEquiv.symm_apply_apply (e i)

theorem basisCoordinates_add {u v : Z3} (hu : D3 u) (hv : D3 v) :
    basisCoordinates (u+v) (D3_add hu hv) =
      basisCoordinates u hu+basisCoordinates v hv := by
  apply basisVector_injective
  have he (z : Z3) (hz : D3 z) : basisVector (basisCoordinates z hz)=z :=
    congrArg Subtype.val (siteBasisEquiv.apply_symm_apply ⟨z,hz⟩)
  rw [he]
  have hh (a b : Z3) : basisVector (a+b)=basisVector a+basisVector b := by
    funext j
    fin_cases j <;> simp [basisVector,Pi.add_apply] <;> ring
  rw [hh,he,he]

theorem basisCoordinates_sub {u v : Z3} (hu : D3 u) (hv : D3 v) :
    basisCoordinates (u-v) (D3_sub hu hv) =
      basisCoordinates u hu-basisCoordinates v hv := by
  have hp := basisCoordinates_add (D3_sub hu hv) hv
  have he : (⟨(u-v)+v,D3_add (D3_sub hu hv) hv⟩ : Site) = ⟨u,hu⟩ :=
    Subtype.ext (by abel)
  have h := congrArg siteBasisEquiv.symm he
  change basisCoordinates ((u-v)+v) _ = basisCoordinates u hu at h
  rw [h] at hp
  exact eq_sub_of_add_eq hp.symm

theorem dot3_add_right (x y z : R3) : dot3 x (y+z)=dot3 x y+dot3 x z := by
  simp [dot3,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem dot3_sum_right {ι : Type*} (x : R3) (f : ι→R3) (s : Finset ι) :
    dot3 x (∑ i ∈ s, f i) = ∑ i ∈ s, dot3 x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot3_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi,dot3_add_right,ih,Finset.sum_insert hi]

theorem dot4_sub_right (x y z : Point) : dot4 x (y-z)=dot4 x y-dot4 x z := by
  change dot3 x.1 (y.1-z.1)+x.2*(y.2-z.2)=_
  rw [dot3_sub_right]
  unfold dot4
  ring

theorem dot4_sum_right {ι : Type*} (x : Point) (f : ι→Point) (s : Finset ι) :
    dot4 x (∑ i ∈ s, f i) = ∑ i ∈ s, dot4 x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot4,dot3_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    change dot3 x.1 ((f i).1+(∑ i ∈ s,f i).1)+x.2*((f i).2+(∑ i ∈ s,f i).2)=_
    rw [dot3_add_right]
    unfold dot4
    ring

theorem sum_shift {G R : Type*} [Fintype G] [AddGroup G] [AddCommMonoid R]
    (a : G) (f : G→R) : (∑ x : G, f (x+a))=∑ x : G, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

structure Strain where
  hh : Mat3
  hv : R3
  vh : R3
  vv : ℝ

def Strain.trace (A : Strain) : ℝ := trace3 A.hh+A.vv

def Strain.edgeForm (A : Strain) (w : R3) (h : ℝ) : ℝ :=
  quad3 A.hh w + h*dot3 w (A.hv+A.vh) + h^2*A.vv

/-- The discrete contact graph of a periodic cell. The horizontal
quotient is any finite-index image of the FCC basis lattice. A
registry twist at a gap may encode a sheared choice of supercell. -/
structure PeriodicCell (K G : Type*) [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G] where
  next : Equiv.Perm K
  cyclic : ∀ i j, ∃ n : ℕ, (next^[n]) i=j
  gap : K→Gap
  proj : Z3→+G
  onto : Function.Surjective proj
  twist : K→G

namespace Gap

abbrev Step (g : Gap) := Fin g.steps.length

def stepAt (g : Gap) (j : g.Step) : Z3 := g.steps[j.val]

theorem stepAt_mem (g : Gap) (j : g.Step) : g.stepAt j∈g.steps :=
  List.getElem_mem j.isLt

theorem stepAt_surj (g : Gap) {z : Z3} (hz : z∈g.steps) : ∃ j : g.Step, g.stepAt j=z := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hz
  exact ⟨⟨j,hj⟩,he⟩

theorem sum_steps {R : Type*} [AddCommMonoid R] (g : Gap) (f : Z3→R) :
    (∑ j : g.Step, f (g.stepAt j)) = (g.steps.map f).sum := by
  calc
    _ = (List.ofFn (fun j : g.Step => f (g.stepAt j))).sum := List.sum_ofFn.symm
    _ = _ := by
      change (List.ofFn (f ∘ (fun j : Fin g.steps.length => g.steps[j.val]))).sum = _
      rw [← List.map_ofFn,List.ofFn_getElem]

theorem sum_steps_const (g : Gap) (b : ℝ) :
    (∑ _j : g.Step, b)=(g.count:ℝ)*b := by
  simp [Step,steps_count,nsmul_eq_mul]

theorem moment_step (g : Gap) (a b : Fin 3) :
    (∑ j : g.Step, g.horizontalOffset (g.stepAt j) a *
      g.horizontalOffset (g.stepAt j) b) = if a=b then (g.count:ℝ)*(g.horizontalSq:ℝ)/3 else 0 := by
  rw [g.sum_steps (fun z => g.horizontalOffset z a*g.horizontalOffset z b)]
  exact g.offset_moment a b

theorem sum_dot3_offsets (g : Gap) (v : R3) :
    (∑ j : g.Step, dot3 (g.horizontalOffset (g.stepAt j)) v)=0 := by
  simp only [dot3]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.sum_mul,g.sum_steps (fun z => g.horizontalOffset z a),g.offset_sum_zero,zero_mul]

theorem sum_quad3_offsets (g : Gap) (B : Mat3) :
    (∑ j : g.Step, quad3 B (g.horizontalOffset (g.stepAt j))) =
      (g.count:ℝ)*(g.horizontalSq:ℝ)/3 * trace3 B := by
  let w (j : g.Step) := g.horizontalOffset (g.stepAt j)
  change (∑ j : g.Step, quad3 B (w j)) = _
  have he (j : g.Step) :
      quad3 B (w j) = ∑ a : Fin 3, ∑ b : Fin 3, B a b*(w j a*w j b) := by
    simp only [quad3,dot3,Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Eq.trans _ (show (∑ a : Fin 3, (g.count:ℝ)*(g.horizontalSq:ℝ)/3*B a a) =
      (g.count:ℝ)*(g.horizontalSq:ℝ)/3*trace3 B by rw [trace3,Finset.mul_sum])
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change (∑ b : Fin 3, B a b*(∑ j : g.Step, w j a*w j b))=_
  simp only [w,moment_step]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [if_pos rfl]
    ring
  · intro b hb hne
    rw [if_neg hne.symm,mul_zero]

end Gap

namespace PeriodicCell

variable {K G : Type*} [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G]
  (P : PeriodicCell K G)

def horizontalTarget (x : G) (w : Z3) (hw : w∈horizontalRoots) : G :=
  x+P.proj (basisCoordinates w (horizontalRoots_D3 hw))

def upwardTarget (i : K) (x : G) (z : (P.gap i).Step) : G :=
  x+(P.proj (basisCoordinates ((P.gap i).stepAt z) ((P.gap i).steps_D3 ((P.gap i).stepAt_mem z)))+
    P.twist i)

def hGain (A : Strain) (v : K→G→Point) (i : K) (x : G)
    (w : Z3) (hw : w∈horizontalRoots) : ℝ :=
  quad3 A.hh (asReal w) + dot4 (asReal w,0) (v i (P.horizontalTarget x w hw)-v i x)

def vGain (A : Strain) (v : K→G→Point) (i : K) (x : G)
    (z : (P.gap i).Step) : ℝ :=
  let h := (P.gap i).height
  let w := (P.gap i).horizontalOffset ((P.gap i).stepAt z)
  A.edgeForm w h+dot4 (w,h) (v (P.next i) (P.upwardTarget i x z)-v i x)

def FirstOrderFeasible (A : Strain) (v : K→G→Point) : Prop :=
  (∀ i x w (hw : w∈horizontalRoots), 0≤P.hGain A v i x w hw) ∧
  (∀ i x z, 0≤P.vGain A v i x z) ∧ A.trace≤0

def total (v : K→G→Point) (i : K) : Point := ∑ x : G, v i x

theorem sum_hGain (A : Strain) (v : K→G→Point) (i : K) (w : Z3)
    (hw : w∈horizontalRoots) :
    (∑ x : G, P.hGain A v i x w hw) = (Fintype.card G:ℝ)*quad3 A.hh (asReal w) := by
  unfold hGain horizontalTarget
  simp_rw [dot4_sub_right,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [sum_shift _ (fun y => dot4 (asReal w,0) (v i y)),sub_self,add_zero,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem sum_vGain_per_offset (A : Strain) (v : K→G→Point) (i : K) (z : (P.gap i).Step) :
    (∑ x : G, P.vGain A v i x z) =
    (Fintype.card G:ℝ)*A.edgeForm ((P.gap i).horizontalOffset ((P.gap i).stepAt z)) (P.gap i).height +
      dot4 ((P.gap i).horizontalOffset ((P.gap i).stepAt z),(P.gap i).height)
        (total v (P.next i)-total v i) := by
  let h := (P.gap i).height
  let w := (P.gap i).horizontalOffset ((P.gap i).stepAt z)
  let a := P.proj (basisCoordinates ((P.gap i).stepAt z)
    ((P.gap i).steps_D3 ((P.gap i).stepAt_mem z)))+P.twist i
  change (∑ x : G, (A.edgeForm w h+dot4 (w,h) (v (P.next i) (x+a)-v i x))) = _
  simp_rw [dot4_sub_right,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [sum_shift a (fun y => dot4 (w,h) (v (P.next i) y)),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← dot4_sum_right,← dot4_sum_right]
  rfl

def gapSum (A : Strain) (v : K→G→Point) (i : K) : ℝ :=
  ∑ z : (P.gap i).Step, ∑ x : G, P.vGain A v i x z

theorem gapSum_formula (A : Strain) (v : K→G→Point) (i : K) :
    P.gapSum A v i =
      (Fintype.card G:ℝ)*((P.gap i).count:ℝ)*
        (((P.gap i).horizontalSq:ℝ)/3*trace3 A.hh + (P.gap i).height^2*A.vv) +
      ((P.gap i).count:ℝ)*(P.gap i).height*((total v (P.next i)).2-(total v i).2) := by
  let g := P.gap i
  let h := g.height
  let d := total v (P.next i)-total v i
  let w (z : g.Step) := g.horizontalOffset (g.stepAt z)
  have hsum := P.sum_vGain_per_offset A v i
  unfold gapSum
  simp_rw [hsum]
  change (∑ z : g.Step, ((Fintype.card G:ℝ)*A.edgeForm (w z) h+dot4 (w z,h) d)) = _
  simp only [Strain.edgeForm,dot4,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [w,Gap.sum_quad3_offsets,Gap.sum_dot3_offsets,mul_zero,add_zero,zero_add,Gap.sum_steps_const]
  change (Fintype.card G:ℝ)*_+_ =
    (Fintype.card G:ℝ)*(g.count:ℝ)*((g.horizontalSq:ℝ)/3*trace3 A.hh+h^2*A.vv)+
    (g.count:ℝ)*h*d.2
  ring

#print axioms gapSum_formula

end PeriodicCell
end
end TSStack
