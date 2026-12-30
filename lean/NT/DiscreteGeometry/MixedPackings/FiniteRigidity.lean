import NT.DiscreteGeometry.MixedPackings.Stack

open Set Finset

namespace TSStack
noncomputable section

abbrev Site := {z : Z3 // D3 z}

def dot3 (x y : R3) : ℝ := ∑ i, x i * y i
def dot4 (p q : Point) : ℝ := dot3 p.1 q.1+p.2*q.2

theorem dot3_vec (a b c : ℤ) (y : R3) :
    dot3 (asReal ![a,b,c]) y = (a:ℝ)*y 0+(b:ℝ)*y 1+(c:ℝ)*y 2 := by
  rw [dot3,Fin.sum_univ_three]
  rfl

theorem dot3_sub_right (x y z : R3) : dot3 x (y-z)=dot3 x y-dot3 x z := by
  simp [dot3,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem dot3_zero_right (x : R3) : dot3 x 0=0 := by simp [dot3]

theorem dot3_zero_left (x : R3) : dot3 0 x=0 := by simp [dot3]

theorem D3_zsmul {z : Z3} (hz : D3 z) (n : ℤ) : D3 (n • z) := by
  obtain ⟨k,hk⟩ := hz
  refine ⟨n*k,?_⟩
  change (∑ i : Fin 3, n*(z i)) = n*k+n*k
  rw [← Finset.mul_sum,hk,mul_add]

/-- An increasing sequence on a whole line of sites cannot leave zero
and return there if all nonzero terms have finite support. -/
theorem monotone_zero_of_finite_support {f : ℤ → ℝ}
    (hm : Monotone f) (hf : {n | f n≠0}.Finite) : ∀ n, f n=0 := by
  obtain ⟨l,hl⟩ := hf.bddBelow
  obtain ⟨u,hu⟩ := hf.bddAbove
  intro n
  let lo := min n (l-1)
  let hi := max n (u+1)
  have hlo : f lo=0 := by
    by_contra h
    have hh : l≤lo := hl h
    have hp : lo≤l-1 := min_le_right _ _
    omega
  have hhi : f hi=0 := by
    by_contra h
    have hh : hi≤u := hu h
    have hp : u+1≤hi := le_max_right _ _
    omega
  exact le_antisymm
    (hhi ▸ hm (le_max_left n (u+1))) (hlo ▸ hm (min_le_left n (l-1)))

def Supported (v : Index → Point) : Prop := {p | v p≠0}.Finite

namespace Stacking

variable (S : Stacking)

/-- First-order nondecrease of squared length along every initial contact. -/
def ContactFeasible (v : Index → Point) : Prop :=
  ∀ p q : Index, distSq (S.center p) (S.center q)=2 →
    0≤dot4 (S.center q-S.center p) (v q-v p)

def lineSite (i : ℤ) (u : Site) (w : Z3) (hw : D3 w) (k : ℤ) : Index :=
  (i,⟨u.1+k • w,D3_add u.2 (D3_zsmul hw k)⟩)

theorem lineSite_injective (i : ℤ) (u : Site) (w : Z3) (hw : D3 w) (hn : w≠0) :
    Function.Injective (lineSite i u w hw) := by
  obtain ⟨j,hj⟩ : ∃ j, w j≠0 := by
    by_contra! h
    exact hn (funext h)
  intro k l he
  have hh := congrArg (fun p : Index => p.2.1 j) he
  change u.1 j+k*w j = u.1 j+l*w j at hh
  exact mul_right_cancel₀ hj (add_left_cancel hh)

theorem lineSite_step (i : ℤ) (u : Site) (w : Z3) (hw : D3 w) (k : ℤ) :
    (lineSite i u w hw (k+1)).2.1-(lineSite i u w hw k).2.1=w := by
  change u.1+(k+1) • w-(u.1+k • w)=w
  rw [add_zsmul,one_zsmul]
  abel

theorem root_line_contact (i : ℤ) (u : Site) {w : Z3}
    (hw : w∈horizontalRoots) (k : ℤ) :
    distSq (S.center (lineSite i u w (horizontalRoots_D3 hw) k))
      (S.center (lineSite i u w (horizontalRoots_D3 hw) (k+1)))=2 := by
  change distSq (S.center (i,(lineSite i u w (horizontalRoots_D3 hw) k).2))
    (S.center (i,(lineSite i u w (horizontalRoots_D3 hw) (k+1)).2)) = 2
  rw [S.same_layer_distance,lineSite_step, (horizontalRoots_exact w).mp hw]
  norm_num

theorem root_line_displacement (i : ℤ) (u : Site) (w : Z3) (hw : D3 w) (k : ℤ) :
    S.center (lineSite i u w hw (k+1))-S.center (lineSite i u w hw k) =
      (asReal w,0) := by
  apply Prod.ext _ (by change S.vertical i-S.vertical i=0; ring)
  change (S.horizontal i+asReal (lineSite i u w hw (k+1)).2.1) -
     (S.horizontal i+asReal (lineSite i u w hw k).2.1) = asReal w
  rw [add_sub_add_left_eq_sub]
  calc
    _ = asReal ((lineSite i u w hw (k+1)).2.1-(lineSite i u w hw k).2.1) := by
      funext j
      simp [asReal,Pi.sub_apply]
    _ = _ := congrArg asReal (lineSite_step i u w hw k)

theorem finite_velocity_horizontal_test (v : Index→Point) (hv : Supported v)
    (hF : S.ContactFeasible v) (p : Index) {w : Z3} (hw : w∈horizontalRoots) :
    dot3 (asReal w) (v p).1=0 := by
  let F (k : ℤ) := dot3 (asReal w) (v (lineSite p.1 p.2 w (horizontalRoots_D3 hw) k)).1
  have hm : Monotone F := by
    apply monotone_int_of_le_succ
    intro k
    have hh := hF _ _ (S.root_line_contact p.1 p.2 hw k)
    rw [S.root_line_displacement] at hh
    change 0≤dot3 (asReal w) _ + 0 * _ at hh
    rw [zero_mul,add_zero] at hh
    change 0≤dot3 (asReal w) ((v (lineSite p.1 p.2 w (horizontalRoots_D3 hw) (k+1))).1 -
      (v (lineSite p.1 p.2 w (horizontalRoots_D3 hw) k)).1) at hh
    rw [dot3_sub_right] at hh
    exact sub_nonneg.mp hh
  have hn : w≠0 := by
    have h := (horizontalRoots_exact w).mp hw
    intro hz
    rw [hz] at h
    norm_num [sqz] at h
  have hfin : {k | F k≠0}.Finite := by
    apply (hv.preimage (lineSite_injective p.1 p.2 w (horizontalRoots_D3 hw) hn).injOn).subset
    intro k hk hz
    exact hk (by dsimp [F]; rw [hz]; exact dot3_zero_right _)
  have hf0 := monotone_zero_of_finite_support hm hfin 0
  have hline : lineSite p.1 p.2 w (horizontalRoots_D3 hw) 0=p := by
    refine Prod.ext (show (lineSite p.1 p.2 w (horizontalRoots_D3 hw) 0).1=p.1 from rfl) ?_
    apply Subtype.ext
    change p.2.1+0 • w=p.2.1
    simp
  simpa only [F,hline] using hf0

theorem finite_velocity_horizontal (v : Index→Point) (hv : Supported v)
    (hF : S.ContactFeasible v) (p : Index) :
    (v p).1=0 := by
  have h₁ := S.finite_velocity_horizontal_test v hv hF p
    (w := ![1,1,0]) (by simp [horizontalRoots])
  have h₂ := S.finite_velocity_horizontal_test v hv hF p
    (w := ![1,0,1]) (by simp [horizontalRoots])
  have h₃ := S.finite_velocity_horizontal_test v hv hF p
    (w := ![0,1,1]) (by simp [horizontalRoots])
  let x := (v p).1
  simp only [dot3_vec,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,zero_add] at h₁ h₂ h₃
  change x=0
  funext i
  fin_cases i
  · change (v p).1 0=0; linarith only [h₁,h₂,h₃]
  · change (v p).1 1=0; linarith only [h₁,h₂,h₃]
  · change (v p).1 2=0; linarith only [h₁,h₂,h₃]

theorem zero_mem_steps (g : Gap) : (0:Z3)∈g.steps := by
  cases g with
  | ortho =>
    apply List.mem_map.mpr
    refine ⟨e 0,?_,sub_self _⟩
    have h : e 0= ![1,0,0] := by funext i; fin_cases i <;> decide
    simp [Gap.axisUnit,h]
  | tetra =>
    change (0:Z3) ∈ [![0,0,0],![0,-1,-1],![-1,0,-1],![-1,-1,0]]
    have h : (0:Z3)=![0,0,0] := by funext i; fin_cases i <;> rfl
    rw [h]
    exact List.Mem.head _

theorem same_label_contact (i : ℤ) (z : Site) :
    distSq (S.center (i,z)) (S.center (i+1,z))=2 := by
  rw [S.adjacent_layer_distance,sub_self]
  exact ((S.mark i).adjacent_distance 0 D3_zero).2.mpr (zero_mem_steps _)

/-- Every first-order contact-feasible velocity with finite support
vanishes. Along each complete horizontal root line its axial projection
is nondecreasing and zero outside the finite moving set; the same
argument in the vertical direction then gives the last component. -/
theorem finite_support_rigid (v : Index→Point) (hv : Supported v)
    (hF : S.ContactFeasible v) : v=0 := by
  funext p
  apply Prod.ext (S.finite_velocity_horizontal v hv hF p) _
  let F (i : ℤ) := (v (i,p.2)).2
  have hm : Monotone F := by
    apply monotone_int_of_le_succ
    intro i
    have h := hF _ _ (S.same_label_contact i p.2)
    change 0≤dot3 _ ((v (i+1,p.2)).1-(v (i,p.2)).1) +
      (S.vertical (i+1)-S.vertical i)*(F (i+1)-F i) at h
    rw [S.finite_velocity_horizontal v hv hF (i+1,p.2),
      S.finite_velocity_horizontal v hv hF (i,p.2),
      sub_self,dot3_zero_right,zero_add] at h
    change 0≤(S.vertical (i+1)-S.vertical i)*(F (i+1)-F i) at h
    rw [S.vertical_succ,add_sub_cancel_left] at h
    have hg : 0<(S.mark i).height := zero_lt_one.trans_le (S.mark i).height_bounds.1
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hg).mp h)
  have hi : Function.Injective (fun i : ℤ => (i,p.2)) := fun _ _ h => congrArg Prod.fst h
  have hfin : {i | F i≠0}.Finite := by
    apply (hv.preimage hi.injOn).subset
    intro i hi hz
    exact hi (by dsimp [F]; rw [hz]; rfl)
  exact monotone_zero_of_finite_support hm hfin p.1

end Stacking

#print axioms Stacking.finite_support_rigid

end
end TSStack
