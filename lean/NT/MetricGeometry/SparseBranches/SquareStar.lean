import NT.MetricGeometry.SparseBranches.TowerGeometry

open Set Filter
open scoped Topology
namespace SparseBranching
noncomputable section

/-- If a route changes a bit, it pays for the distances from both
endpoints to a gluing point for that bit. -/
theorem Route.changedBit_two_sided {n : ℕ} {p q : RawPoint n} {a : ℝ}
    (h : Route n p q a) (j : BranchBit n) (hj : p.2 j≠q.2 j) :
    ∃ x∈wormholeSet n j, |p.1.val-x.val|+|q.1.val-x.val|≤a := by
  induction h with
  | along _ _ _ => exact (hj rfl).elim
  | switch x s u hs =>
    exact ⟨x,by by_contra hx; exact hj (hs j hx),by simp⟩
  | @join p q r a b h g ih ig =>
    by_cases he : p.2 j=q.2 j
    · obtain ⟨x,hx,hh⟩ := ig (fun hq => hj (he.trans hq))
      refine ⟨x,hx,?_⟩
      have h₁ := (abs_sub_le p.1.val q.1.val x.val).trans (add_le_add h.coordinate_le le_rfl)
      linarith only [hh,h₁]
    · obtain ⟨x,hx,hh⟩ := ih he
      refine ⟨x,hx,?_⟩
      have h₁ := abs_sub_le r.1.val q.1.val x.val
      rw [abs_sub_comm r.1.val q.1.val] at h₁
      have h₂ := h₁.trans (add_le_add g.coordinate_le le_rfl)
      linarith only [hh,h₂]

lemma radius_eq_inv_two_pow (n : ℕ) : radius n=((2:ℝ)^n)⁻¹ := by
  rw [radius,one_div,inv_pow]

lemma odd_dyadic_buffers (n : ℕ) (t : Position (n+1)) (ht : t.val%2=1) :
    radius (n+1)≤(dyadicPoint t).val ∧ (dyadicPoint t).val≤1-radius (n+1) := by
  have hN : 0<(2:ℝ)^(n+1) := by positivity
  have hpow : (2:ℕ)^(n+1)=2^n*2 := pow_succ _ _
  have hlt : t.val<2^(n+1)+1 := t.isLt
  have hLo : 1≤t.val := by omega
  have hHi : t.val+1≤2^(n+1) := by omega
  have h₁ : (1:ℝ)≤(t.val:ℝ) := by exact_mod_cast hLo
  have h₂ : (t.val:ℝ)+1≤(2:ℝ)^(n+1) := by exact_mod_cast hHi
  rw [radius_eq_inv_two_pow]
  change ((2:ℝ)^(n+1))⁻¹ ≤ (t.val:ℝ)/(2:ℝ)^(n+1) ∧
    (t.val:ℝ)/(2:ℝ)^(n+1)≤1-((2:ℝ)^(n+1))⁻¹
  constructor
  · rw [← one_div]
    exact div_le_div_of_nonneg_right h₁ hN.le
  · have h0 : ((2:ℝ)^(n+1))⁻¹ * (2:ℝ)^(n+1)=1 :=
      inv_mul_cancel₀ hN.ne'
    apply (div_le_iff₀ hN).mpr
    rw [sub_mul,one_mul,h0]
    linarith only [h₂]

abbrev ArmParameter := Set.Icc (0:ℝ) (1/2)
abbrev FourArms := Bool × Bool

def armOffset (side : Bool) (u : ArmParameter) (r : ℝ) : ℝ :=
  if side then u.val*r else -(u.val*r)

lemma armOffset_abs (side : Bool) (u : ArmParameter) {r : ℝ} (hr : 0≤r) :
    |armOffset side u r|=u.val*r := by
  cases side <;> simp [armOffset,abs_of_nonneg (mul_nonneg u.property.1 hr)]

def armBase (n : ℕ) (t : Position (n+1)) (ht : t.val%2=1)
    (side : Bool) (u : ArmParameter) : RealPosition :=
  ⟨(dyadicPoint t).val+armOffset side u (radius (n+1)),by
    have h := odd_dyadic_buffers n t ht
    have hr := radius_pos (n+1)
    have hLo : 0≤u.val*radius (n+1) := mul_nonneg u.property.1 hr.le
    have hHi : u.val*radius (n+1)≤radius (n+1)/2 := by
      have h' := mul_le_mul_of_nonneg_right u.property.2 hr.le
      linarith only [h']
    cases side <;> simp only [armOffset, Bool.false_eq_true, if_false, if_true] <;>
      exact ⟨by linarith [h.1,hLo,hHi],by linarith [h.2,hLo,hHi]⟩⟩

lemma armBase_distance_center (n : ℕ) (t : Position (n+1)) (ht : t.val%2=1)
    (side : Bool) (u : ArmParameter) :
    |(armBase n t ht side u).val-(dyadicPoint t).val|=u.val*radius (n+1) := by
  change |(dyadicPoint t).val+armOffset side u (radius (n+1))-(dyadicPoint t).val|=_
  rw [add_sub_cancel_left,armOffset_abs side u (radius_pos _).le]

lemma odd_dyadic_separation (n : ℕ) (t w : Position (n+1))
    (ht : t.val%2=1) (hw : w.val%2=1) (hne : t≠w) :
    2*radius (n+1)≤|(dyadicPoint t).val-(dyadicPoint w).val| := by
  have hne' : t.val≠w.val := fun h => hne (Fin.ext h)
  have hN : 0<(2:ℝ)^(n+1) := by positivity
  have hg : 2≤|(t.val:ℝ)-(w.val:ℝ)| := by
    rcases lt_or_gt_of_ne hne' with hlt|hgt
    · have h : (t.val:ℝ)+2≤(w.val:ℝ) := by exact_mod_cast (by omega : t.val+2≤w.val)
      rw [abs_of_nonpos (by linarith only [h])]
      linarith only [h]
    · have h : (w.val:ℝ)+2≤(t.val:ℝ) := by exact_mod_cast (by omega : w.val+2≤t.val)
      rw [abs_of_nonneg (by linarith only [h])]
      linarith only [h]
  change 2*radius (n+1)≤|(t.val:ℝ)/(2:ℝ)^(n+1)-(w.val:ℝ)/(2:ℝ)^(n+1)|
  rw [← sub_div,abs_div,abs_of_pos hN,radius_eq_inv_two_pow,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hg hN.le

/-- The central wormhole minimizes the cost of changing sheets from
any point on any of the four half-edges. -/
lemma armBase_distance_other_wormhole (n : ℕ) (h : IsBranchStep n) (t : Position (n+1))
    (ht : t.val%2=1) (side : Bool) (u : ArmParameter)
    {y : RealPosition} (hy : y∈wormholeSet (n+1) (newestBit n ((branchStep_iff_newBit n).mp h))) :
    u.val*radius (n+1)≤|(armBase n t ht side u).val-y.val| := by
  obtain ⟨w,hw,rfl⟩ := hy
  by_cases htw : t=w
  · subst w
    exact (armBase_distance_center n t ht side u).ge
  · have hw' := (newestBit_midpoint_iff_odd n h w).mp hw
    have hsep := odd_dyadic_separation n t w ht hw' htw
    have htri := abs_sub_le (dyadicPoint t).val (armBase n t ht side u).val (dyadicPoint w).val
    rw [abs_sub_comm (dyadicPoint t).val (armBase n t ht side u).val,armBase_distance_center] at htri
    have hu := mul_le_mul_of_nonneg_right u.property.2 (radius_pos (n+1)).le
    linarith only [hsep,htri,hu,radius_pos (n+1)]

def squareArm (n : ℕ) (h : IsBranchStep n) (t : Position (n+1)) (ht : t.val%2=1)
    (s : Sheet (n+1)) (i : FourArms) (u : ArmParameter) : Point (n+1) :=
  pointAt (armBase n t ht i.1 u)
    (Function.update s (newestBit n ((branchStep_iff_newBit n).mp h)) i.2)

lemma squareArm_center_sheet (n : ℕ) (h : IsBranchStep n) (t : Position (n+1)) (ht : t.val%2=1)
    (s : Sheet (n+1)) (b : Bool) :
    pointAt (dyadicPoint t) (Function.update s (newestBit n ((branchStep_iff_newBit n).mp h)) b)=
      pointAt (dyadicPoint t) s := by
  let j := newestBit n ((branchStep_iff_newBit n).mp h)
  apply pointAt_switch_eq
  intro k hk
  have hj : dyadicPoint t∈wormholeSet (n+1) j :=
    (dyadicPoint_mem_wormhole t j).mpr ((newestBit_midpoint_iff_odd n h t).mpr ht)
  have hne : k≠j := fun hkj => hk (by rw [hkj]; exact hj)
  exact Function.update_of_ne hne _ _

theorem squareArm_dist_center (n : ℕ) (h : IsBranchStep n) (t : Position (n+1)) (ht : t.val%2=1)
    (s : Sheet (n+1)) (i : FourArms) (u : ArmParameter) :
    dist (squareArm n h t ht s i u) (pointAt (dyadicPoint t) s)=u.val*radius (n+1) := by
  unfold squareArm
  rw [← squareArm_center_sheet n h t ht s i.2,(pointAt_isometry _).dist_eq]
  exact armBase_distance_center n t ht i.1 u

lemma armBase_same_side (n : ℕ) (t : Position (n+1)) (ht : t.val%2=1)
    (side : Bool) (u v : ArmParameter) :
    |(armBase n t ht side u).val-(armBase n t ht side v).val| =
      |u.val-v.val| * radius (n+1) := by
  change |((dyadicPoint t).val + armOffset side u (radius (n+1))) -
    ((dyadicPoint t).val + armOffset side v (radius (n+1)))|=_
  rw [add_sub_add_left_eq_sub]
  cases side
  · simp only [armOffset,Bool.false_eq_true,if_false]
    rw [show -(u.val*radius (n+1))- -(v.val*radius (n+1))= -((u.val-v.val)*radius (n+1)) by ring,
      abs_neg,abs_mul,abs_of_pos (radius_pos _)]
  · simp only [armOffset,if_true]
    rw [← sub_mul,abs_mul,abs_of_pos (radius_pos _)]

lemma armBase_opposite_side (n : ℕ) (t : Position (n+1)) (ht : t.val%2=1)
    {a b : Bool} (hab : a≠b) (u v : ArmParameter) :
    |(armBase n t ht a u).val-(armBase n t ht b v).val| =
      (u.val+v.val)*radius (n+1) := by
  have hpos : 0≤(u.val+v.val)*radius (n+1) :=
    mul_nonneg (add_nonneg u.property.1 v.property.1) (radius_pos _).le
  change |((dyadicPoint t).val + armOffset a u (radius (n+1))) -
    ((dyadicPoint t).val + armOffset b v (radius (n+1)))|=_
  rw [add_sub_add_left_eq_sub]
  cases a <;> cases b
  · exact (hab rfl).elim
  · simp only [armOffset, Bool.false_eq_true, if_false, if_true]
    rw [show -(u.val*radius (n+1))-v.val*radius (n+1)= -((u.val+v.val)*radius (n+1)) by ring,
      abs_neg,abs_of_nonneg hpos]
  · simp only [armOffset, Bool.false_eq_true, if_false, if_true]
    rw [show u.val*radius (n+1)- -(v.val*radius (n+1))=(u.val+v.val)*radius (n+1) by ring,
      abs_of_nonneg hpos]
  · exact (hab rfl).elim

/-- The whole four-armed half-star has its intrinsic tree distances
even when shortcuts through the rest of the graph are allowed. -/
theorem squareArm_dist (n : ℕ) (h : IsBranchStep n) (t : Position (n+1)) (ht : t.val%2=1)
    (s : Sheet (n+1)) (i k : FourArms) (u v : ArmParameter) :
    dist (squareArm n h t ht s i u) (squareArm n h t ht s k v)=
       (if i=k then |u.val-v.val| else u.val+v.val)*radius (n+1) := by
  classical
  by_cases hik : i=k
  · subst k
    rw [if_pos rfl]
    unfold squareArm
    rw [(pointAt_isometry _).dist_eq]
    exact armBase_same_side n t ht i.1 u v
  · rw [if_neg hik]
    have htri := dist_triangle (squareArm n h t ht s i u) (pointAt (dyadicPoint t) s)
      (squareArm n h t ht s k v)
    rw [dist_comm (pointAt (dyadicPoint t) s),squareArm_dist_center,squareArm_dist_center] at htri
    apply le_antisymm (htri.trans_eq (by ring))
    by_cases hs : i.1=k.1
    · have hb : i.2≠k.2 := fun he => hik (Prod.ext hs he)
      let j := newestBit n ((branchStep_iff_newBit n).mp h)
      let x := armBase n t ht i.1 u
      let y := armBase n t ht k.1 v
      let s₁ := Function.update s j i.2
      let s₂ := Function.update s j k.2
      have hf : s₁ j≠s₂ j := by simpa [s₁,s₂] using hb
      change (u.val+v.val)*radius (n+1)≤
        routeDistance (pointRaw (pointAt x s₁)) (pointRaw (pointAt y s₂))
      rw [← routeDistance_replace (normalized_route x s₁) (normalized_route y s₂)]
      apply routeDistance_lower
      intro a ha
      obtain ⟨w,hw,hd⟩ := ha.changedBit_two_sided j hf
      have h₁ := armBase_distance_other_wormhole n h t ht i.1 u hw
      have h₂ := armBase_distance_other_wormhole n h t ht k.1 v hw
      have hh : |x.val-w.val|+|y.val-w.val|≤a := hd
      change u.val*radius (n+1)≤|x.val-w.val| at h₁
      change v.val*radius (n+1)≤|y.val-w.val| at h₂
      rw [add_mul]
      exact (add_le_add h₁ h₂).trans hh
    · have hd := baseCoordinate_dist_le (squareArm n h t ht s i u) (squareArm n h t ht s k v)
      change |(armBase n t ht i.1 u).val-(armBase n t ht k.1 v).val|≤_ at hd
      rwa [armBase_opposite_side n t ht hs u v] at hd

#print axioms Route.changedBit_two_sided
#print axioms squareArm_dist_center
#print axioms squareArm_dist

end
end SparseBranching
