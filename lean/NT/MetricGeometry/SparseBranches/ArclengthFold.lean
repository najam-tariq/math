import NT.MetricGeometry.SparseBranches.SheetPathMetric

open Set
namespace SparseBranching
noncomputable section

def rawFold (n : ℕ) (p : RawPoint (n+1)) : RawPoint n :=
  (p.1,restrictSheet n p.2)

def rawLift (n : ℕ) (b : Bool) (p : RawPoint n) : RawPoint (n+1) :=
  (p.1,fillSheet n p.2 b)

theorem rawFold_lift (n : ℕ) (b : Bool) (p : RawPoint n) :
    rawFold n (rawLift n b p)=p :=
  Prod.ext rfl (restrict_fillSheet n p.2 b)

theorem Route.fold {n : ℕ} {p q : RawPoint (n+1)} {a : ℝ} (h : Route (n+1) p q a) :
    Route n (rawFold n p) (rawFold n q) a := by
  induction h with
  | along x y s => exact .along x y (restrictSheet n s)
  | switch x s u h =>
    apply Route.switch
    intro j hj
    have he : x∉wormholeSet (n+1) (oldBit n j) := by rwa [wormholeSet_old]
    exact h _ he
  | join h g hi gi => exact .join hi gi

theorem Route.lift {n : ℕ} {p q : RawPoint n} {a : ℝ} (h : Route n p q a) (b : Bool) :
    Route (n+1) (rawLift n b p) (rawLift n b q) a := by
  induction h with
  | along x y s => exact .along x y (fillSheet n s b)
  | switch x s u h =>
    apply Route.switch
    intro i hi
    change fillSheet n s b i=fillSheet n u b i
    by_cases hb : i.val<n.sqrt
    · let j : BranchBit n := ⟨i.val,hb⟩
      have he : oldBit n j=i := Fin.ext rfl
      have hj : x∉wormholeSet n j := by
        rw [← wormholeSet_old n j,he]
        exact hi
      simp only [fillSheet,dif_pos hb]
      exact h j hj
    · simp [fillSheet,hb]
  | join h g hi gi => exact .join hi gi

theorem rawFold_distance_le (n : ℕ) (p q : RawPoint (n+1)) :
    routeDistance (rawFold n p) (rawFold n q)≤routeDistance p q :=
  routeDistance_lower fun _ h => routeDistance_le h.fold

theorem rawLift_distance_eq (n : ℕ) (b : Bool) (p q : RawPoint n) :
    routeDistance (rawLift n b p) (rawLift n b q)=routeDistance p q := by
  apply le_antisymm
  · exact routeDistance_lower fun _ h => routeDistance_le (h.lift b)
  · have h := rawFold_distance_le n (rawLift n b p) (rawLift n b q)
    rwa [rawFold_lift,rawFold_lift] at h

/-- The exact per-step bound is zero at a subdivision-only step,
and twice the refined edge length at a branching step. -/
def fiberBudget (n : ℕ) : ℝ := by
  classical
  exact if IsBranchStep n then 2*radius (n+1) else 0

theorem rawFold_fiber_le (n : ℕ) (p q : RawPoint (n+1)) (he : rawFold n p=rawFold n q) :
    routeDistance p q≤fiberBudget n := by
  classical
  rcases p with ⟨x,s⟩
  rcases q with ⟨y,u⟩
  have hxy : x=y := congrArg Prod.fst he
  have hs : restrictSheet n s=restrictSheet n u := congrArg Prod.snd he
  subst y
  by_cases hb : IsBranchStep n
  · rw [fiberBudget,if_pos hb]
    let hm := (branchStep_iff_newBit n).mp hb
    obtain ⟨z,hz,hclose⟩ := nearby_newest_wormhole n hb x
    have hw : ∀ j : BranchBit (n+1), z∉wormholeSet (n+1) j → s j=u j := by
      intro j hj
      by_cases hle : j.val<n.sqrt
      · let i : BranchBit n := ⟨j.val,hle⟩
        have hi : oldBit n i=j := Fin.ext rfl
        exact hi ▸ congrFun hs i
      · have hval : j.val=n.sqrt := by have hj := j.isLt; omega
        have hEq : j=newestBit n hm := Fin.ext hval
        exact (hj (hEq.symm ▸ hz)).elim
    have hr := (Route.along x z s).join ((Route.switch z s u hw).join (Route.along z x u))
    refine (routeDistance_le hr).trans ?_
    rw [zero_add,abs_sub_comm z.val x.val]
    linarith only [hclose]
  · rw [fiberBudget,if_neg hb]
    have hm := noBranchStep_sameBits n hb
    have he : s=u := by
      rw [← fillSheet_eq_of_sameBits n hm s,← fillSheet_eq_of_sameBits n hm u,hs]
    subst u
    rw [routeDistance_refl]

theorem rawFold_distortion (n : ℕ) (p q : RawPoint (n+1)) :
    routeDistance p q≤routeDistance (rawFold n p) (rawFold n q)+fiberBudget n := by
  classical
  obtain ⟨b,hb⟩ : ∃ b,rawLift n b (rawFold n p)=p := by
    by_cases h : IsBranchStep n
    · let hs := (branchStep_iff_newBit n).mp h
      exact ⟨p.2 (newestBit n hs),Prod.ext rfl (fillSheet_eq_of_newBit n hs p.2)⟩
    · exact ⟨false,Prod.ext rfl (fillSheet_eq_of_sameBits n (noBranchStep_sameBits n h) p.2)⟩
  let q' := rawLift n b (rawFold n q)
  have h₁ : routeDistance p q'=routeDistance (rawFold n p) (rawFold n q) := by
    calc
      _ = routeDistance (rawLift n b (rawFold n p)) q' :=
        congrArg (fun t => routeDistance t q') hb.symm
      _ = _ := rawLift_distance_eq n b _ _
  have h₂ : routeDistance q' q≤fiberBudget n :=
    rawFold_fiber_le n _ _ (rawFold_lift n b _)
  exact (routeDistance_triangle p q' q).trans (add_le_add h₁.le h₂)

theorem restrict_realNormalize (n : ℕ) (x : RealPosition) (s : Sheet (n+1)) :
    restrictSheet n (realNormalize x s)=realNormalize x (restrictSheet n s) := by
  funext j
  simp only [restrictSheet,Function.comp_apply,realNormalize]
  by_cases h : x∈wormholeSet n j
  · have h' : x∈wormholeSet (n+1) (oldBit n j) := by rwa [wormholeSet_old]
    simp [h,h']
  · have h' : x∉wormholeSet (n+1) (oldBit n j) := by rwa [wormholeSet_old]
    simp [h,h']

/-- The genuine fold on the two arclength realizations. -/
def arclengthFold (n : ℕ) (p : Point (n+1)) : Point n :=
  pointAt (pointRaw p).1 (restrictSheet n (pointRaw p).2)

theorem arclengthFold_pointAt (n : ℕ) (x : RealPosition) (s : Sheet (n+1)) :
    arclengthFold n (pointAt x s)=pointAt x (restrictSheet n s) := by
  apply pointRaw_injective n
  apply Prod.ext
  · rfl
  · change realNormalize x (restrictSheet n (realNormalize x s))=_
    rw [restrict_realNormalize,realNormalize_idem]
    rfl

def arclengthSection (n : ℕ) (p : Point n) : Point (n+1) :=
  pointAt (pointRaw p).1 (fillSheet n (pointRaw p).2 false)

theorem arclengthFold_section (n : ℕ) (p : Point n) :
    arclengthFold n (arclengthSection n p)=p := by
  unfold arclengthSection
  rw [arclengthFold_pointAt,restrict_fillSheet]
  apply pointRaw_injective n
  exact Prod.ext rfl (pointRaw_normalized p)

theorem arclengthFold_surjective (n : ℕ) : Function.Surjective (arclengthFold n) :=
  fun p => ⟨arclengthSection n p,arclengthFold_section n p⟩

theorem arclengthFold_dist_eq (n : ℕ) (p q : Point (n+1)) :
    dist (arclengthFold n p) (arclengthFold n q) =
      routeDistance (rawFold n (pointRaw p)) (rawFold n (pointRaw q)) := by
  exact (routeDistance_replace (normalized_route _ _) (normalized_route _ _)).symm

theorem arclengthFold_dist_le (n : ℕ) (p q : Point (n+1)) :
    dist (arclengthFold n p) (arclengthFold n q)≤dist p q := by
  rw [arclengthFold_dist_eq]
  exact rawFold_distance_le n _ _

theorem arclengthFold_distortion (n : ℕ) (p q : Point (n+1)) :
    dist p q≤dist (arclengthFold n p) (arclengthFold n q)+fiberBudget n := by
  rw [arclengthFold_dist_eq]
  exact rawFold_distortion n _ _

theorem arclengthFold_fiber_le (n : ℕ) {p q : Point (n+1)}
    (h : arclengthFold n p=arclengthFold n q) :
    dist p q≤fiberBudget n := by
  have hh := arclengthFold_distortion n p q
  rwa [h,dist_self,zero_add] at hh

theorem arclengthSection_isometry (n : ℕ) : Isometry (arclengthSection n) := by
  apply Isometry.of_dist_eq
  intro p q
  change routeDistance (pointRaw (arclengthSection n p)) (pointRaw (arclengthSection n q))=
    routeDistance (pointRaw p) (pointRaw q)
  unfold arclengthSection
  rw [← routeDistance_replace (normalized_route _ _) (normalized_route _ _)]
  exact rawLift_distance_eq n false _ _

#print axioms arclengthFold_distortion
#print axioms arclengthFold_fiber_le
#print axioms arclengthSection_isometry

end
end SparseBranching
