import NT.MetricGeometry.SparseBranches.TowerGeometry

open Set Filter MeasureTheory
open scoped Topology
namespace SparseBranching
noncomputable section

def horizontalSheet (b : BitStream) (x : RealPosition) : TowerLimit := streamPoint (x,b)

theorem horizontalSheet_isometry (b : BitStream) : Isometry (horizontalSheet b) := by
  apply Isometry.of_dist_eq
  intro x y
  have hproj (n : ℕ) : dist (project n (horizontalSheet b x)) (project n (horizontalSheet b y)) =
      dist x y := (pointAt_isometry (finiteBits n b)).dist_eq x y
  refine le_antisymm ?_ ?_
  · have h : Tendsto (fun n => dist x y+distortionBudget n) atTop (𝓝 (dist x y)) := by
      simpa only [add_zero] using tendsto_const_nhds.add distortionBudget_tendsto_zero
    apply ge_of_tendsto' h
    intro n
    have hb := project_dist_error n (horizontalSheet b x) (horizontalSheet b y)
    rwa [hproj] at hb
  · rw [← hproj 0]
    exact project_dist_le 0 _ _

theorem horizontalSheet_base (b : BitStream) (x : RealPosition) :
    limitBase (horizontalSheet b x)=x.val := rfl

lemma finiteBits_surjective (n : ℕ) : Function.Surjective (finiteBits n) := by
  intro s
  let b : BitStream := fun k => if hk : k<n.sqrt then s ⟨k,hk⟩ else false
  refine ⟨b,?_⟩
  funext j
  simp [finiteBits,b,j.isLt]

/-- Every point of the inverse limit lies on a full horizontal
unit interval. All finite projections are covered by the product;
compactness and the uniform tail approximation cover the limit. -/
theorem streamPoint_surjective : Function.Surjective streamPoint := by
  intro p
  have hc : IsClosed (range streamPoint) := (isCompact_range streamPoint_continuous).isClosed
  have hp : p∈closure (range streamPoint) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n,hn⟩ := (distortionBudget_tendsto_zero.eventually (gt_mem_nhds hε)).exists
    let q := project n p
    obtain ⟨b,hb⟩ := finiteBits_surjective n (pointRaw q).2
    let a := streamPoint ((pointRaw q).1,b)
    have ha : project n a=q := by
      rw [project_streamPoint]
      change pointAt (pointRaw q).1 (finiteBits n b)=q
      rw [hb,pointAt_pointRaw]
    refine ⟨a,mem_range_self _,?_⟩
    have hd := project_dist_error n p a
    rw [ha,dist_self,zero_add] at hd
    exact hd.trans_lt hn
  simpa [hc.closure_eq] using hp

def birthLevel (j : ℕ) : ℕ := (j+1)^2

lemma birthLevel_pos (j : ℕ) : 0<birthLevel j := by unfold birthLevel; positivity

def birthBit (j : ℕ) : BranchBit (birthLevel j) :=
  ⟨j,Nat.le_sqrt'.mpr le_rfl⟩

def bitWormholes (j : ℕ) : Set RealPosition := wormholeSet (birthLevel j) (birthBit j)

theorem bitWormholes_stable (j : ℕ) {n : ℕ} (h : birthLevel j≤n) :
    wormholeSet n ⟨j,Nat.le_sqrt'.mpr h⟩=bitWormholes j := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have he : (⟨j,Nat.le_sqrt'.mpr (Nat.le.step h)⟩ : BranchBit (n+1))=
        oldBit n ⟨j,Nat.le_sqrt'.mpr h⟩ := Fin.ext rfl
    rw [he,wormholeSet_old,ih]

theorem nearby_bitWormhole (j : ℕ) (x : RealPosition) :
    ∃ w∈bitWormholes j, |x.val-w.val|≤radius (birthLevel j) := by
  let n := birthLevel j-1
  have he : n+1=birthLevel j := by
    unfold n
    have hp := birthLevel_pos j
    omega
  have hstep : IsBranchStep n := ⟨j+1,by omega,he.symm⟩
  have hcount := (branchStep_iff_newBit n).mp hstep
  have hsqrt : (n+1).sqrt=j+1 := by rw [he,birthLevel,Nat.sqrt_eq']
  have hn : n.sqrt=j := by omega
  have hj : (newestBit n hcount).val=j := hn
  have hLe : birthLevel j≤n+1 := he.ge
  have hi : newestBit n hcount=(⟨j,Nat.le_sqrt'.mpr hLe⟩ : BranchBit (n+1)) := Fin.ext hj
  obtain ⟨w,hw,hd⟩ := nearby_newest_wormhole n hstep x
  rw [hi,bitWormholes_stable j hLe] at hw
  exact ⟨w,hw,he ▸ hd⟩

/-- Changing exactly one infinite sheet bit at one of its prescribed
gluing locations does not change the actual point of the limit. -/
theorem horizontalSheet_switch (b : BitStream) (j : ℕ) (c : Bool)
    (w : RealPosition) (hw : w∈bitWormholes j) :
    horizontalSheet (Function.update b j c) w=horizontalSheet b w := by
  change ofThread (streamThread (w,Function.update b j c))=ofThread (streamThread (w,b))
  apply congrArg ofThread
  apply Subtype.ext
  funext n
  change pointAt w (finiteBits n (Function.update b j c))=pointAt w (finiteBits n b)
  apply pointAt_switch_eq
  intro a ha
  have hne : a.val≠j := by
    intro he
    have hL : birthLevel j≤n := Nat.le_sqrt'.mp (he ▸ a.isLt)
    have ea : a=(⟨j,Nat.le_sqrt'.mpr hL⟩ : BranchBit n) := Fin.ext he
    apply ha
    rw [ea,bitWormholes_stable j hL]
    exact hw
  exact Function.update_of_ne hne _ _

/-- The two horizontal legs of a single bit replacement have equal
length, and the intervening sheet switch is free. -/
theorem horizontalSheet_oneBit_dist_le (b : BitStream) (j : ℕ) (c : Bool) (x : RealPosition) :
    dist (horizontalSheet b x) (horizontalSheet (Function.update b j c) x)≤
      2*radius (birthLevel j) := by
  obtain ⟨w,hw,hd⟩ := nearby_bitWormhole j x
  have ht := dist_triangle (horizontalSheet b x) (horizontalSheet b w)
    (horizontalSheet (Function.update b j c) x)
  rw [(horizontalSheet_isometry b).dist_eq,
    ← horizontalSheet_switch b j c w hw,(horizontalSheet_isometry _).dist_eq,dist_comm w x] at ht
  change dist x w≤radius (birthLevel j) at hd
  exact ht.trans (by linarith only [hd])

#print axioms streamPoint_surjective
#print axioms horizontalSheet_isometry
#print axioms horizontalSheet_switch
#print axioms horizontalSheet_oneBit_dist_le

end
end SparseBranching
