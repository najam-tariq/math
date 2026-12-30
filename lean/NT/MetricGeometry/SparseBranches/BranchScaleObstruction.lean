import NT.MetricGeometry.SparseBranches.SquareStar

open Set Filter
open scoped Topology
namespace SparseBranching
noncomputable section

def armTipParameter : ArmParameter := ⟨1/2,by norm_num⟩

/-- Every point of the actual limit has a square-step half-star
nearby. All distances on the star are preserved by the lift. -/
theorem limitSquareHalfStar (n : ℕ) (h : IsBranchStep n) (p : TowerLimit) :
    ∃ (c : TowerLimit) (a : FourArms → ArmParameter → TowerLimit),
      dist p c≤radius (n+1)+distortionBudget (n+1) ∧
      (∀ i u, dist (a i u) c=u.val*radius (n+1)) ∧
      (∀ i j u v, dist (a i u) (a j v)=
        (if i=j then |u.val-v.val| else u.val+v.val)*radius (n+1)) := by
  let q := project (n+1) p
  let x := (pointRaw q).1
  let s := (pointRaw q).2
  obtain ⟨z,hz,hd⟩ := nearby_newest_wormhole n h x
  obtain ⟨t,ht,rfl⟩ := hz
  have hodd := (newestBit_midpoint_iff_odd n h t).mp ht
  let c₀ := pointAt (dyadicPoint t) s
  let c := levelSection (n+1) c₀
  let a (i : FourArms) (u : ArmParameter) :=
    levelSection (n+1) (squareArm n h t hodd s i u)
  refine ⟨c,a,?_,?_,?_⟩
  · have he : dist q c₀≤radius (n+1) := by
      have hm := (pointAt_isometry s).dist_eq x (dyadicPoint t)
      have heq : pointAt x s=q := pointAt_pointRaw q
      rw [← heq,show c₀=pointAt (dyadicPoint t) s from rfl,hm]
      exact hd
    have hb := project_dist_error (n+1) p c
    change dist p c≤dist (project (n+1) p) (project (n+1) (levelSection (n+1) c₀))+
      distortionBudget (n+1) at hb
    rw [project_levelSection] at hb
    exact hb.trans (add_le_add_left he _)
  · intro i u
    change dist (levelSection (n+1) _) (levelSection (n+1) _)=_
    rw [(levelSection_isometry _).dist_eq]
    exact squareArm_dist_center n h t hodd s i u
  · intro i j u v
    change dist (levelSection (n+1) _) (levelSection (n+1) _)=_
    rw [(levelSection_isometry _).dist_eq]
    exact squareArm_dist n h t hodd s i j u v

theorem limitSquareFourTips (n : ℕ) (h : IsBranchStep n) (p : TowerLimit) :
    ∃ (c : TowerLimit) (a : FourArms → TowerLimit),
      dist p c≤radius (n+1)+distortionBudget (n+1) ∧
      (∀ i, dist (a i) c=radius (n+1)/2) ∧
      (∀ i j, i≠j → dist (a i) (a j)=radius (n+1)) := by
  obtain ⟨c,a,hc,hcenter,hpair⟩ := limitSquareHalfStar n h p
  refine ⟨c,fun i => a i armTipParameter,hc,?_,?_⟩
  · intro i
    rw [hcenter]
    change (1/2:ℝ)*radius (n+1)=_
    ring
  · intro i j hij
    rw [hpair,if_neg hij]
    change ((1/2:ℝ)+1/2)*radius (n+1)=_
    ring

lemma real_points_too_separated (c r d : ℝ) (h : r<d) (f : FourArms → ℝ)
    (hc : ∀ i, dist (f i) c ≤ r)
    (hd : ∀ i j, i≠j → d≤dist (f i) (f j)) : False := by
  classical
  let b (i : FourArms) : Bool := decide (c≤f i)
  have hb : Function.Injective b := by
    intro i j hij
    by_contra! he
    have hs := hd i j he
    have hci := hc i
    have hcj := hc j
    rw [Real.dist_eq,abs_le] at hci hcj
    have heq : (c≤f i) ↔ (c≤f j) := by simpa [b,decide_eq_decide] using hij
    rcases le_total (f i) (f j) with hle|hge
    · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hle)] at hs
      by_cases hi : c≤f i
      · linarith only [hi,hcj.2,hs,h]
      · have hj := not_le.mp (mt heq.mpr hi)
        linarith only [hj,hci.1,hs,h]
    · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hge)] at hs
      by_cases hi : c≤f i
      · have hj := heq.mp hi
        linarith only [hj,hci.2,hs,h]
      · have hi' := not_le.mp hi
        linarith only [hi',hcj.1,hs,h]
  have hh := Fintype.card_le_of_injective b hb
  norm_num at hh

/-- No approximation of the radius-four rescaled ball by the real
line can have additive distance error at most 1/10. -/
theorem no_line_approximation_at_branch (n : ℕ) (h : IsBranchStep n) (p : TowerLimit) :
    ¬ ∃ f : TowerLimit → ℝ, ∀ x∈Metric.closedBall p (4*radius (n+1)),
      ∀ y∈Metric.closedBall p (4*radius (n+1)),
        |dist (f x) (f y)-dist x y/radius (n+1)|≤(1/10:ℝ) := by
  rintro ⟨f,hf⟩
  obtain ⟨c,a,hpc,hc,ha⟩ := limitSquareFourTips n h p
  have hr := radius_pos (n+1)
  have hb := distortionBudget_le (n+1)
  have hcmem : c∈Metric.closedBall p (4*radius (n+1)) := by
    change dist c p≤_
    rw [dist_comm]
    linarith only [hpc,hr,hb]
  have hamem (i : FourArms) : a i∈Metric.closedBall p (4*radius (n+1)) := by
    change dist (a i) p≤_
    have ht := dist_triangle (a i) c p
    rw [hc i,dist_comm c p] at ht
    linarith only [ht,hpc,hr,hb]
  apply real_points_too_separated (f c) (3/5) (9/10) (by norm_num) (f ∘ a)
  · intro i
    have hh := hf (a i) (hamem i) c hcmem
    rw [hc i,show radius (n+1)/2/radius (n+1)=1/2 by field_simp [hr.ne'],abs_le] at hh
    change dist (f (a i)) (f c)≤_
    linarith only [hh.2]
  · intro i j hij
    have hh := hf (a i) (hamem i) (a j) (hamem j)
    rw [ha i j hij,div_self hr.ne',abs_le] at hh
    change _≤dist (f (a i)) (f (a j))
    linarith only [hh.1]

#print axioms limitSquareHalfStar
#print axioms limitSquareFourTips
#print axioms no_line_approximation_at_branch

end
end SparseBranching
