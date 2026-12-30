import NT.MetricGeometry.SparseBranches.LimitMidpoints

open Set Filter
open scoped Topology
namespace SparseBranching
noncomputable section

namespace DyadicGeodesic

variable {X : Type*} [MetricSpace X]

abbrev Midpoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ p q : X, ∃ z : X, dist p z=dist p q/2 ∧ dist z q=dist p q/2

def mid (M : Midpoints X) (p q : X) : X := Classical.choose (M p q)

lemma dist_left_mid (M : Midpoints X) (p q : X) : dist p (mid M p q)=dist p q/2 :=
  (Classical.choose_spec (M p q)).1

lemma dist_mid_right (M : Midpoints X) (p q : X) : dist (mid M p q) q=dist p q/2 :=
  (Classical.choose_spec (M p q)).2

def leftParam (t : RealPosition) (ht : t.val≤1/2) : RealPosition :=
  ⟨2*t.val,⟨by linarith [t.property.1],by linarith⟩⟩

def rightParam (t : RealPosition) (ht : ¬t.val≤1/2) : RealPosition :=
  ⟨2*t.val-1,⟨by linarith [lt_of_not_ge ht],by linarith [t.property.2]⟩⟩

def sample (M : Midpoints X) : ℕ → X → X → RealPosition → X
  | 0,p,_,_ => p
  | n+1,p,q,t =>
    if ht : t.val≤1/2 then sample M n p (mid M p q) (leftParam t ht)
    else sample M n (mid M p q) q (rightParam t ht)

lemma radius_succ_half (n : ℕ) : radius (n+1)=radius n/2 := by
  rw [radius_add]
  norm_num [radius]
  ring

lemma radius_vanishes : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem sample_end_bounds (M : Midpoints X) (n : ℕ) (p q : X) (t : RealPosition) :
    dist p (sample M n p q t)≤dist p q*t.val ∧
      dist (sample M n p q t) q≤dist p q*(1-t.val+radius n) := by
  induction n generalizing p q t with
  | zero =>
    change dist p p≤dist p q*t.val ∧ dist p q≤dist p q*(1-t.val+radius 0)
    constructor
    · rw [dist_self]
      exact mul_nonneg dist_nonneg t.property.1
    · have he : radius 0=1 := by norm_num [radius]
      rw [he]
      have hb : (1:ℝ)≤1-t.val+1 := by linarith [t.property.2]
      exact le_mul_of_one_le_right dist_nonneg hb
  | succ n ih =>
    by_cases ht : t.val≤1/2
    · rw [sample,dif_pos ht,radius_succ_half]
      obtain ⟨hl,hr⟩ := ih p (mid M p q) (leftParam t ht)
      rw [dist_left_mid] at hl hr
      change dist p (sample M n p (mid M p q) (leftParam t ht))≤dist p q/2*(2*t.val) at hl
      change dist (sample M n p (mid M p q) (leftParam t ht)) (mid M p q)≤
        dist p q/2*(1-2*t.val+radius n) at hr
      have hh := dist_triangle (sample M n p (mid M p q) (leftParam t ht)) (mid M p q) q
      rw [dist_mid_right] at hh
      constructor <;> nlinarith only [hl,hr,hh]
    · rw [sample,dif_neg ht,radius_succ_half]
      obtain ⟨hl,hr⟩ := ih (mid M p q) q (rightParam t ht)
      rw [dist_mid_right] at hl hr
      change dist (mid M p q) (sample M n (mid M p q) q (rightParam t ht))≤
        dist p q/2*(2*t.val-1) at hl
      change dist (sample M n (mid M p q) q (rightParam t ht)) q≤
        dist p q/2*(1-(2*t.val-1)+radius n) at hr
      have hh := dist_triangle p (mid M p q) (sample M n (mid M p q) q (rightParam t ht))
      rw [dist_left_mid] at hh
      constructor <;> nlinarith only [hl,hr,hh]

theorem sample_dist_ordered (M : Midpoints X) (n : ℕ) (p q : X)
    (s t : RealPosition) (hst : s.val≤t.val) :
    dist (sample M n p q s) (sample M n p q t)≤dist p q*(t.val-s.val+radius n) := by
  induction n generalizing p q s t with
  | zero =>
    change dist p p≤dist p q*(t.val-s.val+radius 0)
    rw [dist_self]
    exact mul_nonneg dist_nonneg (add_nonneg (sub_nonneg.mpr hst) (radius_pos _).le)
  | succ n ih =>
    by_cases hs : s.val≤1/2
    · by_cases ht : t.val≤1/2
      · rw [sample,dif_pos hs,sample,dif_pos ht,radius_succ_half]
        have hh := ih p (mid M p q) (leftParam s hs) (leftParam t ht)
          (show 2*s.val≤2*t.val by linarith only [hst])
        rw [dist_left_mid] at hh
        change dist (sample M n p (mid M p q) (leftParam s hs))
          (sample M n p (mid M p q) (leftParam t ht))≤dist p q/2*(2*t.val-2*s.val+radius n) at hh
        nlinarith only [hh]
      · rw [sample,dif_pos hs,sample,dif_neg ht,radius_succ_half]
        have ha := (sample_end_bounds M n p (mid M p q) (leftParam s hs)).2
        have hb := (sample_end_bounds M n (mid M p q) q (rightParam t ht)).1
        rw [dist_left_mid] at ha
        rw [dist_mid_right] at hb
        change dist (sample M n p (mid M p q) (leftParam s hs)) (mid M p q)≤
          dist p q/2*(1-2*s.val+radius n) at ha
        change dist (mid M p q) (sample M n (mid M p q) q (rightParam t ht))≤
          dist p q/2*(2*t.val-1) at hb
        have hh := dist_triangle (sample M n p (mid M p q) (leftParam s hs)) (mid M p q)
          (sample M n (mid M p q) q (rightParam t ht))
        nlinarith only [ha,hb,hh]
    · have ht : ¬ t.val≤1/2 := fun hh => hs (hst.trans hh)
      rw [sample,dif_neg hs,sample,dif_neg ht,radius_succ_half]
      have hh := ih (mid M p q) q (rightParam s hs) (rightParam t ht)
        (show 2*s.val-1≤2*t.val-1 by linarith only [hst])
      rw [dist_mid_right] at hh
      change dist (sample M n (mid M p q) q (rightParam s hs))
        (sample M n (mid M p q) q (rightParam t ht))≤
          dist p q/2*((2*t.val-1)-(2*s.val-1)+radius n) at hh
      nlinarith only [hh]

theorem sample_refine_dist (M : Midpoints X) (n k : ℕ) (p q : X) (t : RealPosition) :
    dist (sample M n p q t) (sample M (n+k) p q t)≤dist p q*radius n := by
  induction n generalizing p q t with
  | zero =>
    simp only [Nat.zero_add,sample,radius,pow_zero,mul_one]
    exact (sample_end_bounds M k p q t).1.trans
      (mul_le_of_le_one_right dist_nonneg t.property.2)
  | succ n ih =>
    rw [radius_succ_half,show n+1+k=n+k+1 by omega]
    by_cases ht : t.val≤1/2
    · rw [sample,dif_pos ht,sample,dif_pos ht]
      have hh := ih p (mid M p q) (leftParam t ht)
      rw [dist_left_mid] at hh
      nlinarith only [hh]
    · rw [sample,dif_neg ht,sample,dif_neg ht]
      have hh := ih (mid M p q) q (rightParam t ht)
      rw [dist_mid_right] at hh
      nlinarith only [hh]

theorem sample_cauchy (M : Midpoints X) (p q : X) (t : RealPosition) :
    CauchySeq (fun n => sample M n p q t) := by
  apply cauchySeq_of_le_tendsto_0' (fun n => dist p q*radius n)
  · intro n m h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact sample_refine_dist M n k p q t
  · simpa only [mul_zero] using (tendsto_const_nhds (x:=dist p q)).mul radius_vanishes

def path [CompleteSpace X] (M : Midpoints X) (p q : X) (t : RealPosition) : X :=
  Classical.choose (cauchySeq_tendsto_of_complete (sample_cauchy M p q t))

theorem tendsto_path [CompleteSpace X] (M : Midpoints X) (p q : X) (t : RealPosition) :
    Tendsto (fun n => sample M n p q t) atTop (𝓝 (path M p q t)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (sample_cauchy M p q t))

theorem path_end_bounds [CompleteSpace X] (M : Midpoints X) (p q : X) (t : RealPosition) :
    dist p (path M p q t)≤dist p q*t.val ∧
      dist (path M p q t) q≤dist p q*(1-t.val) := by
  constructor
  · exact le_of_tendsto' (tendsto_const_nhds.dist (tendsto_path M p q t))
      (fun n => (sample_end_bounds M n p q t).1)
  · have ht : Tendsto (fun n => dist p q*(1-t.val+radius n)) atTop (𝓝 (dist p q*(1-t.val))) := by
      simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add radius_vanishes)
    exact le_of_tendsto_of_tendsto' ((tendsto_path M p q t).dist tendsto_const_nhds) ht
      (fun n => (sample_end_bounds M n p q t).2)

theorem path_dist_ordered [CompleteSpace X] (M : Midpoints X) (p q : X)
    (s t : RealPosition) (hst : s.val≤t.val) :
    dist (path M p q s) (path M p q t)=dist p q*(t.val-s.val) := by
  apply le_antisymm
  · have ht : Tendsto (fun n => dist p q*(t.val-s.val+radius n)) atTop
        (𝓝 (dist p q*(t.val-s.val))) := by
      simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add radius_vanishes)
    exact le_of_tendsto_of_tendsto' ((tendsto_path M p q s).dist (tendsto_path M p q t)) ht
      (fun n => sample_dist_ordered M n p q s t hst)
  · have ha := (path_end_bounds M p q s).1
    have hb := (path_end_bounds M p q t).2
    have hh := dist_triangle4 p (path M p q s) (path M p q t) q
    nlinarith only [ha,hb,hh]

theorem path_dist [CompleteSpace X] (M : Midpoints X) (p q : X) (s t : RealPosition) :
    dist (path M p q s) (path M p q t)=dist p q*|s.val-t.val| := by
  rcases le_total s.val t.val with h|h
  · rw [path_dist_ordered M p q s t h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [dist_comm,path_dist_ordered M p q t s h,abs_of_nonneg (sub_nonneg.mpr h)]

theorem path_start [CompleteSpace X] (M : Midpoints X) (p q : X) :
    path M p q ⟨0,by norm_num⟩=p := by
  apply (dist_eq_zero.mp _).symm
  have h := (path_end_bounds M p q ⟨0,by norm_num⟩).1
  change dist p (path M p q ⟨0,by norm_num⟩)≤dist p q*0 at h
  rw [mul_zero] at h
  exact le_antisymm h dist_nonneg

theorem path_end [CompleteSpace X] (M : Midpoints X) (p q : X) :
    path M p q ⟨1,by norm_num⟩=q := by
  apply dist_eq_zero.mp
  have h := (path_end_bounds M p q ⟨1,by norm_num⟩).2
  change dist (path M p q ⟨1,by norm_num⟩) q≤dist p q*(1-1) at h
  rw [sub_self,mul_zero] at h
  exact le_antisymm h dist_nonneg

end DyadicGeodesic

/-- The limit satisfies the length hypothesis in a stronger form:
between any two points there is an exact constant-speed geodesic. -/
theorem towerLimit_geodesic (p q : TowerLimit) :
    ∃ g : RealPosition → TowerLimit,
      g ⟨0,by norm_num⟩=p ∧ g ⟨1,by norm_num⟩=q ∧
      ∀ s t : RealPosition, dist (g s) (g t)=dist p q*dist s t :=
  ⟨DyadicGeodesic.path towerLimit_midpoint p q,
    DyadicGeodesic.path_start towerLimit_midpoint p q,
    DyadicGeodesic.path_end towerLimit_midpoint p q,
    DyadicGeodesic.path_dist towerLimit_midpoint p q⟩

#print axioms towerLimit_geodesic

end
end SparseBranching
