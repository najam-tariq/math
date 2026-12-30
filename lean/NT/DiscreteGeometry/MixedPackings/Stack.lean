import NT.DiscreteGeometry.MixedPackings.Covering
import NT.DiscreteGeometry.MixedPackings.Gaps

open Set Finset Real

namespace TSStack
noncomputable section

/-- Integrate increments on the integer line, with the designated
origin at index zero. The negative half uses the same adjacent gaps. -/
def twoSidedSum {G : Type*} [AddCommGroup G] (f : ℤ → G) : ℤ → G
  | .ofNat n => ∑ j ∈ Finset.range n, f (.ofNat j)
  | .negSucc n => -(∑ j ∈ Finset.range (n+1), f (.negSucc j))

theorem twoSidedSum_zero {G : Type*} [AddCommGroup G] (f : ℤ → G) :
    twoSidedSum f 0 = 0 := by simp [twoSidedSum]

theorem twoSidedSum_succ {G : Type*} [AddCommGroup G] (f : ℤ → G) (i : ℤ) :
    twoSidedSum f (i+1) = twoSidedSum f i+f i := by
  cases i with
  | ofNat n =>
    change (∑ j ∈ Finset.range (n+1), f (.ofNat j)) =
      (∑ j ∈ Finset.range n, f (.ofNat j))+f (.ofNat n)
    rw [Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change twoSidedSum f 0 = -(∑ j ∈ Finset.range 1,f (.negSucc j))+f (.negSucc 0)
      simp [twoSidedSum_zero]
    | succ n =>
      have h : Int.negSucc (n+1)+1 = Int.negSucc n := by omega
      rw [h]
      change -(∑ j ∈ Finset.range (n+1), f (.negSucc j)) =
        -(∑ j ∈ Finset.range (n+1+1),f (.negSucc j))+f (.negSucc (n+1))
      rw [Finset.sum_range_succ (fun j => f (Int.negSucc j)) (n+1)]
      abel

structure Stacking where
  mark : ℤ → Gap
  horizontalOrigin : R3
  verticalOrigin : ℝ

abbrev Index := ℤ × {z : Z3 // D3 z}
abbrev Point := R3 × ℝ

def distSq (p q : Point) : ℝ := sqr (q.1-p.1)+(q.2-p.2)^2

theorem distSq_symm (p q : Point) : distSq p q=distSq q p := by
  unfold distSq
  rw [sqr_sub_comm q.1 p.1]
  ring

namespace Stacking

variable (S : Stacking)

def horizontal (i : ℤ) : R3 := S.horizontalOrigin + twoSidedSum (fun j => (S.mark j).shift) i
def vertical (i : ℤ) : ℝ := S.verticalOrigin + twoSidedSum (fun j => (S.mark j).height) i

def center (p : Index) : Point := (S.horizontal p.1+asReal p.2,S.vertical p.1)

theorem horizontal_succ (i : ℤ) : S.horizontal (i+1)=S.horizontal i+(S.mark i).shift := by
  simp only [horizontal,twoSidedSum_succ,add_assoc]

theorem vertical_succ (i : ℤ) : S.vertical (i+1)=S.vertical i+(S.mark i).height := by
  simp only [vertical,twoSidedSum_succ,add_assoc]

theorem vertical_strictMono : StrictMono S.vertical := by
  apply strictMono_int_of_lt_succ
  intro i
  rw [S.vertical_succ]
  have h := (S.mark i).height_bounds.1
  linarith only [h]

theorem vertical_lag_mono : Monotone (fun i : ℤ => S.vertical i-(i:ℝ)) := by
  apply monotone_int_of_le_succ
  intro i
  simp only [S.vertical_succ,Int.cast_add,Int.cast_one]
  have h := (S.mark i).height_bounds.1
  linarith only [h]

theorem height_bracket (y : ℝ) :
    ∃ i : ℤ, S.vertical i ≤ y ∧ y < S.vertical (i+1) := by
  let k := min 0 ⌊y-S.vertical 0⌋
  let j := max 0 ⌈y-S.vertical 0⌉
  have hk₀ : k ≤ 0 := min_le_left _ _
  have hj₀ : 0 ≤ j := le_max_left _ _
  have hk : S.vertical k ≤ y := by
    have h := S.vertical_lag_mono hk₀
    change S.vertical k-(k:ℝ) ≤ S.vertical 0-(0:ℤ) at h
    have h' : (k:ℝ) ≤ (⌊y-S.vertical 0⌋:ℤ) := by exact_mod_cast (min_le_right (0:ℤ) _)
    have he := Int.floor_le (y-S.vertical 0)
    norm_num at h
    linarith only [h,h',he]
  have hj : y ≤ S.vertical j := by
    have h := S.vertical_lag_mono hj₀
    change S.vertical 0-(0:ℤ) ≤ S.vertical j-(j:ℝ) at h
    have h' : (⌈y-S.vertical 0⌉:ℤ) ≤ (j:ℝ) := by exact_mod_cast (le_max_right (0:ℤ) _)
    have he := Int.le_ceil (y-S.vertical 0)
    norm_num at h
    linarith only [h,h',he]
  have hb (i : ℤ) (hi : S.vertical i≤y) : i≤j :=
    le_of_not_gt fun h => (not_lt_of_ge (hi.trans hj)) (S.vertical_strictMono h)
  obtain ⟨i,hi,hm⟩ := Int.exists_greatest_of_bdd (P := fun i => S.vertical i≤y)
    (⟨j,hb⟩) ⟨k,hk⟩
  exact ⟨i,hi,lt_of_not_ge fun hh => by have hc := hm _ hh; omega⟩

theorem nearest_height (y : ℝ) : ∃ i : ℤ, |y-S.vertical i| ≤ sqrt 5/4 := by
  obtain ⟨i,h₀,h₁⟩ := S.height_bracket y
  have hd : S.vertical (i+1)-S.vertical i ≤ sqrt 5/2 := by
    rw [S.vertical_succ,add_sub_cancel_left]
    exact (S.mark i).height_bounds.2
  by_cases h : y-S.vertical i ≤ sqrt 5/4
  · exact ⟨i,by rwa [abs_of_nonneg (sub_nonneg.mpr h₀)]⟩
  · refine ⟨i+1,?_⟩
    rw [abs_of_neg (sub_neg.mpr h₁)]
    linarith only [hd,lt_of_not_ge h]

theorem same_layer_distance {i : ℤ} (u v : {z : Z3 // D3 z}) :
    distSq (S.center (i,u)) (S.center (i,v)) = (sqz (v.1-u.1):ℝ) := by
  rw [← sqr_cast]
  change sqr (S.horizontal i+asReal v.1-(S.horizontal i+asReal u.1))+
    (S.vertical i-S.vertical i)^2 = sqr (asReal (v.1-u.1))
  rw [sub_self,zero_pow (by decide : 2≠0),add_zero]
  congr 1
  funext j
  simp [asReal,Pi.add_apply,Pi.sub_apply]

theorem adjacent_layer_distance (i : ℤ) (u v : {z : Z3 // D3 z}) :
    distSq (S.center (i,u)) (S.center (i+1,v)) =
      sqr ((S.mark i).horizontalOffset (v.1-u.1))+(S.mark i).height^2 := by
  change sqr (S.horizontal (i+1)+asReal v.1-(S.horizontal i+asReal u.1))+
    (S.vertical (i+1)-S.vertical i)^2 = _
  rw [S.vertical_succ,add_sub_cancel_left,S.horizontal_succ]
  congr 2
  funext j
  simp only [Gap.horizontalOffset,asReal,Pi.add_apply,Pi.sub_apply,Int.cast_sub]
  ring

theorem far_layer_distance {p q : Index} (h : p.1+2 ≤ q.1) :
    2 < distSq (S.center p) (S.center q) := by
  have hh : S.vertical (p.1+2) ≤ S.vertical q.1 := S.vertical_strictMono.monotone h
  have h₂ : S.vertical (p.1+2)-S.vertical p.1 = (S.mark p.1).height+(S.mark (p.1+1)).height := by
    rw [show p.1+2=(p.1+1)+1 by ring,S.vertical_succ,S.vertical_succ]
    ring
  have h₃ : 2 ≤ S.vertical q.1-S.vertical p.1 := by
    linarith only [hh,h₂,(S.mark p.1).height_bounds.1,(S.mark (p.1+1)).height_bounds.1]
  have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₃ 2
  have h₅ := sqr_nonneg ((S.center q).1-(S.center p).1)
  change 2 < sqr ((S.center q).1-(S.center p).1)+(S.vertical q.1-S.vertical p.1)^2
  linarith only [h₄,h₅]

theorem packing_lower (p q : Index) (hne : p≠q) :
    2 ≤ distSq (S.center p) (S.center q) := by
  rcases lt_trichotomy p.1 q.1 with hl|he|hr
  · by_cases hp : q.1=p.1+1
    · have h := (S.mark p.1).adjacent_distance (q.2.1-p.2.1) (D3_sub q.2.2 p.2.2)
      obtain ⟨i,u⟩ := p
      obtain ⟨j,v⟩ := q
      simp only at hp
      subst j
      rw [S.adjacent_layer_distance]
      exact h.1
    · exact (S.far_layer_distance (by omega : p.1+2≤q.1)).le
  · obtain ⟨i,u⟩ := p
    obtain ⟨j,v⟩ := q
    simp only at he
    subst j
    rw [S.same_layer_distance]
    have hd : v.1-u.1≠0 := by
      intro h
      exact hne (Prod.ext rfl (Subtype.ext ((sub_eq_zero.mp h).symm)))
    exact_mod_cast D3_minSq (D3_sub v.2 u.2) hd
  · rw [distSq_symm]
    by_cases hp : p.1=q.1+1
    · have h := (S.mark q.1).adjacent_distance (p.2.1-q.2.1) (D3_sub p.2.2 q.2.2)
      obtain ⟨i,u⟩ := p
      obtain ⟨j,v⟩ := q
      simp only at hp
      subst i
      rw [S.adjacent_layer_distance]
      exact h.1
    · exact (S.far_layer_distance (by omega : q.1+2≤p.1)).le

theorem strict_saturation (p : Point) : ∃ q : Index, distSq p (S.center q) ≤ 21/16 := by
  obtain ⟨i,hi⟩ := S.nearest_height p.2
  obtain ⟨z,hz,hcover⟩ := D3_cover (p.1-S.horizontal i)
  refine ⟨(i,⟨z,hz⟩),?_⟩
  have he : S.horizontal i+asReal z-p.1 = -((p.1-S.horizontal i)-asReal z) := by abel
  have h₁ : sqr (S.horizontal i+asReal z-p.1) ≤ 1 := by
    rw [he]
    simpa only [sqr,Pi.neg_apply,neg_sq] using hcover
  have h₂ : (S.vertical i-p.2)^2 ≤ (5:ℝ)/16 := by
    rw [show (S.vertical i-p.2)^2 = (p.2-S.vertical i)^2 by ring]
    have hh := sq_le_sq_of_abs_le (show 0 ≤ sqrt 5/4 by positivity) hi
    rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at hh
    norm_num at hh ⊢
    exact hh
  change sqr (S.horizontal i+asReal z-p.1)+(S.vertical i-p.2)^2 ≤ _
  linarith only [h₁,h₂]

end Stacking

#print axioms Stacking.packing_lower
#print axioms Stacking.strict_saturation

end
end TSStack
