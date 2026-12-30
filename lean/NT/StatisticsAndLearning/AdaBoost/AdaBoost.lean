import NT.StatisticsAndLearning.AdaBoost.LocalOrbit

open Finset Real Filter
open scoped BigOperators Topology Function Int

namespace Breiman

abbrev Training := Item × Item

inductive Input where
  | train : Training → Input
  | test : Input

/-- Row/column, active mask label, and the fixed prediction at the test point. -/
abbrev Learner := Bool × (Label × Bool)

def trainTruth (x : Training) : Bool := x.1.val = 0

def selectedItem (side : Bool) (x : Training) : Item := if side then x.2 else x.1

def predicts (h : Learner) : Input → Bool
  | .train x => if localMask h.2.1 (selectedItem h.1 x) then !trainTruth x else trainTruth x
  | .test => h.2.2

/-- Using predicts h itself as a binary feature gives a one-split tree whose
two leaf labels are the two feature values. -/
theorem training_error_mask (h : Learner) (x : Training) :
    (predicts h (.train x) != trainTruth x) = localMask h.2.1 (selectedItem h.1 x) := by
  cases hmask : localMask h.2.1 (selectedItem h.1 x) <;>
    cases hx : trainTruth x <;> simp [predicts,hmask,hx]

noncomputable def joint (k l : ℕ) (x : Training) : ℝ :=
  localWeights k x.1 * localWeights l x.2

noncomputable def initial : Training → ℝ := fun _ => 1/64

theorem joint_initial : joint 0 0 = initial := by
  funext x
  norm_num [joint,initial,local_initial]

theorem joint_pos (k l : ℕ) (x : Training) : 0 < joint k l x :=
  mul_pos (local_pos _ _) (local_pos _ _)

theorem joint_sum (k l : ℕ) : ∑ x : Training, joint k l x = 1 := by
  unfold joint
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,local_sum,mul_one]
  exact local_sum k

noncomputable def marginal (w : Training → ℝ) (side : Bool) (i : Item) : ℝ :=
  if side then ∑ j : Item, w (j,i) else ∑ j : Item, w (i,j)

noncomputable def marginalSpectator (w : Training → ℝ) (side : Bool) : ℝ :=
  marginal w side 7

theorem marginal_joint (k l : ℕ) (side : Bool) (i : Item) :
    marginal (joint k l) side i = localWeights (if side then l else k) i := by
  cases side
  · simp only [marginal,Bool.false_eq_true,if_false,joint,← Finset.mul_sum,local_sum,mul_one]
  · simp only [marginal,if_true,joint,← Finset.sum_mul,local_sum,one_mul]

theorem spectator_joint (k l : ℕ) (side : Bool) :
    marginalSpectator (joint k l) side = spectator (if side then l else k) := by
  rw [marginalSpectator,marginal_joint]
  norm_num [localWeights,group,groupSize,windowMass]

noncomputable def maskError (w : Training → ℝ) (side : Bool) (g : Label) : ℝ :=
  ∑ x : Training, if localMask g (selectedItem side x) then w x else 0

noncomputable def weightedError (w : Training → ℝ) (h : Learner) : ℝ :=
  ∑ x : Training, if predicts h (.train x) != trainTruth x then w x else 0

theorem weightedError_eq (w : Training → ℝ) (h : Learner) :
    weightedError w h = maskError w h.1 h.2.1 := by
  simp only [weightedError,maskError,training_error_mask]

theorem maskError_joint (k l : ℕ) (side : Bool) (g : Label) :
    maskError (joint k l) side g = activeMass (if side then l else k) g := by
  unfold maskError
  rw [Fintype.sum_prod_type]
  cases side
  · simp only [selectedItem,Bool.false_eq_true,if_false]
    have hh (i : Item) : (∑ j : Item, if localMask g i then joint k l (i,j) else 0) =
        if localMask g i then localWeights k i else 0 := by
      cases h : localMask g i <;> simp [h,joint,← Finset.mul_sum,local_sum]
    simp only [hh]
    exact local_mask_error k g
  · simp only [selectedItem,if_true]
    rw [Finset.sum_comm]
    have hh (i : Item) : (∑ j : Item, if localMask g i then joint k l (j,i) else 0) =
        if localMask g i then localWeights l i else 0 := by
      cases h : localMask g i <;> simp [h,joint,← Finset.sum_mul,local_sum]
    simp only [hh]
    exact local_mask_error l g

noncomputable def minimumError (w : Training → ℝ) (side : Bool) : ℝ := by
  classical
  exact (univ.image (maskError w side)).min' (univ_nonempty.image _)

theorem minimum_le (w : Training → ℝ) (side : Bool) (g : Label) :
    minimumError w side ≤ maskError w side g := by
  classical
  exact min'_le _ _ (mem_image_of_mem _ (mem_univ _))

theorem minimum_attained (w : Training → ℝ) (side : Bool) :
    ∃ g, maskError w side g = minimumError w side := by
  classical
  obtain ⟨g,_,hg⟩ := mem_image.mp (min'_mem (univ.image (maskError w side)) (univ_nonempty.image _))
  exact ⟨g,hg⟩

noncomputable def bestLabel (w : Training → ℝ) (side : Bool) : Label := by
  classical
  let s : Finset Label := univ.filter fun g => maskError w side g = minimumError w side
  have h : s.Nonempty := by
    obtain ⟨g,hg⟩ := minimum_attained w side
    exact ⟨g, mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  exact s.min' h

theorem bestLabel_error (w : Training → ℝ) (side : Bool) :
    maskError w side (bestLabel w side) = minimumError w side := by
  classical
  have hm : bestLabel w side ∈ (univ : Finset Label).filter (fun g => maskError w side g = minimumError w side) := by
    unfold bestLabel
    exact min'_mem _ _
  exact (mem_filter.mp hm).2

theorem minimum_joint (k l : ℕ) (side : Bool) :
    minimumError (joint k l) side = localError (if side then l else k) := by
  let n := if side then l else k
  obtain ⟨g,hg⟩ := minimum_attained (joint k l) side
  rw [maskError_joint] at hg
  change activeMass n g = _ at hg
  apply le_antisymm
  · have h := minimum_le (joint k l) side (phase n)
    rwa [maskError_joint,show (if side then l else k) = n from rfl,activeMass,orderedMass_zero] at h
  · rw [← hg]
    exact active_min n g

theorem bestLabel_joint (k l : ℕ) (side : Bool) :
    bestLabel (joint k l) side = phase (if side then l else k) := by
  by_contra hn
  have h := active_strict (if side then l else k) hn
  have he := bestLabel_error (joint k l) side
  rw [maskError_joint,minimum_joint] at he
  exact h.ne' he

/-- Exactly the archived tie statistic: the parity of the floor of the
log₂ of the negative log of the valid spectator mass. -/
noncomputable def tag (d : ℝ) : Bool := by
  classical
  exact if 0 < d ∧ d < 1 then decide (Even ⌊Real.logb 2 (-Real.log d)⌋) else true

noncomputable def bestSide (w : Training → ℝ) : Bool := by
  classical
  exact if minimumError w false < minimumError w true then false
  else if minimumError w true < minimumError w false then true
  else !(tag (marginalSpectator w false))

noncomputable def chooseLearner (w : Training → ℝ) : Learner :=
  let side := bestSide w
  (side,bestLabel w side,tag (marginalSpectator w side))

theorem optimalSide (w : Training → ℝ) (b : Bool) :
    minimumError w (bestSide w) ≤ minimumError w b := by
  classical
  unfold bestSide
  split
  · rename_i h
    cases b <;> simp_all [le_of_lt h]
  · rename_i hn
    split
    · rename_i h
      cases b <;> simp_all [le_of_lt h]
    · rename_i hn'
      have he : minimumError w false = minimumError w true :=
        le_antisymm (not_lt.mp hn') (not_lt.mp hn)
      cases hh : tag (marginalSpectator w false) <;> cases b <;> simp_all

theorem optimalLearner (w : Training → ℝ) (h : Learner) :
    weightedError w (chooseLearner w) ≤ weightedError w h := by
  rw [weightedError_eq,weightedError_eq]
  change maskError w (bestSide w) (bestLabel w (bestSide w)) ≤ _
  rw [bestLabel_error]
  exact (optimalSide w h.1).trans (minimum_le w _ _)

theorem bestSide_diag (k : ℕ) : bestSide (joint k k) = !(tag (spectator k)) := by
  classical
  unfold bestSide
  simp [minimum_joint,spectator_joint]

theorem bestSide_row {k l : ℕ} (h : k < l) : bestSide (joint k l) = false := by
  classical
  unfold bestSide
  simp only [minimum_joint,Bool.false_eq_true,if_false,if_true]
  exact if_pos (error_strictMono h)

theorem bestSide_col {k l : ℕ} (h : l < k) : bestSide (joint k l) = true := by
  classical
  unfold bestSide
  simp only [minimum_joint,Bool.false_eq_true,if_false,if_true]
  have hh := error_strictMono h
  rw [if_neg (not_lt_of_gt hh),if_pos hh]

noncomputable def step (w : Training → ℝ) : Training → ℝ :=
  let h := chooseLearner w
  reweight w (fun x => predicts h (.train x) != trainTruth x) (weightedError w h)

theorem chooseError_joint (k l : ℕ) :
    weightedError (joint k l) (chooseLearner (joint k l)) =
      localError (if bestSide (joint k l) then l else k) := by
  rw [weightedError_eq]
  change maskError _ (bestSide _) (bestLabel _ _) = _
  rw [bestLabel_error, minimum_joint]

theorem step_joint (k l : ℕ) :
    step (joint k l) = if bestSide (joint k l) then joint k (l+1) else joint (k+1) l := by
  classical
  funext x
  unfold step
  rw [chooseError_joint]
  simp only [training_error_mask,chooseLearner]
  rw [bestLabel_joint]
  cases h : bestSide (joint k l)
  · simp only [Bool.false_eq_true,if_false,selectedItem]
    unfold reweight joint
    have he := congrFun (show reweight (localWeights k) (localMask (phase k)) (localError k) =
      localWeights (k+1) from funext (local_update k)) x.1
    unfold reweight at he
    rw [← he]
    split <;> ring
  · simp only [if_true,selectedItem]
    unfold reweight joint
    have he := local_update l x.2
    unfold reweight at he
    rw [← he]
    split <;> ring

noncomputable def trajectory (t : ℕ) : Training → ℝ :=
  step^[t] initial

theorem trajectory_step (t : ℕ) : trajectory (t+1) = step (trajectory t) :=
  Function.iterate_succ_apply' step t initial

theorem trajectory_even (k : ℕ) : trajectory (2*k) = joint k k := by
  induction k with
  | zero => exact joint_initial.symm
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,trajectory_step,trajectory_step,ih,step_joint,bestSide_diag]
    cases h : tag (spectator k)
    · simp only [h,Bool.not_false,if_true]
      rw [step_joint,bestSide_row (Nat.lt_succ_self k)]
      simp
    · simp only [h,Bool.not_true,Bool.false_eq_true,if_false]
      rw [step_joint,bestSide_col (Nat.lt_succ_self k)]
      simp

theorem trajectory_odd (k : ℕ) :
    trajectory (2*k+1) = if tag (spectator k) then joint (k+1) k else joint k (k+1) := by
  rw [trajectory_step,trajectory_even,step_joint,bestSide_diag]
  cases h : tag (spectator k) <;> simp

theorem error_even (k : ℕ) :
    weightedError (trajectory (2*k)) (chooseLearner (trajectory (2*k))) = localError k := by
  rw [trajectory_even,chooseError_joint]
  simp

theorem error_odd (k : ℕ) :
    weightedError (trajectory (2*k+1)) (chooseLearner (trajectory (2*k+1))) = localError k := by
  rw [trajectory_odd]
  split <;> (
    rw [chooseError_joint]
    simp only [bestSide_col (Nat.lt_succ_self k),bestSide_row (Nat.lt_succ_self k),if_true,
      Bool.false_eq_true,if_false])

theorem testPrediction_even (k : ℕ) :
    predicts (chooseLearner (trajectory (2*k))) .test = tag (spectator k) := by
  rw [trajectory_even]
  change tag (marginalSpectator (joint k k) _) = _
  rw [spectator_joint]
  simp

theorem testPrediction_odd (k : ℕ) :
    predicts (chooseLearner (trajectory (2*k+1))) .test = tag (spectator k) := by
  rw [trajectory_odd]
  split <;> (
    simp only [predicts,chooseLearner,spectator_joint,bestSide_col (Nat.lt_succ_self k),
      bestSide_row (Nat.lt_succ_self k),if_true,Bool.false_eq_true,if_false])

#print axioms optimalLearner
#print axioms trajectory_even
#print axioms testPrediction_odd

end Breiman
