import NT.StatisticsAndLearning.LeastAngleRegression.SignedBranch
import NT.StatisticsAndLearning.LeastAngleRegression.GlobalKKT
import NT.StatisticsAndLearning.LeastAngleRegression.GaussianSwitch

namespace LastLasso

open Finset Set MeasureTheory
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

private abbrev ConstraintIndex := Fin 4×Bool

private def lowerBound (p : Signature) (k : ConstraintIndex) (t : Four) : ℝ :=
  if 0 < slope p k.1 k.2 then max 0 (intercept p k.1 k.2 t / slope p k.1 k.2) else 0

/-- The first endpoint of a feasible branch is the largest of zero and
the finitely many lower bounds from its affine inequalities. -/
def earliest (p : Signature) (t : Four) : ℝ :=
  univ.sup' univ_nonempty (fun k : ConstraintIndex => lowerBound p k t)

private theorem lowerBound_nonneg (p : Signature) (k : ConstraintIndex) (t : Four) :
    0≤lowerBound p k t := by unfold lowerBound; split <;> positivity

theorem earliest_nonneg (p : Signature) (t : Four) : 0≤earliest p t :=
  (lowerBound_nonneg p (0,false) t).trans
    (Finset.le_sup' (fun k => lowerBound p k t) (mem_univ (0,false)))

theorem earliest_le {p : Signature} {t : Four} {lam : ℝ} (h : Feasible p t lam) :
    earliest p t≤lam := by
  apply Finset.sup'_le _ _
  intro k _
  unfold lowerBound
  split
  · rename_i hd
    exact max_le h.1 ((div_le_iff₀ hd).2 (h.2 k))
  · exact h.1

theorem earliest_feasible {p : Signature} {t : Four} {lam : ℝ} (h : Feasible p t lam) :
    Feasible p t (earliest p t) := by
  refine ⟨earliest_nonneg _ _,fun k => ?_⟩
  rcases lt_trichotomy 0 (slope p k.1 k.2) with hd | hd | hd
  · have hh : lowerBound p k t≤earliest p t :=
      Finset.le_sup' (fun j => lowerBound p j t) (mem_univ k)
    have hlow : intercept p k.1 k.2 t / slope p k.1 k.2≤earliest p t := by
      rw [lowerBound,if_pos hd] at hh
      exact (le_max_right _ _).trans hh
    exact (div_le_iff₀ hd).mp hlow
  · simpa only [← hd,mul_zero] using h.2 k
  · exact (h.2 k).trans (mul_le_mul_of_nonpos_right (earliest_le h) hd.le)

theorem earliest_continuous (p : Signature) : Continuous (earliest p) := by
  apply Continuous.finset_sup'_apply
  intro k _
  unfold lowerBound
  by_cases h : 0<slope p k.1 k.2
  · simp only [if_pos h]
    exact continuous_const.max ((intercept_continuous p k.1 k.2).div_const _)
  · simp only [if_neg h]
    exact continuous_const

def cutoff (t : Four) : ℝ := ∑ i, |t i|

theorem cutoff_continuous : Continuous cutoff := by unfold cutoff; fun_prop

private theorem zero_feasible (t : Four) : Feasible (fun _ => none) t (cutoff t) := by
  have h0 : 0≤cutoff t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : GramKKT t (cutoff t) 0 := by
    intro i
    have hi : |t i|≤cutoff t :=
      Finset.single_le_sum (f:=fun j => |t j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    fin_cases i <;> simp_all [KKTCoord,gramMul]
  have hn : signatureOf (0:Four)=(fun _ => none) := by funext i; simp [signatureOf]
  rw [← hn]
  exact (kkt_on_branch h0 h).2

private theorem zero_mask : mask (fun _ => none)=∅ := by ext i; simp [mem_mask]

def admissible (p : Signature) (t : Four) (lam : ℝ) : Prop :=
  (mask p).card≤2 ∧ Feasible p t lam

private theorem admissible_set (p : Signature) {T : Type*} [MeasurableSpace T]
    {g : T → Four} {h : T → ℝ} (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {x : T | admissible p (g x) (h x)} := by
  by_cases hm : (mask p).card ≤ 2
  · have he : {x : T | admissible p (g x) (h x)} =
        (fun x => (g x,h x)) ⁻¹' {z : Four×ℝ | Feasible p z.1 z.2} := by
      ext x
      simp [admissible,hm]
    rw [he]
    exact (hg.prodMk hh) (feasible_closed p).measurableSet
  · have he : {x : T | admissible p (g x) (h x)} = ∅ := by ext x; simp [admissible,hm]
    rw [he]
    exact MeasurableSet.empty

private def penaltyCandidate (p : Signature) (t : Four) : ℝ :=
  if admissible p t (earliest p t) then earliest p t else cutoff t

private theorem measurable_candidate (p : Signature) : Measurable (penaltyCandidate p) := by
  unfold penaltyCandidate
  exact Measurable.ite (admissible_set p measurable_id (earliest_continuous p).measurable)
    (earliest_continuous p).measurable cutoff_continuous.measurable

/-- Earliest penalty with at most two active coefficients, computed by
taking the minimum of the closed feasible intervals for small supports. -/
def selectedPenalty (t : Four) : ℝ :=
  univ.inf' univ_nonempty (fun p : Signature => penaltyCandidate p t)

theorem selectedPenalty_measurable : Measurable selectedPenalty := by
  have he : selectedPenalty = (univ : Finset Signature).inf' univ_nonempty penaltyCandidate := by
    funext t
    exact (Finset.inf'_apply _ penaltyCandidate t).symm
  rw [he]
  exact Finset.inf'_induction _ _ (fun _ hf _ hg => hf.inf hg) (fun p _ => measurable_candidate p)

theorem selectedPenalty_attained (t : Four) : ∃ p, admissible p t (selectedPenalty t) := by
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun p : Signature => penaltyCandidate p t)
  change selectedPenalty t=penaltyCandidate p t at hp
  rw [hp]
  by_cases hd : admissible p t (earliest p t)
  · rw [penaltyCandidate, if_pos hd]
    exact ⟨p,hd⟩
  · rw [penaltyCandidate, if_neg hd]
    exact ⟨fun _ => none,by simpa [admissible,zero_mask] using zero_feasible t⟩

theorem selectedPenalty_le {p : Signature} {t : Four} {lam : ℝ}
    (h : admissible p t lam) : selectedPenalty t≤lam := by
  have hc : selectedPenalty t≤penaltyCandidate p t :=
    Finset.inf'_le (fun p => penaltyCandidate p t) (mem_univ p)
  have he : admissible p t (earliest p t) := ⟨h.1,earliest_feasible h.2⟩
  unfold penaltyCandidate at hc
  rw [if_pos he] at hc
  exact hc.trans (earliest_le h.2)

private def chooseFrom (l : List Signature) (t : Four) (lam : ℝ) : Four :=
  match l with
  | [] => 0
  | p::ps => if admissible p t lam then branch p t lam else chooseFrom ps t lam

private theorem chooseFrom_spec {l : List Signature} {t : Four} {lam : ℝ}
    (h : ∃ p∈l, admissible p t lam) :
    ∃ p∈l, admissible p t lam ∧ chooseFrom l t lam=branch p t lam := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    by_cases hp : admissible p t lam
    · exact ⟨p,List.mem_cons_self, hp, by simp [chooseFrom,hp]⟩
    · obtain ⟨q,hq,hqa⟩ := h
      have hq' : q∈l := by
        rcases List.mem_cons.mp hq with hqp | hl
        · exact (hp (hqp ▸ hqa)).elim
        · exact hl
      obtain ⟨r,hr,ha,hb⟩ := ih ⟨q,hq',hqa⟩
      exact ⟨r,List.mem_cons_of_mem _ hr,ha,by simp [chooseFrom,hp,hb]⟩

private theorem chooseFrom_measurable (l : List Signature) : Measurable (fun t =>
    chooseFrom l t (selectedPenalty t)) := by
  induction l with
  | nil => exact measurable_const
  | cons p l ih =>
    change Measurable (fun t => if admissible p t (selectedPenalty t)
      then branch p t (selectedPenalty t) else chooseFrom l t (selectedPenalty t))
    exact Measurable.ite (admissible_set p measurable_id selectedPenalty_measurable)
      ((continuous_branch p).measurable.comp (measurable_id.prodMk selectedPenalty_measurable)) ih

def selectedCoefficients (t : Four) : Four :=
  chooseFrom (univ : Finset Signature).toList t (selectedPenalty t)

theorem selectedCoefficients_spec (t : Four) :
    ∃ p, admissible p t (selectedPenalty t) ∧ selectedCoefficients t=branch p t (selectedPenalty t) := by
  obtain ⟨p,hp⟩ := selectedPenalty_attained t
  obtain ⟨q,_,hq,he⟩ := chooseFrom_spec (l:=(univ : Finset Signature).toList)
    (t:=t) (lam:=selectedPenalty t) ⟨p,Finset.mem_toList.mpr (mem_univ p),hp⟩
  exact ⟨q,hq,he⟩

theorem selectedCoefficients_measurable : Measurable selectedCoefficients :=
  chooseFrom_measurable _

theorem selected_fit (y : Five) :
    IsLassoFit design y (selectedPenalty (scores y)) (selectedCoefficients (scores y)) := by
  obtain ⟨p,hp,hb⟩ := selectedCoefficients_spec (scores y)
  rw [hb]
  exact kkt_is_minimizer _ _ _ _ hp.2.1 ((design_kkt_iff _ _ _).mpr (feasible_kkt hp.2))

theorem selected_nonneg (y : Five) : 0≤selectedPenalty (scores y) := by
  obtain ⟨p,hp⟩ := selectedPenalty_attained (scores y)
  exact hp.2.1

theorem selected_size_le (y : Five) : modelSize (selectedCoefficients (scores y))≤2 := by
  obtain ⟨p,hp,hb⟩ := selectedCoefficients_spec (scores y)
  rw [hb]
  exact (Finset.card_le_card (branch_active_subset _ _ _)).trans hp.1

theorem selected_minimal {y : Five} {lam : ℝ} {b : Four} (h0 : 0≤lam)
    (hb : IsLassoFit design y lam b) (hs : modelSize b≤2) :
    selectedPenalty (scores y)≤lam := by
  have hk := (design_kkt_iff _ _ _).mp (minimizer_kkt _ _ _ hb)
  apply selectedPenalty_le (p:=signatureOf b)
  exact ⟨by simpa [signatureOf_mask,modelSize] using hs,(kkt_on_branch h0 hk).2⟩

theorem selected_matches {y : Five} {lam : ℝ} {b : Four} (h : FirstTwoFit y lam b) :
    selectedPenalty (scores y)=lam ∧ selectedCoefficients (scores y)=b := by
  have hm := selected_minimal h.nonneg h.fit h.size.le
  have hr : lam ≤ selectedPenalty (scores y) := by
    by_contra! hn
    have hb := h.before _ (selected_nonneg y) hn _ (selected_fit y)
    have hs := selected_size_le y
    omega
  have he := le_antisymm hm hr
  refine ⟨he,h.unique _ ?_⟩
  rw [← he]
  exact selected_fit _

def globallySelectedFit (y : Five) : Five := fit design (selectedCoefficients (scores y))

theorem globallySelectedFit_compatible : LocalCompatible globallySelectedFit := by
  have hs : Continuous scores := by unfold scores correlation; fun_prop
  have hfit : Continuous (fit design) := by unfold fit; fun_prop
  refine ⟨hfit.measurable.comp (selectedCoefficients_measurable.comp hs.measurable),
      fun y => actual_fit_sq_growth (selected_nonneg y) (selected_fit y),?_,?_⟩
  · intro y hy hy'
    simp [globallySelectedFit, lowerSideFit, (selected_matches (lowerSide_firstTwo hy hy')).2]
  · intro y hy hy'
    simp [globallySelectedFit, upperSideFit, (selected_matches (upperSide_firstTwo hy hy')).2]

/-- The actual measurable minimum-penalty rule for at most two active predictors
has diverging covariance degrees of freedom. The separate genericity lemma
identifies the minimum with the first exactly two-active knot almost surely. -/
theorem global_atMostTwo_degrees_diverge :
    Filter.Tendsto (covarianceDegrees globallySelectedFit) (nhdsWithin 0 (Ioi 0)) Filter.atTop :=
  gaussian_switch_degrees_diverge _ globallySelectedFit_compatible

#print axioms selected_fit
#print axioms selected_minimal
#print axioms global_atMostTwo_degrees_diverge

end
end LastLasso
