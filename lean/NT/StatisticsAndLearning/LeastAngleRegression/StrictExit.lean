import NT.StatisticsAndLearning.LeastAngleRegression.KnotEvents
import NT.StatisticsAndLearning.LeastAngleRegression.ExitSchur
import NT.StatisticsAndLearning.LeastAngleRegression.FamilySelect
import Mathlib.Topology.Order.DenselyOrdered

namespace LastLasso

set_option maxHeartbeats 2200000
set_option maxRecDepth 1600

open Finset Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

private def dropSign (p : Signature) (i : Fin 4) : Signature :=
  fun j => if j=i then none else p j

private theorem drop_mask (p : Signature) (i : Fin 4) : mask (dropSign p i)=(mask p).erase i := by
  ext j
  by_cases h : j=i <;> simp [mem_mask,dropSign,h]

private theorem drop_signs (p : Signature) {i j : Fin 4} (h : j≠i) :
    signs (dropSign p i) j=signs p j := by
  simp [signs,dropSign,h]

private theorem signs_unit {p : Signature} {i : Fin 4} (hi : i∈mask p) :
    signs p i=1 ∨ signs p i= -1 := by
  rcases e : p i with _ | b
  · exact ((mem_mask.mp hi) e).elim
  · cases b <;> simp [signs,e]

private theorem active_zero_event {p : Signature} {t : Four} {lam : ℝ} {i : Fin 4}
    (hi : i∈mask p) (hz : branch p t lam i=0) (side : Bool) :
    intercept p i side t=lam*slope p i side := by
  rw [branch_affine,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hz
  rcases e : p i with _ | b
  · exact ((mem_mask.mp hi) e).elim
  · cases b <;> simp [intercept,slope,e] <;> linarith only [hz]

private theorem inactive_eq_event {p : Signature} {t : Four} {lam : ℝ} {i : Fin 4}
    (hi : p i=none) (hz : |t i-gramMul (branch p t lam) i|=lam) :
    ∃ side : Bool, intercept p i side t=lam*slope p i side := by
  rw [branch_affine,gram_linear,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hz
  by_cases h : 0≤ t i-(gramMul (principal (mask p) t) i-
      lam*gramMul (principal (mask p) (signs p)) i)
  · refine ⟨true,?_⟩
    rw [abs_of_nonneg h] at hz
    simp [intercept,slope,hi]
    linarith only [hz]
  · refine ⟨false,?_⟩
    rw [abs_of_neg (lt_of_not_ge h)] at hz
    simp [intercept,slope,hi]
    linarith only [hz]

private theorem approaching_branch {y : Five} (hr : RegularResponse y) :
    ∃ p, 3≤(mask p).card ∧ Feasible p (scores y) (selectedPenalty (scores y)) ∧
      ∃ u∈Ioo 0 (selectedPenalty (scores y)), Feasible p (scores y) u := by
  let tau := selectedPenalty (scores y)
  let F (p : Signature) : Set ℝ :=
    {l | 3≤(mask p).card ∧ Feasible p (scores y) l}
  have hFc (p : Signature) : IsClosed (F p) := by
    have h1 : IsClosed {l | Feasible p (scores y) l} :=
      (feasible_closed p).preimage (continuous_const.prodMk continuous_id)
    by_cases hp : 3≤(mask p).card
    · simpa [F,hp] using h1
    · simpa [F,hp] using (isClosed_empty : IsClosed (∅ : Set ℝ))
  let C (p : Signature) := closure (Ioo 0 tau ∩ F p)
  have hU : Ioo 0 tau ⊆ ⋃ p : Signature,C p := by
    intro u hu
    obtain ⟨b,hb⟩ := minimizer_exists_pos y hu.1
    have hfit := selected_before hu.1.le hu.2 hb
    have hk := (design_kkt_iff _ _ _).mp (minimizer_kkt _ _ _ hb)
    have hp : u∈F (signatureOf b) :=
      ⟨by simpa [signatureOf_mask,modelSize] using hfit,(kkt_on_branch hu.1.le hk).2⟩
    exact Set.mem_iUnion.mpr ⟨signatureOf b,subset_closure ⟨hu,hp⟩⟩
  have hm : closure (Ioo 0 tau) ⊆ ⋃ p : Signature,C p :=
    closure_minimal hU (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
  have hpos : 0<tau := selected_pos hr
  rw [closure_Ioo hpos.ne] at hm
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hm ⟨hpos.le,le_rfl⟩)
  have hf : tau∈F p := closure_minimal inter_subset_right (hFc p) hp
  have hne : (Ioo 0 tau ∩ F p).Nonempty := by
    by_contra hn
    change tau∈closure (Ioo 0 tau ∩ F p) at hp
    rw [Set.not_nonempty_iff_eq_empty.mp hn,closure_empty] at hp
    exact hp
  obtain ⟨u,hu,hu'⟩ := hne
  exact ⟨p,hf.1,hf.2,u,hu,hu'.2⟩

private theorem selected_branch_eq {y : Five} {p : Signature}
    (hf : Feasible p (scores y) (selectedPenalty (scores y))) :
    branch p (scores y) (selectedPenalty (scores y))=selectedCoefficients (scores y) :=
  selected_unique y _ (kkt_is_minimizer _ _ _ _ hf.1 ((design_kkt_iff _ _ _).mpr (feasible_kkt hf)))

private theorem signed_coeff_pos {p : Signature} {t : Four} {lam : ℝ} {i : Fin 4}
    (h : Feasible p t lam) (hi : i∈mask p) (hn : branch p t lam i≠0) :
    0<signs p i*branch p t lam i := by
  have hh := ((branch_signed _ _ _).mp h).2 i
  rcases e : p i with _ | b
  · exact ((mem_mask.mp hi) e).elim
  · cases b
    · have hle : branch p t lam i≤0 := by simpa [e] using hh
      simpa [signs,e] using lt_of_le_of_ne hle hn
    · have hle : 0≤branch p t lam i := by simpa [e] using hh
      simpa [signs,e] using lt_of_le_of_ne hle (Ne.symm hn)

private theorem crossing_sign {p : Signature} {t : Four} {tau u lam : ℝ} {i : Fin 4}
    (hu : u<tau) (hl : tau<lam) (hp : 0<signs p i*branch p t u i)
    (hz : branch p t tau i=0) :
    signs p i*branch p t lam i<0 := by
  let a := principal (mask p) t i
  let d := principal (mask p) (signs p) i
  let s := signs p i
  rw [branch_affine,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hp hz ⊢
  change 0<s*(a-u*d) at hp
  change a-tau*d=0 at hz
  change s*(a-lam*d)<0
  have he : a=tau*d := sub_eq_zero.mp hz
  rw [he,← sub_mul] at hp ⊢
  have hs : 0<s*d := (mul_pos_iff_of_pos_right (sub_pos.mpr hu)).mp (by
    nlinarith only [hp])
  have hneg := mul_neg_of_pos_of_neg hs (sub_neg.mpr hl)
  nlinarith only [hneg]

/-- At a non-simultaneous first two-active knot, there are strictly
feasible two-active fits arbitrarily close on the higher-penalty side. -/
theorem strict_above_lastTwo {y : Five} (hr : RegularResponse y) (hd : DistinctKnotEvents y) :
    ∀ upper, selectedPenalty (scores y)<upper → ∃ p lam,
      (mask p).card≤2 ∧ lam<upper ∧ FamilyStrict p (atDesign y) lam := by
  intro upper hupp
  let x := atDesign y
  let t := scores y
  let tau := selectedPenalty t
  have hpos : 0<tau := selected_pos hr
  obtain ⟨p,hpc,hp,u,hu,hup⟩ := approaching_branch hr
  have hsize : modelSize (branch p t tau)=2 := by
    rw [selected_branch_eq hp]
    exact (selected_exact_two hr).size
  have hsub : active (branch p t tau) ⊆ mask p := branch_active_subset _ _ _
  have hcount := Finset.card_sdiff_add_card_eq_card hsub
  unfold modelSize at hsize
  have hsome : 0<((mask p) \ active (branch p t tau)).card := by omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hsome
  have him : i∈mask p := (mem_sdiff.mp hi).1
  have hiz : branch p t tau i=0 := by simpa [active] using (mem_sdiff.mp hi).2
  have hie := active_zero_event him hiz true
  have hn (j : Fin 4) (hj : j∈(mask p).erase i) : branch p t tau j≠0 := by
    have hj' := mem_erase.mp hj
    intro hzero
    exact hd p hj'.1.symm true true tau hie (active_zero_event hj'.2 hzero true)
  have he : active (branch p t tau)=(mask p).erase i := by
    ext j
    by_cases hj : j=i
    · subst j
      simp [active,hiz]
    · constructor
      · exact fun h => mem_erase.mpr ⟨hj,hsub h⟩
      · intro h
        simpa [active] using hn _ h
  let q := dropSign p i
  have hq : mask q=(mask p).erase i := drop_mask p i
  have hcq : (mask q).card≤2 := by rw [hq,← he,hsize]
  have hτ : familyBranch p x tau=branch p t tau := familyBranch_design _ _ _
  have hiq : i∉mask q := by rw [hq]; exact notMem_erase _ _
  have hset : insert i (mask q)=mask p := by rw [hq,insert_erase him]
  have same_rhs (lam : ℝ) (j : Fin 4) (h : j∈mask q) :
      (familyScores x-lam•signs p) j=(familyScores x-lam•signs q) j := by
    have hj := (mem_erase.mp (hq ▸ h)).1
    simp [q,drop_signs p hj]
  have bq_tau : familyBranch q x tau=familyBranch p x tau := by
    apply principalFor_unique (X:=design) (S:=mask q)
      (t:=familyScores x-tau•signs q) design_full_rank (familyPrincipal q x tau)
    constructor
    · intro j hj
      have hmp : j∈mask p := by rw [hq] at hj; exact (mem_erase.mp hj).2
      exact ((familyPrincipal p x tau).1 j hmp).trans (same_rhs _ j hj)
    · intro j hj
      have hm : j∉active (branch p t tau) := by rwa [he,← hq]
      rw [hτ]
      by_contra hbad
      exact hm (by simp [active,hbad])
  have hval (j : Fin 4) : familyResidual q x tau j =
      t j-gramMul (branch p t tau) j := by
    unfold familyResidual
    rw [bq_tau,hτ]
    exact congrArg (fun v => t j-v j) (gramFor_our_design _)
  have signQ (j : Fin 4) (hj : j≠i) : q j=p j := by simp [q,dropSign,hj]
  have strict_other : ∀ᶠ s in 𝓝 tau, ∀ j : Fin 4, j≠i →
      match q j with
      | none => |familyResidual q x s j|<s
      | some true => 0<familyBranch q x s j
      | some false => familyBranch q x s j<0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j=i
    · simp [hj]
    · have hmap : Continuous (fun l : ℝ => (x,l)) := continuous_const.prodMk continuous_id
      have hrC := (familyResidual_continuous q j).comp hmap
      change Continuous (fun l => familyResidual q x l j) at hrC
      have hC := ((continuous_apply j).comp (familyBranch_continuous q)).comp hmap
      change Continuous (fun l => familyBranch q x l j) at hC
      have hpass := ((branch_signed _ _ _).mp hp).2 j
      rw [signQ j hj]
      rcases ej : p j with _ | b
      · have hle : |t j-gramMul (branch p t tau) j|≤tau := by simpa [ej] using hpass
        have hne : |t j-gramMul (branch p t tau) j|≠tau := by
          intro hz
          obtain ⟨side,hs⟩ := inactive_eq_event ej hz
          exact hd p (Ne.symm hj) true side tau hie hs
        have hlt : |familyResidual q x tau j|<tau := by rw [hval]; exact lt_of_le_of_ne hle hne
        filter_upwards [(hrC.abs.continuousAt.eventually_lt continuous_id.continuousAt hlt)] with l hl
        exact fun _ => hl
      · have hjm : j∈(mask p).erase i := mem_erase.mpr ⟨hj,mem_mask.mpr (by simp [ej])⟩
        have hne := hn j hjm
        cases b
        · have hle : branch p t tau j≤0 := by simpa [ej] using hpass
          have hlt : familyBranch q x tau j<0 := by rw [bq_tau,hτ]; exact lt_of_le_of_ne hle hne
          filter_upwards [(hC.continuousAt.eventually_lt continuous_const.continuousAt hlt)] with l hl
          exact fun _ => hl
        · have hle : 0≤branch p t tau j := by simpa [ej] using hpass
          have hlt : 0<familyBranch q x tau j := by
            rw [bq_tau,hτ]
            exact lt_of_le_of_ne hle hne.symm
          filter_upwards [(continuous_const.continuousAt.eventually_lt hC.continuousAt hlt)] with l hl
          exact fun _ => hl
  have hbu : 0<signs p i*branch p t u i := by
    apply signed_coeff_pos hup him
    have hk := feasible_kkt hup
    have hf := kkt_is_minimizer _ _ _ _ hu.1.le ((design_kkt_iff _ _ _).mpr hk)
    have hbefore := selected_before hu.1.le hu.2 hf
    intro hzero
    change branch p t u i=0 at hzero
    have hs : active (branch p t u)⊆mask q := by
      intro j hj
      have hjm := branch_active_subset p t u hj
      have hji : j≠i := by intro h; subst j; simp [active,hzero] at hj
      rw [hq]
      exact mem_erase.mpr ⟨hji,hjm⟩
    have hle := (Finset.card_le_card hs).trans hcq
    change 3≤(active (branch p t u)).card at hbefore
    omega
  have hdrop (lam : ℝ) : familyResidual q x lam i-signs p i*lam=
      exitSchur design (mask q) i*familyBranch p x lam i := by
    have hp' := familyPrincipal p x lam
    rw [← hset] at hp'
    have hq' : PrincipalFor design (mask q) (familyScores x-lam•signs p)
        (familyBranch q x lam) := by
      refine ⟨fun j hj => ?_,(familyPrincipal q x lam).2⟩
      rw [same_rhs lam j hj]
      exact (familyPrincipal q x lam).1 j hj
    exact exit_inactive_side design_full_rank hiq hp' hq'
  have hschur := exitSchur_positive design_full_rank hiq
  have hsign := signs_unit him
  have lower_right : ∀ᶠ l in 𝓝 tau, -l < signs p i*familyResidual q x l i := by
    have hrC : Continuous (fun l => signs p i*familyResidual q x l i) :=
      continuous_const.mul ((familyResidual_continuous q i).comp (continuous_const.prodMk continuous_id))
    have hlt : -tau < signs p i*familyResidual q x tau i := by
      have hh := hdrop tau
      rw [hτ,hiz,mul_zero] at hh
      rcases hsign with h | h <;> rw [h] at hh ⊢ <;> linarith only [hh,hpos]
    exact continuous_id.neg.continuousAt.eventually_lt hrC.continuousAt hlt
  have hrpos : ∀ᶠ l in 𝓝[>] tau, tau<l := self_mem_nhdsWithin
  have hrupp : ∀ᶠ l in 𝓝[>] tau, l<upper :=
    (eventually_lt_nhds hupp).filter_mono nhdsWithin_le_nhds
  obtain ⟨l,hlt,hup',hstrict,hlower⟩ := (hrpos.and (hrupp.and
    ((strict_other.filter_mono nhdsWithin_le_nhds).and
      (lower_right.filter_mono nhdsWithin_le_nhds)))).exists
  refine ⟨q,l,hcq,hup',hpos.trans hlt,fun j => ?_⟩
  by_cases hj : j=i
  · subst j
    have hu : signs p i*familyBranch p x l i<0 := by
      rw [familyBranch_design]
      exact crossing_sign hu.2 hlt hbu hiz
    have hh := hdrop l
    have hrgt := mul_neg_of_pos_of_neg hschur hu
    have hqi : q i=none := by simp [q,dropSign]
    rw [hqi,abs_lt]
    rcases hsign with h | h <;> rw [h] at hh hlower hrgt <;>
      constructor <;> linarith only [hh,hlower,hrgt]
  · exact hstrict j hj

theorem familySelected_continuousAt_design {y : Five} (h₁ : RegularResponse y)
    (h₂ : DistinctKnotEvents y) : ContinuousAt familySelected (atDesign y) := by
  apply familySelected_continuousAt_of_strict
  rw [familyPenalty_design]
  exact strict_above_lastTwo h₁ h₂

theorem familySelected_continuous_ae {σ : ℝ} (hσ : 0<σ) :
    ∀ᵐ z ∂gaussianNoise, ContinuousAt familySelected (atDesign (shifted σ z)) := by
  filter_upwards [regular_response_ae hσ,distinctKnotEvents_ae hσ] with z h₁ h₂
  exact familySelected_continuousAt_design h₁ h₂

#print axioms strict_above_lastTwo
#print axioms familySelected_continuous_ae

end
end LastLasso
