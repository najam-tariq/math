import NT.StatisticsAndLearning.LeastAngleRegression.PerturbedGram
import NT.StatisticsAndLearning.LeastAngleRegression.GlobalKKT

namespace LastLasso

open Finset Set Filter
open scoped BigOperators Topology

noncomputable section

abbrev Ranked := {X : Predictors // FullRank X}
abbrev FamilyPoint := Ranked×Five

def atDesign (y : Five) : FamilyPoint := (⟨design,design_full_rank⟩,y)

def familyScores (x : FamilyPoint) : Four := correlation x.1.1 x.2

def familyBranch (p : Signature) (x : FamilyPoint) (lam : ℝ) : Four :=
  principalAt x.1.1 (mask p) (familyScores x-lam•signs p)

def familyResidual (p : Signature) (x : FamilyPoint) (lam : ℝ) (i : Fin 4) : ℝ :=
  familyScores x i-gramFor x.1.1 (familyBranch p x lam) i

def FamilyFeasible (p : Signature) (x : FamilyPoint) (lam : ℝ) : Prop :=
  0≤lam ∧ ∀ i : Fin 4,
    match p i with
    | none => |familyResidual p x lam i|≤lam
    | some true => 0≤familyBranch p x lam i
    | some false => familyBranch p x lam i≤0

def FamilyStrict (p : Signature) (x : FamilyPoint) (lam : ℝ) : Prop :=
  0<lam ∧ ∀ i : Fin 4,
    match p i with
    | none => |familyResidual p x lam i|<lam
    | some true => 0<familyBranch p x lam i
    | some false => familyBranch p x lam i<0

theorem familyPrincipal (p : Signature) (x : FamilyPoint) (lam : ℝ) :
    PrincipalFor x.1.1 (mask p) (familyScores x-lam•signs p) (familyBranch p x lam) :=
  principalAt_solves x.1.2 _ _

theorem familyActive_subset (p : Signature) (x : FamilyPoint) (lam : ℝ) :
    active (familyBranch p x lam)⊆mask p := by
  intro i hi
  by_contra hn
  have he := (familyPrincipal p x lam).2 i hn
  simp [active,he] at hi

theorem familyActive_residual (p : Signature) (x : FamilyPoint) (lam : ℝ)
    {i : Fin 4} (hi : i∈mask p) :
    familyResidual p x lam i=lam*signs p i := by
  have h := (familyPrincipal p x lam).1 i hi
  change gramFor x.1.1 (familyBranch p x lam) i=familyScores x i-lam*signs p i at h
  unfold familyResidual
  linarith only [h]

theorem familyResidual_eq (x : FamilyPoint) (b : Four) (i : Fin 4) :
    correlation x.1.1 (residual x.1.1 x.2 b) i=familyScores x i-gramFor x.1.1 b i := by
  simp [residual, correlation, gramFor, familyScores, mul_sub, Finset.sum_sub_distrib]

theorem familyFeasible_kkt {p : Signature} {x : FamilyPoint} {lam : ℝ}
    (h : FamilyFeasible p x lam) :
    KKT x.1.1 x.2 lam (familyBranch p x lam) := by
  intro i
  rw [familyResidual_eq]
  change KKTCoord _ _ (familyResidual p x lam i)
  have hs := h.2 i
  rcases e : p i with _ | b
  · have hn : i∉mask p := by simp [mem_mask,e]
    have hz := (familyPrincipal p x lam).2 i hn
    rw [hz]
    simpa [KKTCoord,e] using hs
  · have hi : i∈mask p := by simp [mem_mask,e]
    rw [familyActive_residual p x lam hi]
    cases b
    · have hn : familyBranch p x lam i≤0 := by simpa [e] using hs
      simp only [signs,e,mul_neg,mul_one]
      exact ⟨fun hp => (not_lt_of_ge hn hp).elim,fun _ => rfl,
        fun _ => by rw [abs_neg,abs_of_nonneg h.1]⟩
    · have hp : 0≤familyBranch p x lam i := by simpa [e] using hs
      simp only [signs,e,mul_one]
      exact ⟨fun _ => rfl,fun hn => (not_lt_of_ge hp hn).elim,
        fun _ => by rw [abs_of_nonneg h.1]⟩

theorem familyFeasible_min {p : Signature} {x : FamilyPoint} {lam : ℝ}
    (h : FamilyFeasible p x lam) :
    IsLassoFit x.1.1 x.2 lam (familyBranch p x lam) :=
  kkt_is_minimizer _ _ _ _ h.1 (familyFeasible_kkt h)

theorem familyKkt_branch {x : FamilyPoint} {lam : ℝ} {b : Four} (h0 : 0≤lam)
    (hk : KKT x.1.1 x.2 lam b) :
    b=familyBranch (signatureOf b) x lam ∧ FamilyFeasible (signatureOf b) x lam := by
  let p := signatureOf b
  have he (i : Fin 4) : p i=if b i=0 then none else some (decide (0<b i)) := rfl
  have hs : PrincipalFor x.1.1 (mask p) (familyScores x-lam•signs p) b := by
    constructor
    · intro i hi
      have hn : b i≠0 := by simpa [p,signatureOf_mask,active] using hi
      change gramFor x.1.1 b i=familyScores x i-lam*signs p i
      by_cases hp : 0<b i
      · have h := (hk i).1 hp
        rw [familyResidual_eq] at h
        rw [show signs p i=1 by simp [signs,he,hn,hp]]
        linarith only [h]
      · have hm : b i<0 := lt_of_le_of_ne (le_of_not_gt hp) hn
        have h := (hk i).2.1 hm
        rw [familyResidual_eq] at h
        rw [show signs p i= -1 by simp [signs,he,hn,hp]]
        linarith only [h]
    · intro i hi
      by_contra h
      apply hi
      simp [p,signatureOf_mask,active,h]
  have hb : b=familyBranch p x lam := principalFor_unique x.1.2 hs (familyPrincipal _ _ _)
  change b=familyBranch p x lam ∧ FamilyFeasible p x lam
  refine ⟨hb,h0,?_⟩
  intro i
  rw [he]
  by_cases hz : b i=0
  · have hh := (hk i).2.2 hz
    rw [familyResidual_eq,hb] at hh
    simpa [hz,familyResidual] using hh
  · by_cases hp : 0<b i
    · simpa [hz,hp,← hb] using hp.le
    · simpa [hz,hp,← hb] using (le_of_not_gt hp)

theorem family_exists {x : FamilyPoint} {lam : ℝ} (h0 : 0≤lam) :
    ∃ p, FamilyFeasible p x lam := by
  by_cases hp : 0<lam
  · obtain ⟨b,hb⟩ := minimizer_for_exists_pos x.1.1 x.2 hp
    exact ⟨signatureOf b,(familyKkt_branch h0 (minimizer_kkt_for _ _ _ _ hb)).2⟩
  · have he : lam=0 := le_antisymm (le_of_not_gt hp) h0
    subst lam
    let b := principalAt x.1.1 univ (familyScores x)
    have hk : KKT x.1.1 x.2 0 b := by
      intro i
      rw [familyResidual_eq,(principalAt_solves x.1.2 univ (familyScores x)).1 i (mem_univ i)]
      simp [KKTCoord]
    exact ⟨signatureOf b,(familyKkt_branch le_rfl hk).2⟩

theorem familyBranch_design (p : Signature) (y : Five) (lam : ℝ) :
    familyBranch p (atDesign y) lam=branch p (scores y) lam :=
  principalAt_design _ _

theorem familyFeasible_design (p : Signature) (y : Five) (lam : ℝ) :
    FamilyFeasible p (atDesign y) lam ↔ Feasible p (scores y) lam := by
  have h (i : Fin 4) : familyResidual p (atDesign y) lam i=
      scores y i-gramMul (branch p (scores y) lam) i := by
    unfold familyResidual
    rw [familyBranch_design]
    change scores y i-gramFor design _ i=_
    rw [gramFor_our_design]
  rw [branch_signed]
  constructor <;> rintro ⟨hl,hh⟩ <;> refine ⟨hl,fun i => ?_⟩ <;>
    simpa only [h,familyBranch_design] using hh i

theorem familyStrict_feasible {p : Signature} {x : FamilyPoint} {lam : ℝ}
    (h : FamilyStrict p x lam) : FamilyFeasible p x lam := by
  refine ⟨h.1.le,fun i => ?_⟩
  have hi := h.2 i
  rcases e : p i with _ | b
  · simpa [e] using (show |familyResidual p x lam i|<lam by simpa [e] using hi).le
  · cases b
    · simpa [e] using (show familyBranch p x lam i<0 by simpa [e] using hi).le
    · simpa [e] using (show 0<familyBranch p x lam i by simpa [e] using hi).le

theorem familyScores_continuous : Continuous familyScores :=
  continuous_scoresFor.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

set_option maxHeartbeats 1000000 in
theorem familyBranch_continuous (p : Signature) :
    Continuous (fun z : FamilyPoint×ℝ => familyBranch p z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hD : Continuous (fun w : FamilyPoint×ℝ => w.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hR : Continuous (fun w : FamilyPoint×ℝ => familyScores w.1-w.2•signs p) :=
    (familyScores_continuous.comp continuous_fst).sub (continuous_snd.smul continuous_const)
  have hc : ContinuousAt (fun v : Predictors×Four => principalAt v.1 (mask p) v.2)
      (z.1.1.1,familyScores z.1-z.2•signs p) :=
    principalAt_continuousAt _ z.1.1.2 _
  have hp : ContinuousAt (fun w : FamilyPoint×ℝ => (w.1.1.1,familyScores w.1-w.2•signs p)) z :=
    hD.continuousAt.prodMk hR.continuousAt
  change ContinuousAt ((fun v : Predictors×Four => principalAt v.1 (mask p) v.2) ∘
    (fun w : FamilyPoint×ℝ => (w.1.1.1,familyScores w.1-w.2•signs p))) z
  exact hc.comp (f:=fun w : FamilyPoint×ℝ => (w.1.1.1,familyScores w.1-w.2•signs p)) (x:=z) hp

theorem familyResidual_continuous (p : Signature) (i : Fin 4) :
    Continuous (fun z : FamilyPoint×ℝ => familyResidual p z.1 z.2 i) := by
  have hD : Continuous (fun w : FamilyPoint×ℝ => w.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hf := continuous_gramFor.comp (hD.prodMk (familyBranch_continuous p))
  exact ((continuous_apply i).comp (familyScores_continuous.comp continuous_fst)).sub
    ((continuous_apply i).comp hf)

theorem familyFeasible_closed (p : Signature) :
    IsClosed {z : FamilyPoint×ℝ | FamilyFeasible p z.1 z.2} := by
  have he : {z : FamilyPoint×ℝ | FamilyFeasible p z.1 z.2} =
      {z : FamilyPoint×ℝ | 0≤z.2} ∩ ⋂ i : Fin 4,
        {z | match p i with
          | none => |familyResidual p z.1 z.2 i|≤z.2
          | some true => 0≤familyBranch p z.1 z.2 i
          | some false => familyBranch p z.1 z.2 i≤0} := by ext z; simp [FamilyFeasible]
  rw [he]
  apply (isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun i => ?_)
  have hf := (continuous_apply i).comp (familyBranch_continuous p)
  rcases e : p i with _ | b
  · simpa only [e] using isClosed_le (familyResidual_continuous p i).abs continuous_snd
  · cases b
    · simpa only [e] using isClosed_le hf continuous_const
    · simpa only [e] using isClosed_le continuous_const hf

theorem familyStrict_open (p : Signature) :
    IsOpen {z : FamilyPoint×ℝ | FamilyStrict p z.1 z.2} := by
  have he : {z : FamilyPoint×ℝ | FamilyStrict p z.1 z.2} =
      {z : FamilyPoint×ℝ | 0<z.2} ∩ ⋂ i : Fin 4,
        {z | match p i with
          | none => |familyResidual p z.1 z.2 i|<z.2
          | some true => 0<familyBranch p z.1 z.2 i
          | some false => familyBranch p z.1 z.2 i<0} := by ext z; simp [FamilyStrict]
  rw [he]
  apply (isOpen_lt continuous_const continuous_snd).inter (isOpen_iInter_of_finite fun i => ?_)
  have hf := (continuous_apply i).comp (familyBranch_continuous p)
  rcases e : p i with _ | b
  · simpa only [e] using isOpen_lt (familyResidual_continuous p i).abs continuous_snd
  · cases b
    · simpa only [e] using isOpen_lt hf continuous_const
    · simpa only [e] using isOpen_lt continuous_const hf

#print axioms familyKkt_branch
#print axioms familyFeasible_closed
#print axioms familyStrict_open

end
end LastLasso
