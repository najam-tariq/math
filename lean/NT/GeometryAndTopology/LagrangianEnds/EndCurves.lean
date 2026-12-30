import NT.Shared.EndRepresentations.Geometry

open Set Topology Matrix
open scoped Topology

namespace FGEnds
open Rep

noncomputable section

def J : SL := ⟨!![0,-1;1,0],by norm_num [Matrix.det_fin_two]⟩

def E (t : ℝ) : SL := diagSL (Real.exp t : ℂ) (by exact_mod_cast Real.exp_ne_zero t)

def eproj (t : ℝ) : PS := project (E t)

@[simp] theorem E_zero : E 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E,diagSL]

@[simp] theorem eproj_zero : eproj 0 = 1 := by simp [eproj]

theorem E_val (t : ℝ) : (E t).val = !![(Real.exp t : ℂ),0;0,(Real.exp (-t) : ℂ)] := by
  simp [E,diagSL, Real.exp_neg]

theorem E_continuous : Continuous E := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t => (E t).val)
  simp_rw [E_val]
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem eproj_continuous : Continuous eproj := continuous_project.comp E_continuous

theorem J_E (t : ℝ) : J⁻¹ * E t * J = E (-t) := by
  apply Subtype.ext
  change J.val.adjugate * (E t).val * J.val = _
  rw [E_val,E_val]
  simp [J,Matrix.adjugate_fin_two,neg_neg]

theorem eproj_flip (t : ℝ) : conjugate (project J)⁻¹ (eproj t) = eproj (-t) := by
  unfold eproj conjugate
  simp only [← map_inv, inv_inv, ← map_mul, J_E]

def singleMove {G : Type*} [Group G] (q : G) : Fin 4 → G := ![q,1,1,1]

theorem single_boundary {G : Type*} [Group G] (q : G) : boundary (singleMove q) = 1 := by
  change stamp q 1 * stamp 1 1 = 1
  simp [stamp]

def moving (p a b q : PS) : Rep Page PS :=
  Rep.make 1 (fun j =>
    if j = 0 then active a b
    else if j = 1 then singleMove q
    else if j = 2 then fun i => conjugate p (active a b i)
    else fun _ => 1) (by
      intro j
      dsimp only
      split_ifs
      · exact active_boundary _ _
      · exact single_boundary _
      · rw [boundary_conjugate,active_boundary,conjugate_one]
      · simp [boundary,stamp])

theorem moving_at_one (p a b : PS) : moving p a b 1 = deployed p a b := by
  apply Subtype.ext; funext i
  cases i with
  | none => rfl
  | some ij =>
    obtain ⟨j,i⟩ := ij
    fin_cases j <;> fin_cases i <;> simp [moving,deployed,Rep.make,singleMove]

def move (p q : PS) : Rep Page PS := moving p (project A) (project D) q

theorem continuous_move (p : PS) : Continuous (move p) := by
  apply continuous_of_coord
  intro i
  cases i with
  | none => exact continuous_const
  | some ij =>
    obtain ⟨j,i⟩ := ij
    fin_cases j <;> fin_cases i <;>
      first | exact continuous_const | exact continuous_id

theorem joined_move (p q : PS) : Joined (Rep.trivial Page PS) (move p q) := by
  obtain ⟨a⟩ := joined_PS (project A)
  obtain ⟨b⟩ := joined_PS (project D)
  obtain ⟨r⟩ := joined_PS q
  have hd : Path (Rep.trivial Page PS) (move p 1) := by
    simpa only [move,moving_at_one,deployed_trivial] using (a.prod b).map (deployed_continuous p)
  exact ⟨hd.trans (r.map (continuous_move p))⟩

theorem GeometricBook.move_source [LocPathConnectedSpace (Rep Page (PS × PS))]
    (B : GeometricBook) (p q : PS) : cls (B.holonomy.pair (move p q)) ∈ B.source := by
  obtain ⟨a⟩ := B.holonomy_joined
  obtain ⟨b⟩ := joined_move p q
  exact deformation_of_open_path (pair_joined B.openBook ⟨a.symm.trans b⟩)

abbrev EndClasses := End → ConjClass Bool (PS × PS)
abbrev EndReps := End → Rep Bool (PS × PS)

def allEnds (a : ConjClass Page (PS × PS)) : EndClasses :=
  fun e => restrictClass (adjacent e) a

def imageEnds (B : GeometricBook) : Set EndClasses := allEnds '' B.source

def planeReps (B : GeometricBook) (z : ℝ × ℝ) : EndReps :=
  fun e =>
    (B.holonomy.pull (adjacent e)).pair
      ((move 1 (if e = 0 then eproj z.1 else if e = 1 then eproj z.2 else 1)).pull (adjacent e))

def endPlane (B : GeometricBook) (z : ℝ × ℝ) : EndClasses :=
  fun e => cls (planeReps B z e)

theorem endPlane_continuous (B : GeometricBook) : Continuous (endPlane B) := by
  apply continuous_pi
  intro e
  have hq : Continuous (fun z : ℝ × ℝ =>
      if e = 0 then eproj z.1 else if e = 1 then eproj z.2 else 1) := by
    split_ifs
    · exact eproj_continuous.comp continuous_fst
    · exact eproj_continuous.comp continuous_snd
    · exact continuous_const
  have hmove := (continuous_pull (G := PS) (adjacent e)).comp ((continuous_move 1).comp hq)
  exact continuous_cls.comp (continuous_pair.comp (continuous_const.prodMk hmove))

theorem GeometricBook.move_target [LocPathConnectedSpace (Rep Bool (PS × PS))]
    (B : GeometricBook) (p q : PS) (e : End) :
    restrictClass (adjacent e) (cls (B.holonomy.pair (move p q))) ∈ B.target e := by
  obtain ⟨r⟩ := B.holonomy_joined
  obtain ⟨s⟩ := joined_move p q
  let j : Joined (B.holonomy.pull (adjacent e)) ((move p q).pull (adjacent e)) :=
    ⟨(r.symm.trans s).map (continuous_pull (adjacent e))⟩
  have hdiag := diagonal_joined (B.endPath e)
  have hf := pair_joined (B.endPath e).target_mem j
  rw [restrictClass_cls,pull_pair]
  exact deformation_of_open_path (hdiag.trans hf)

theorem normalized_end_I (t : ℝ) (e : End) :
    (move 1 (eproj t)).pull (adjacent e) =
      (move 1 (if e = 0 then eproj t else if e = 1 then eproj t else 1)).pull (adjacent e) := by
  apply Subtype.ext
  funext i
  cases i with
  | none => rfl
  | some ij =>
    obtain ⟨k,j⟩ := ij
    fin_cases e <;> cases k <;> simp [move,moving,Rep.make,Rep.pull,adjacent]

def undoJ (e : End) : PS := if e = 1 ∨ e = 2 then (project J)⁻¹ else 1

theorem normalized_end_J (t : ℝ) (e : End) :
    ((move (project J) (eproj t)).pull (adjacent e)).conjugated (undoJ e) =
      (move 1 (if e = 0 then eproj t else if e = 1 then eproj (-t) else 1)).pull (adjacent e) := by
  apply Subtype.ext
  funext i
  cases i with
  | none => exact conjugate_one _
  | some ij =>
    obtain ⟨k,j⟩ := ij
    fin_cases e <;> cases k <;>
      simp [move,moving,Rep.make,Rep.pull,Rep.conjugated,adjacent,undoJ,conjugate_comp]
    fin_cases j <;> simp [singleMove,eproj_flip]

theorem plane_diag_I (B : GeometricBook) (t : ℝ) :
    endPlane B (t,t) = allEnds (cls (B.holonomy.pair (move 1 (eproj t)))) := by
  funext e
  simp only [endPlane,planeReps,allEnds,restrictClass_cls,pull_pair,normalized_end_I]

theorem endPlane_base_in_target [LocPathConnectedSpace (Rep Bool (PS × PS))]
    (B : GeometricBook) (e : End) : endPlane B 0 e ∈ B.target e := by
  have h := congrFun (plane_diag_I B 0) e
  change endPlane B 0 e = _ at h
  rw [h]
  exact B.move_target 1 (eproj 0) e

theorem plane_diag_J (B : GeometricBook) (t : ℝ) :
    endPlane B (t,-t) = allEnds (cls (B.holonomy.pair (move (project J) (eproj t)))) := by
  funext e
  simp only [endPlane,planeReps,allEnds,restrictClass_cls,pull_pair]
  symm
  apply cls_eq.mpr
  refine ⟨(1,undoJ e),?_⟩
  apply Subtype.ext
  funext i
  apply Prod.ext
  · exact one_conjugate _
  · exact congrFun (congrArg Subtype.val (normalized_end_J t e)) i

theorem diagonals_in_image [LocPathConnectedSpace (Rep Page (PS × PS))]
    (B : GeometricBook) (t : ℝ) :
    endPlane B (t,t) ∈ imageEnds B ∧ endPlane B (t,-t) ∈ imageEnds B := by
  constructor
  · rw [plane_diag_I]
    exact mem_image_of_mem _ (B.move_source _ _)
  · rw [plane_diag_J]
    exact mem_image_of_mem _ (B.move_source _ _)

def markedEval (k : Bool) (a : Rep Bool (PS × PS)) : PS :=
  (a.eval (generator (some (k,0)))).2

def endTrace (k : Bool) : ConjClass Bool (PS × PS) → ℂ :=
  Quotient.lift (fun r => squaredTrace (markedEval k r)) (by
    rintro a b ⟨g,he⟩
    subst b
    unfold markedEval
    dsimp only
    rw [eval_conjugated]
    exact (squaredTrace_conjugation g.2 _).symm)

@[simp] theorem endTrace_cls (k : Bool) (r : Rep Bool (PS × PS)) :
    endTrace k (cls r) = squaredTrace (markedEval k r) := rfl

def discrepancy (a : EndClasses) : ℂ := endTrace true (a 0) - endTrace false (a 1)

theorem discrepancy_allEnds (a : ConjClass Page (PS × PS)) :
    discrepancy (allEnds a) = 0 := by
  refine Quotient.inductionOn a ?_
  intro r
  change discrepancy (allEnds (cls r)) = 0
  simp [discrepancy,allEnds,markedEval,Rep.pull,adjacent]

theorem discrepancy_on_image (B : GeometricBook) {a : EndClasses} (h : a ∈ imageEnds B) :
    discrepancy a = 0 := by
  obtain ⟨x,_,rfl⟩ := h
  exact discrepancy_allEnds x

theorem eproj_trace (t : ℝ) :
    squaredTrace (eproj t) = ((Real.exp t : ℂ) + (Real.exp (-t) : ℂ))^2 := by
  simp [eproj,squaredSL,E_val,Matrix.trace_fin_two]

theorem plane_trace0 (B : GeometricBook) (z : ℝ × ℝ) :
    endTrace true (endPlane B z 0) = squaredTrace (eproj z.1) := by
  simp [endPlane,planeReps,markedEval,Rep.pair,Rep.pull,adjacent,move,moving,Rep.make,singleMove]

theorem plane_trace1 (B : GeometricBook) (z : ℝ × ℝ) :
    endTrace false (endPlane B z 1) = squaredTrace (eproj z.2) := by
  simp [endPlane,planeReps,markedEval,Rep.pair,Rep.pull,adjacent,move,moving,Rep.make,singleMove]

theorem discrepancy_axis (B : GeometricBook) (t : ℝ) :
    discrepancy (endPlane B (2*t,0)) =
      ((Real.exp (2*t) : ℂ) - (Real.exp (-(2*t)) : ℂ))^2 := by
  rw [discrepancy,plane_trace0,plane_trace1,eproj_trace,eproj_trace]
  have he : (Real.exp (2*t) : ℂ)*(Real.exp (-(2*t)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  simp only [neg_zero,Real.exp_zero,Complex.ofReal_one]
  linear_combination 4*he

#print axioms diagonals_in_image
#print axioms discrepancy_on_image
#print axioms discrepancy_axis

end
end FGEnds
