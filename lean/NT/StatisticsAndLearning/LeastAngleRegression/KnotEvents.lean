import NT.StatisticsAndLearning.LeastAngleRegression.SelectExact

namespace LastLasso

open Finset Set Filter MeasureTheory
open scoped BigOperators

noncomputable section

def gramLinear : Four →ₗ[ℝ] Four where
  toFun := gramMul
  map_add' x y := by
    funext i
    fin_cases i <;> simp [gramMul] <;> ring
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [gramMul,Pi.smul_apply,smul_eq_mul] <;> ring

private def activeRow (p : Signature) (i : Fin 4) : Four →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (principalLinear (mask p))

private def inactiveRow (p : Signature) (i : Fin 4) : Four →ₗ[ℝ] ℝ :=
  LinearMap.proj i - (LinearMap.proj i).comp (gramLinear.comp (principalLinear (mask p)))

private def boundaryRow (p : Signature) (i : Fin 4) (side : Bool) : Four →ₗ[ℝ] ℝ :=
  match p i with
  | none => if side then inactiveRow p i else -inactiveRow p i
  | some true => -activeRow p i
  | some false => activeRow p i

private theorem activeRow_apply (p : Signature) (i : Fin 4) (t : Four) :
    activeRow p i t=principal (mask p) t i := rfl

private theorem inactiveRow_apply (p : Signature) (i : Fin 4) (t : Four) :
    inactiveRow p i t=t i-gramMul (principal (mask p) t) i := rfl

private theorem boundaryRow_apply (p : Signature) (i : Fin 4) (side : Bool) (t : Four) :
    boundaryRow p i side t=intercept p i side t := by
  rcases e : p i with _ | b
  · cases side <;> simp [boundaryRow,intercept,e,inactiveRow_apply]
  · cases b <;> simp [boundaryRow,intercept,e,activeRow_apply]

private theorem principal_single_on {S : Finset (Fin 4)} {i : Fin 4} (hi : i∈S) :
    principal S (gramMul (Pi.single i 1))=Pi.single i 1 := by
  refine principal_unique (principal_solves _ _) ⟨fun _ _ => rfl,fun j hj => ?_⟩
  have hji : j≠i := by intro he; subst j; exact hj hi
  exact (Pi.single_eq_of_ne hji _ : (Pi.single i (1:ℝ) : Four) j=0)

private theorem principal_single_off {S : Finset (Fin 4)} {i : Fin 4} (hi : i∉S) :
    principal S (Pi.single i 1)=0 := by
  refine principal_unique (principal_solves _ _) ⟨fun j hj => ?_,fun _ _ => rfl⟩
  have hji : j≠i := by intro he; subst j; exact hi hj
  rw [show (Pi.single i (1:ℝ) : Four) j=0 from Pi.single_eq_of_ne hji _]
  fin_cases j <;> simp [gramMul]

private theorem gram_zero : gramMul 0=0 := gramLinear.map_zero

/-- A score perturbation can isolate any branch boundary, including
the residual coordinates that determine entries of inactive columns. -/
private theorem isolate_boundary (p : Signature) (i : Fin 4) :
    ∃ t : Four, (∀ side, (boundaryRow p i side t) ≠ 0) ∧
      ∀ j, j≠i → ∀ side, boundaryRow p j side t=0 := by
  by_cases h : i∈mask p
  · refine ⟨gramMul (Pi.single i 1),?_,?_⟩
    · intro side
      have hi := (mem_mask.mp h)
      have hval := principal_single_on h
      rcases e : p i with _ | b
      · exact (hi e).elim
      · cases b <;> simp [boundaryRow,e,activeRow_apply,hval]
    · intro j hj side
      have hval := principal_single_on h
      rcases e : p j with _ | b
      · cases side <;> simp [boundaryRow,e,inactiveRow_apply,hval]
      · cases b <;> simp [boundaryRow,e,activeRow_apply,hval,Pi.single_eq_of_ne hj]
  · refine ⟨Pi.single i 1,?_,?_⟩
    · intro side
      have hi : p i=none := by by_contra hn; exact h (mem_mask.mpr hn)
      have hval := principal_single_off h
      cases side <;> simp [boundaryRow,hi,inactiveRow_apply,hval,gram_zero]
    · intro j hj side
      have hval := principal_single_off h
      rcases e : p j with _ | b
      · cases side <;>
          simp [boundaryRow,e,inactiveRow_apply,hval,Pi.single_eq_of_ne hj,gram_zero]
      · cases b <;> simp [boundaryRow,e,activeRow_apply,hval]

private def eventResponse (p : Signature) (i : Fin 4) (side : Bool) : Five →ₗ[ℝ] ℝ :=
  (boundaryRow p i side).comp scoreLinear

private theorem eventResponse_apply (p : Signature) (i : Fin 4) (side : Bool) (y : Five) :
    eventResponse p i side y=intercept p i side (scores y) :=
  boundaryRow_apply p i side (scores y)

private theorem eventResponse_nonzero (p : Signature) (i : Fin 4) (side : Bool) :
    eventResponse p i side≠0 := by
  obtain ⟨t,ht,_⟩ := isolate_boundary p i
  obtain ⟨y,hy⟩ := score_surjective t
  intro h
  have he := congrArg (fun L : Five→ₗ[ℝ] ℝ => L y) h
  change boundaryRow p i side (scores y)=0 at he
  rw [hy] at he
  exact ht side he

private def coincidence (p : Signature) (i j : Fin 4) (side other : Bool) : Five →ₗ[ℝ] ℝ :=
  if slope p j other=0 then eventResponse p j other
  else slope p j other • eventResponse p i side - slope p i side • eventResponse p j other

private theorem coincidence_nonzero (p : Signature) {i j : Fin 4} (hij : i≠j) (side other : Bool) :
    coincidence p i j side other≠0 := by
  unfold coincidence
  split
  · exact eventResponse_nonzero _ _ _
  · rename_i h
    obtain ⟨t,hi,hj⟩ := isolate_boundary p i
    obtain ⟨y,hy⟩ := score_surjective t
    intro he
    have hv := congrArg (fun L : Five→ₗ[ℝ] ℝ => L y) he
    change slope p j other * boundaryRow p i side (scores y) -
      slope p i side * boundaryRow p j other (scores y)=0 at hv
    rw [hy,hj j hij.symm other,mul_zero,sub_zero] at hv
    exact (mul_ne_zero h (hi side)) hv

private theorem coincidence_of_events {p : Signature} {i j : Fin 4} {side other : Bool}
    {y : Five} {lam : ℝ}
    (hi : intercept p i side (scores y)=lam*slope p i side)
    (hj : intercept p j other (scores y)=lam*slope p j other) :
    coincidence p i j side other y=0 := by
  unfold coincidence
  split
  · rename_i h
    simpa [eventResponse_apply,h] using hj
  · change slope p j other * eventResponse p i side y -
      slope p i side * eventResponse p j other y=0
    rw [eventResponse_apply,eventResponse_apply,hi,hj]
    ring

/-- At any branch and any penalty, two distinct predictor coordinates
cannot both be on the boundary. This includes entry and exit events. -/
def DistinctKnotEvents (y : Five) : Prop :=
  ∀ (p : Signature) {i j : Fin 4}, i≠j → ∀ (side other : Bool) (lam : ℝ),
    intercept p i side (scores y)=lam*slope p i side →
    intercept p j other (scores y)≠lam*slope p j other

theorem distinctKnotEvents_ae {σ : ℝ} (hσ : 0<σ) :
    ∀ᵐ z ∂gaussianNoise, DistinctKnotEvents (shifted σ z) := by
  have h : ∀ᵐ z ∂gaussianNoise, ∀ (p : Signature) (i j : Fin 4) (side other : Bool),
      i≠j → coincidence p i j side other (shifted σ z)≠0 := by
    simp only [ae_all_iff]
    intro p i j side other hij
    exact proper_linear_ae (coincidence_nonzero p hij side other) hσ
  filter_upwards [h] with z hz
  intro p i j hij side other lam hi hj
  exact hz p i j side other hij (coincidence_of_events hi hj)

/-- At a positive penalty the two opposite inactive residual boundaries
of a single predictor cannot coincide either. -/
theorem inactive_boundaries_disjoint {p : Signature} {i : Fin 4} {t : Four} {lam : ℝ}
    (hi : p i=none) (hpos : 0<lam)
    (htrue : intercept p i true t=lam*slope p i true) :
    intercept p i false t≠lam*slope p i false := by
  intro hfalse
  simp [intercept,slope,hi] at htrue hfalse
  linarith only [htrue,hfalse,hpos]

#print axioms distinctKnotEvents_ae
#print axioms inactive_boundaries_disjoint

end
end LastLasso
