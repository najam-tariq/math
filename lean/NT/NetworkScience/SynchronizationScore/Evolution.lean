import NT.NetworkScience.SynchronizationScore.Dissipation
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace DCB
open Finset Set
open scoped BigOperators
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The network vector field is globally bounded and Lipschitz.
The bounds use the sup norm; the energy estimate uses the Euclidean square. -/
theorem fieldLipschitz (ta he : E→V) (ω : V→ℝ) :
    LipschitzWith (4*(Fintype.card E : NNReal)) (field ta he ω) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  push_cast
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun v => ?_)
  have hdrop (e : E) : ‖drop ta he x e-drop ta he y e‖≤2*‖x-y‖ := by
    rw [show drop ta he x e-drop ta he y e=(x-y) (ta e)-(x-y) (he e) by
      simp [drop]; ring]
    have ht := norm_le_pi_norm (x-y) (ta e)
    have hh := norm_le_pi_norm (x-y) (he e)
    exact (norm_sub_le _ _).trans (by linarith only [ht,hh])
  let d (e : E) : ℝ := Real.sin (drop ta he x e)-Real.sin (drop ta he y e)
  have hd (e : E) : ‖d e‖≤2*‖x-y‖ := by
    have h := Real.lipschitzWith_sin.dist_le_mul (drop ta he x e) (drop ta he y e)
    simp only [dist_eq_norm,NNReal.coe_one,one_mul] at h
    exact h.trans (hdrop e)
  change ‖field ta he ω x v-field ta he ω y v‖≤_
  have heq : field ta he ω x v-field ta he ω y v = -(divFlow ta he d v) := by
    have hh : d=(fun e=>Real.sin (drop ta he x e))-(fun e=>Real.sin (drop ta he y e)) := rfl
    rw [hh,divFlow_sub]
    simp [field]
  rw [heq,norm_neg]
  unfold divFlow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : E, 4*‖x-y‖ := by
      refine Finset.sum_le_sum (fun e _ => (norm_sub_le _ _).trans ?_)
      have ht : ‖(if ta e=v then d e else 0)‖≤2*‖x-y‖ := by
        split_ifs
        · exact hd e
        · rw [norm_zero]; positivity
      have hh : ‖(if he e=v then d e else 0)‖≤2*‖x-y‖ := by
        split_ifs
        · exact hd e
        · rw [norm_zero]; positivity
      linarith only [ht,hh]
    _ = _ := by simp; ring

theorem fieldBound (ta he : E→V) (ω p : V→ℝ) :
    ‖field ta he ω p‖≤ ‖ω‖+2*Fintype.card E := by
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun v => ?_)
  unfold divFlow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : E, (2:ℝ) := by
      refine Finset.sum_le_sum (fun e _ => (norm_sub_le _ _).trans ?_)
      have hs : ‖Real.sin (drop ta he p e)‖≤1 := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
      have ht : ‖(if ta e=v then Real.sin (drop ta he p e) else 0)‖≤1 := by
        split_ifs
        · exact hs
        · simp
      have hh : ‖(if he e=v then Real.sin (drop ta he p e) else 0)‖≤1 := by
        split_ifs
        · exact hs
        · simp
      linarith only [ht,hh]
    _ = _ := by simp; ring

def Solves (ta he : E→V) (ω : V→ℝ) (T : ℝ) (u : ℝ→V→ℝ) : Prop :=
  ∀ t∈Icc (0:ℝ) T, HasDerivWithinAt u (field ta he ω (u t)) (Icc 0 T) t

theorem exists_solution (ta he : E→V) (ω p : V→ℝ) {T : ℝ} (hT : 0≤T) :
    ∃ u : ℝ→V→ℝ, u 0=p ∧ Solves ta he ω T u := by
  let L : NNReal := ‖ω‖₊ + 2*(Fintype.card E:NNReal)
  let a : NNReal := L*T.toNNReal
  let t : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have hf : IsPicardLindelof (fun _=>field ta he ω) t p a 0 L
      (4*(Fintype.card E:NNReal)) := by
    constructor
    · exact fun _ _ => (fieldLipschitz ta he ω).lipschitzOnWith
    · exact fun _ _ => continuousOn_const
    · intro _ _ x _
      exact fieldBound ta he ω x
    · change (L:ℝ)*max (T-0) (0-0)≤ (a:ℝ)-0
      simp [a,hT,Real.coe_toNNReal]
  exact hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

#print axioms exists_solution

end
end DCB
