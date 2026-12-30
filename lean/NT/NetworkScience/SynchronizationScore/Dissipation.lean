import NT.NetworkScience.SynchronizationScore.Coercivity
import NT.NetworkScience.SynchronizationScore.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace DCB
open Finset Set
open scoped BigOperators
noncomputable section

def margin : ℝ := Real.pi/24
def angleWindow : ℝ := 5*Real.pi/12

theorem margin_pos : 0<margin := by unfold margin; positivity

theorem window_cos_pos : 0<Real.cos angleWindow := by
  apply Real.cos_pos_of_mem_Ioo
  unfold angleWindow
  exact ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩

private theorem cos_lower {a : ℝ} (h : a∈Icc (-angleWindow) angleWindow) :
    Real.cos angleWindow≤Real.cos a := by
  rw [←Real.cos_abs a]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) _ (abs_le.mpr h)
  unfold angleWindow
  linarith only [Real.pi_pos]

/-- Strict slope of sine on one common interval away from π/2. -/
theorem sine_work {a b : ℝ} (ha : a∈Icc (-angleWindow) angleWindow)
    (hb : b∈Icc (-angleWindow) angleWindow) :
    Real.cos angleWindow*(a-b)^2≤(Real.sin a-Real.sin b)*(a-b) := by
  let g (x : ℝ) : ℝ := Real.sin x-Real.cos angleWindow*x
  have h (x : ℝ) : HasDerivAt g (Real.cos x-Real.cos angleWindow) x := by
    simpa [g] using (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).const_mul (Real.cos angleWindow))
  have hc : Continuous g := by unfold g; fun_prop
  have hm : MonotoneOn g (Icc (-angleWindow) angleWindow) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
    · exact fun x _ => (h x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(h x).deriv]
      exact sub_nonneg.mpr (cos_lower (interior_subset hx))
  have hs : 0≤(g a-g b)*(a-b) := by
    by_cases hab : a≤b
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm ha hb hab)) (sub_nonpos.mpr hab)
    · have hba := le_of_not_ge hab
      exact mul_nonneg (sub_nonneg.mpr (hm hb ha hba)) (sub_nonneg.mpr hba)
  dsimp [g] at hs
  nlinarith only [hs]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def field (ta he : E→V) (ω : V→ℝ) (p : V→ℝ) : V→ℝ :=
  ω-divFlow ta he (fun e => Real.sin (drop ta he p e))

theorem field_zero_sum (ta he : E→V) (ω p : V→ℝ) (hω : ∑ v,ω v=0) :
    ∑ v,field ta he ω p v=0 := by
  simp [field,Pi.sub_apply,Finset.sum_sub_distrib,hω,zero_sum_divFlow]

theorem point_bound_of_vertexSq (z : V→ℝ) {r : ℝ}
    (hr : 0≤r) (h : vertexSq z≤r^2) (v : V) : |z v|≤r := by
  have hv : (z v)^2≤vertexSq z :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ v)
  exact abs_le_of_sq_le_sq (hv.trans h) hr

theorem angle_of_near {ta he : E→V} {p q : V→ℝ}
    (hp : ∀e, |drop ta he p e|≤Real.pi/3)
    (hnear : vertexSq (q-p)≤margin^2) (e : E) :
    drop ta he q e∈Icc (-angleWindow) angleWindow := by
  have h₁ := point_bound_of_vertexSq _ margin_pos.le hnear (ta e)
  have h₂ := point_bound_of_vertexSq _ margin_pos.le hnear (he e)
  have h := abs_le.mp (hp e)
  have hh := abs_le.mp h₁
  have hh' := abs_le.mp h₂
  have hp₀ : -(angleWindow)≤drop ta he q e := by
    unfold drop margin angleWindow at *
    simp only [Pi.sub_apply] at *
    linarith only [h.1,hh.1,hh'.2]
  have hp₁ : drop ta he q e≤angleWindow := by
    unfold drop margin angleWindow at *
    simp only [Pi.sub_apply] at *
    linarith only [h.2,hh.2,hh'.1]
  exact ⟨hp₀,hp₁⟩

theorem local_work_bound (ta he : E→V) (p q : V→ℝ) (m : ℝ)
    (hz : m*vertexSq (q-p) ≤ edgeSq ta he (q-p))
    (hp : ∀e, |drop ta he p e|≤Real.pi/3) (hnear : vertexSq (q-p)≤margin^2) :
    (∑ v,(q-p) v*field ta he (divFlow ta he (fun e => Real.sin (drop ta he p e))) q v)≤
      -(Real.cos angleWindow*m)*vertexSq (q-p) := by
  let z := q-p
  let g (e : E) := Real.sin (drop ta he q e)-Real.sin (drop ta he p e)
  have hd : field ta he (divFlow ta he (fun e=>Real.sin (drop ta he p e))) q =
      -divFlow ta he g := by
    have h : g=(fun e=>Real.sin (drop ta he q e))-(fun e=>Real.sin (drop ta he p e)) := rfl
    rw [h,divFlow_sub]
    unfold field
    abel
  rw [hd]
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  have hsum : (∑ e,Real.cos angleWindow*(drop ta he z e)^2)≤
      ∑ e,g e*drop ta he z e := by
    apply Finset.sum_le_sum
    intro e _
    have hpa := abs_le.mp (hp e)
    have hpp : drop ta he p e∈Icc (-angleWindow) angleWindow := by
      unfold angleWindow
      exact ⟨by linarith only [hpa.1,Real.pi_pos],by linarith only [hpa.2,Real.pi_pos]⟩
    have hh := sine_work (angle_of_near hp hnear e) hpp
    have hd : drop ta he z e=drop ta he q e-drop ta he p e := by
      dsimp [z]
      rw [drop_sub]
      rfl
    rw [hd]
    exact hh
  have hineq := mul_le_mul_of_nonneg_left hz window_cos_pos.le
  change Real.cos angleWindow*(m*vertexSq z) ≤ Real.cos angleWindow*edgeSq ta he z at hineq
  rw [←Finset.mul_sum] at hsum
  change -(∑ v,z v*divFlow ta he g v)≤-(Real.cos angleWindow*m)*vertexSq z
  rw [incidence_pairing]
  unfold edgeSq at hineq
  nlinarith only [hineq,hsum]

#print axioms local_work_bound

end
end DCB
