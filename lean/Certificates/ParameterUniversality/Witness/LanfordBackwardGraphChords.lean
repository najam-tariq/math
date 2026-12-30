import Witness.LanfordQuantitativeChart

namespace FeigenbaumTangency

open Filter
open scoped Topology

/-- A backward graph has a quadratic chord bound if the nonlinear
stable remainder has a first-order Lipschitz constant proportional
to the radius. No differentiability of the graph is assumed. -/
theorem backward_graph_chord_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ H : ℝ → E} {b : ℝ → ℝ} {B : E →L[ℝ] E} {r ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : ‖B‖ ≤ ρ) (hC : 0 ≤ C)
    (hStay : ∀ x, |x|≤r → |b x|≤|x|)
    (hInv : ∀ x y, |x|≤r → |y|≤r → |b x-b y|≤|x-y|)
    (hψ : ∀ x y, |x|≤r → |y|≤r → ‖ψ x-ψ y‖≤|x-y|)
    (hRec : ∀ x, |x|≤r → ψ x=B (ψ (b x))+H (b x))
    (hH : ∀ x y, |x|≤r → |y|≤r → ‖H x-H y‖≤C*max |x| |y| *|x-y|)
    {x y : ℝ} (hx : |x|≤r) (hy : |y|≤r) :
    ‖ψ x-ψ y‖≤(C/(1-ρ))*max |x| |y| *|x-y| := by
  let M := max |x| |y|
  let D := |x-y|
  let A := (C/(1-ρ))*M*D
  have hM : 0≤M := (abs_nonneg x).trans (le_max_left _ _)
  have hA : 0≤A := mul_nonneg (mul_nonneg (div_nonneg hC (sub_nonneg.mpr hρ1.le)) hM) (abs_nonneg _)
  have hAeq : (1-ρ)*A=C*M*D := by
    dsimp only [A]
    have hh : 1-ρ≠0 := (sub_pos.mpr hρ1).ne'
    field_simp [hh]
  have hBounds (n : ℕ) : |(b^[n]) x|≤|x| ∧ |(b^[n]) y|≤|y| ∧
      |(b^[n]) x-(b^[n]) y|≤D := by
    induction n with
    | zero => exact ⟨le_rfl,le_rfl,le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨(hStay _ (ih.1.trans hx)).trans ih.1,
        (hStay _ (ih.2.1.trans hy)).trans ih.2.1,
        (hInv _ _ (ih.1.trans hx) (ih.2.1.trans hy)).trans ih.2.2⟩
  let F := fun n : ℕ => ‖ψ ((b^[n]) x)-ψ ((b^[n]) y)‖
  have hRec' (n : ℕ) : F n≤ρ*F (n+1)+C*M*D := by
    have hn := hBounds n
    have hn' := hBounds (n+1)
    have hx' : |(b^[n+1]) x|≤r := hn'.1.trans hx
    have hy' : |(b^[n+1]) y|≤r := hn'.2.1.trans hy
    have hHM : max |(b^[n+1]) x| |(b^[n+1]) y|≤M := max_le_max hn'.1 hn'.2.1
    have hb := hH _ _ hx' hy'
    have hH' := hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hHM hC) hn'.2.2
      (abs_nonneg _) (mul_nonneg hC hM))
    change ‖ψ ((b^[n]) x)-ψ ((b^[n]) y)‖≤_
    rw [hRec _ (hn.1.trans hx),hRec _ (hn.2.1.trans hy),add_sub_add_comm,←map_sub,
      ←Function.iterate_succ_apply' b n x,←Function.iterate_succ_apply' b n y]
    exact (norm_add_le _ _).trans (add_le_add
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) hH')
  have hInd (j n : ℕ) : F n≤A+ρ^j*D := by
    induction j generalizing n with
    | zero =>
      have hn := hBounds n
      simpa only [pow_zero,one_mul] using
        ((hψ _ _ (hn.1.trans hx) (hn.2.1.trans hy)).trans hn.2.2).trans (le_add_of_nonneg_left hA)
    | succ j ih =>
      have hh := (hRec' n).trans (add_le_add (mul_le_mul_of_nonneg_left (ih (n+1)) hρ) le_rfl)
      rw [←hAeq] at hh
      exact hh.trans_eq (by rw [pow_succ]; ring)
  have hLim : Tendsto (fun n : ℕ => A+ρ^n*D) atTop (𝓝 A) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hρ])
    simpa only [zero_mul,add_zero] using (h.mul_const D).const_add A
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    (Eventually.of_forall (fun j => hInd j 0))

#print axioms backward_graph_chord_bound

end FeigenbaumTangency
