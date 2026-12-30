import NT.Optimization.InfiniteReflections.Objective
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace GaoHan

open Filter Set Metric
open scoped ContDiff Topology

noncomputable section

private theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private theorem tiny_local_tilt (L : E →L[ℝ] ℝ) (hL : L≠0) :
    ∃ h : E→ℝ, ContDiff ℝ ∞ h ∧ h 0=0 ∧ (∀ x, ‖x‖=1 → h x=0) ∧
      fderiv ℝ h 0≠0 ∧ (∃ C : ℝ, ∀ x, ‖h x‖≤C) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 h x‖≤(1/8:ℝ) := by
  obtain ⟨η,hη,hc,hs,_,hpeak⟩ :=
    exists_contDiff_tsupport_subset (n:=⊤) (ball_mem_nhds (0:E) (by norm_num : 0<(1/4:ℝ)))
  let u : E→ℝ := fun x=>η x*L x
  have hu : ContDiff ℝ ∞ u := hs.mul L.contDiff
  have hcu : HasCompactSupport u := hc.mul_right
  have hzero : u 0=0 := by simp [u]
  have hunit (x : E) (hx : ‖x‖=1) : u x=0 := by
    have h : η x=0 := by
      by_contra he
      have hp := hη (subset_tsupport _ he)
      rw [mem_ball,dist_zero_right,hx] at hp
      norm_num at hp
    simp [u,h]
  have hderiv : HasFDerivAt u L 0 := by
    have hh := hs.differentiable (by simp)
    have hf := (hh 0).hasFDerivAt.mul L.hasFDerivAt
    simpa [u,hpeak] using hf
  have hBdd : BddAbove (range fun x=>‖iteratedFDeriv ℝ 2 u x‖) := by
    apply (hu.continuous_iteratedFDeriv two_le_smooth).norm.bddAbove_range_of_hasCompactSupport
    exact (hcu.iteratedFDeriv 2).comp_left norm_zero
  obtain ⟨D,hD⟩ := hBdd
  let K := max D 1
  have hK : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  let t : ℝ := (1/8)/K
  have htp : 0<t := div_pos (by norm_num) hK
  let h : E→ℝ := t • u
  refine ⟨h,hu.const_smul t,?_,?_,?_,?_,?_⟩
  · simp [h,hzero]
  · intro x hx
    simp [h,hunit x hx]
  · rw [show fderiv ℝ h 0=t • L from (hderiv.const_smul t).fderiv]
    exact smul_ne_zero htp.ne' hL
  · have hh : BddAbove (range (fun x=>‖h x‖)) :=
      (hu.const_smul t).continuous.norm.bddAbove_range_of_hasCompactSupport ((hcu.smul_left : HasCompactSupport (t • u)).comp_left norm_zero)
    obtain ⟨C,hC⟩ := hh
    exact ⟨C,fun x=>hC (mem_range_self _)⟩
  · intro x
    change ‖iteratedFDeriv ℝ 2 (t • u) x‖≤(1/8:ℝ)
    rw [iteratedFDeriv_const_smul_apply (hu.contDiffAt.of_le two_le_smooth),
      norm_smul,Real.norm_of_nonneg htp.le]
    calc
      _ ≤ t*K := mul_le_mul_of_nonneg_left
        ((hD (mem_range_self x)).trans (le_max_left _ _)) htp.le
      _ = _ := div_mul_cancel₀ _ hK.ne'

/-- The anchor can have a nonzero derivative. The local perturbation
changes no value on the unit sphere or at the anchor. -/
theorem nonstationary_run_of_isolated (w : Word) (hr : recurrent w)
    (hn : nonbacktracking w) (hi : isolatedVisits (departing w)) :
    ∃ f : E→ℝ, ContDiff ℝ ∞ f ∧ StrongConvexOn univ 1 f ∧
      fderiv ℝ f 0≠0 ∧ (∀ c : ℝ, Bornology.IsBounded {x | f x≤c}) ∧
      (∀ n, StrictDirect f (tetra w n) (tetra w (n+1)) (w n)) := by
  let L := innerSL ℝ (vertices 0)
  have hL : L≠0 := by
    intro h
    have ht := DFunLike.congr_fun h (vertices 0)
    have he := initial_regular 0 0
    rw [if_pos rfl] at he
    change inner ℝ (vertices 0) (vertices 0)=0 at ht
    linarith
  obtain ⟨h,hh,h0,hunit,hD,⟨C,hC⟩,hcurv⟩ := tiny_local_tilt L hL
  have hu (n : ℕ) : ‖departing w n‖=1 := tetra_unit w n (w n)
  obtain ⟨a,ha,hapos,g,hg,hg0,hval,hge,hgcurv⟩ := smooth_interpolant (departing w) hu hi
  let G : E→ℝ := (1/2:ℝ) • g + h
  let base (x : E) : ℝ := ‖x‖^2+(1/2:ℝ)*g x
  let f : E→ℝ := base + h
  have hG : ContDiff ℝ ∞ G := (hg.const_smul (1/2:ℝ)).add hh
  have hb : ContDiff ℝ ∞ base := (contDiff_norm_sq ℝ).add (hg.const_smul (1/2:ℝ))
  have hb0 : base 0=0 := by simp [base,hg0]
  have hbase_nonneg (x : E) : 0≤base x := by
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hge x))
  have hbase_min : IsLocalMin base 0 :=
    Filter.Eventually.of_forall (fun x=>by rw [hb0]; exact hbase_nonneg x)
  have h0D : fderiv ℝ base 0=0 := hbase_min.fderiv_eq_zero
  have hD' : fderiv ℝ f 0≠0 := by
    unfold f
    rw [fderiv_add ((hb.differentiable (by norm_num)) _) ((hh.differentiable (by norm_num)) _),h0D,zero_add]
    exact hD
  have hsmall (x : E) : ‖iteratedFDeriv ℝ 2 G x‖≤(1/4:ℝ) := by
    have hk : ContDiff ℝ ∞ ((1/2:ℝ) • g : E → ℝ) := hg.const_smul (1/2:ℝ)
    have he := iteratedFDeriv_add_apply (hk.contDiffAt.of_le two_le_smooth)
      (hh.contDiffAt.of_le two_le_smooth) (x:=x)
    change ‖iteratedFDeriv ℝ 2 (((1/2:ℝ) • g) + h) x‖≤(1/4:ℝ)
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le two_le_smooth),
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith [hgcurv x,hcurv x]
  have heF : f=(fun x=>‖x‖^2+G x) := by funext x; simp [f,base,G,Pi.smul_apply]; ring
  have hcost (n : ℕ) : f (departing w n)=1+a n/2 := by
    simp [f,base,hu,hval,hunit]
    ring
  have hcost0 : f 0=0 := by simp [f,hb0,h0]
  refine ⟨f,hb.add hh,heF.symm ▸ small_curvature_strong_convex G hG hsmall,hD',?_,?_⟩
  · intro c
    apply (Metric.isBounded_closedBall (x:=0)).subset
    intro x hx
    change ‖x‖^2+(1/2:ℝ)*g x+h x ≤ c at hx
    have hnorm : -(h x) ≤ C := (neg_le_abs _).trans (by simpa using hC x)
    have hs₀ : ‖x‖^2 ≤ c+C := by linarith [hge x]
    have hs := hs₀.trans (le_max_left (c+C) (0:ℝ))
    rw [←Real.sq_sqrt (le_max_right (c+C) 0)] at hs
    exact Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 hs)
  · exact strict_direct_every_step hr hn f (fun n=>a n/2)
      (fun n m hm=>(div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr (ha hm))
      (fun n=>div_pos (hapos n) (by norm_num)) hcost0 hcost

#print axioms nonstationary_run_of_isolated

end
end GaoHan
