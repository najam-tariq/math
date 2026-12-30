import NT.DynamicalSystems.BasinCrisis.ReferenceCenterNorm
import Mathlib.Topology.MetricSpace.Contracting

namespace BasinCrisis

open Set Function Filter Real
open scoped Topology BoundedContinuousFunction NNReal

noncomputable section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def centerSlopeStep (a : ℝ) (b : Z→L[ℝ] ℝ) (c : Z) (d : Z→L[ℝ] Z)
    (s : Z→L[ℝ] ℝ) : Z→L[ℝ] ℝ :=
  (a-s c)⁻¹ • (s.comp d-b)

private theorem slope_denominator {a B : ℝ} {c : Z} {s : Z→L[ℝ] ℝ}
    (hB : 0≤B) (ha : 8*(B+1)≤a) (hc : ‖c‖≤B) (hs : ‖s‖≤1) :
    0 < a-s c ∧ B*(a-s c)⁻¹≤1/4 := by
  have hsc : |s c|≤B := by
    have h := s.le_opNorm c
    rw [Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul hs hc (norm_nonneg c) zero_le_one).trans_eq (one_mul B))
  have hden : 4*B+1≤a-s c := by linarith only [ha,hB,(abs_le.mp hsc).2]
  have hpos : 0 < a-s c := by linarith only [hden,hB]
  refine ⟨hpos,?_⟩
  rw [←div_eq_mul_inv,div_le_iff₀ hpos]
  linarith only [hden]

/-- The backward graph update stays in the unit ball. -/
theorem centerSlopeStep_norm_le_one {a B : ℝ} {b : Z→L[ℝ] ℝ} {c : Z} {d : Z→L[ℝ] Z}
    (hB : 0≤B) (ha : 8*(B+1)≤a) (hb : ‖b‖≤B) (hc : ‖c‖≤B) (hd : ‖d‖≤B)
    {s : Z→L[ℝ] ℝ} (hs : ‖s‖≤1) :
    ‖centerSlopeStep a b c d s‖≤1 := by
  obtain ⟨hp,hD⟩ := slope_denominator hB ha hc hs
  have hn : ‖s.comp d-b‖≤2*B := by
    have h := (norm_sub_le (s.comp d) b).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le s d) hb)
    exact h.trans (by nlinarith only [mul_le_mul hs hd (norm_nonneg d) zero_le_one])
  unfold centerSlopeStep
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hp.le)).trans (by nlinarith only [hD])

/-- Uniform contraction of the inverse center graph transform.
The two contributions are at most one quarter and one eighth
of the difference of the input slopes. -/
theorem centerSlopeStep_contraction {a B : ℝ} {b : Z→L[ℝ] ℝ} {c : Z} {d : Z→L[ℝ] Z}
    (hB : 0≤B) (ha : 8*(B+1)≤a) (hb : ‖b‖≤B) (hc : ‖c‖≤B) (hd : ‖d‖≤B)
    {p q : Z→L[ℝ] ℝ} (hp : ‖p‖≤1) (hq : ‖q‖≤1) :
    ‖centerSlopeStep a b c d p-centerSlopeStep a b c d q‖≤(1/2)*‖p-q‖ := by
  obtain ⟨hP,hP'⟩ := slope_denominator hB ha hc hp
  obtain ⟨hQ,hQ'⟩ := slope_denominator hB ha hc hq
  let u := (a-p c)⁻¹
  let v := (a-q c)⁻¹
  let U := p.comp d-b
  let V := q.comp d-b
  have hu : 0≤u := inv_nonneg.mpr hP.le
  have hv : 0≤v := inv_nonneg.mpr hQ.le
  have hnum : ‖U-V‖≤‖p-q‖*B := by
    have he : U-V=(p-q).comp d := by ext z; simp [U,V]
    rw [he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have hvnum : ‖V‖≤2*B := by
    have h := (norm_sub_le (q.comp d) b).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) hb)
    exact h.trans (by nlinarith only [mul_le_mul hq hd (norm_nonneg d) zero_le_one])
  have hInvEq : u-v=u*v*((p-q) c) := by
    dsimp [u,v]
    field_simp [hP.ne',hQ.ne']
    <;> ring
  have hInv : |u-v|≤u*v*(‖p-q‖*B) := by
    have h := (p-q).le_opNorm c
    rw [Real.norm_eq_abs] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
    rw [hInvEq,abs_mul,abs_of_nonneg (mul_nonneg hu hv)]
    exact mul_le_mul_of_nonneg_left h' (mul_nonneg hu hv)
  change ‖u • U-v • V‖≤_
  have he : u • U-v • V=u • (U-V)+(u-v) • V := by simp only [smul_sub,sub_smul]; abel
  rw [he]
  calc
    _ ≤ ‖u • (U-V)‖+‖(u-v) • V‖ := norm_add_le _ _
    _ ≤ u*(‖p-q‖*B)+(u*v*(‖p-q‖*B))*(2*B) := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu]
      exact add_le_add (mul_le_mul_of_nonneg_left hnum hu)
        (mul_le_mul hInv hvnum (norm_nonneg _) (mul_nonneg (mul_nonneg hu hv)
          (mul_nonneg (norm_nonneg _) hB)))
    _ = (B*u+2*(B*u)*(B*v))*‖p-q‖ := by ring
    _ ≤ (1/2)*‖p-q‖ := by
      have hMul := mul_le_mul hP' hQ' (mul_nonneg hB hv) (by norm_num : (0:ℝ)≤1/4)
      exact mul_le_mul_of_nonneg_right (by linarith only [hP',hMul]) (norm_nonneg _)

def centerForwardBlock (c : Z) (d : Z→L[ℝ] Z) (s : Z→L[ℝ] ℝ) : Z→L[ℝ] Z :=
  d+s.smulRight c

theorem centerSlopeStep_graph_eq {a : ℝ} {b : Z→L[ℝ] ℝ} {c : Z} {d : Z→L[ℝ] Z}
    {p q : Z→L[ℝ] ℝ} (hden : a-q c≠0) (hp : p=centerSlopeStep a b c d q) :
    a • p+b=q.comp (centerForwardBlock c d p) := by
  have he : (a-q c) • p=q.comp d-b := by
    rw [hp,centerSlopeStep,smul_smul,mul_inv_cancel₀ hden,one_smul]
  apply ContinuousLinearMap.ext
  intro z
  have h := congrArg (fun t : Z→L[ℝ] ℝ => t z) he
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply] at h
  simp only [centerForwardBlock,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul]
  linarith only [h]

section

variable {X : Type*} [TopologicalSpace X] [CompleteSpace Z]

/-- The dominated center plane is the graph of a continuous
slope. If the top-right derivative block is `ρ`-small, the
slope has uniform norm at most `2ρ`. -/
theorem exists_dominated_center_graph (F : X→X) (hF : Continuous F)
    (a : X→ℝ) (b : X→Z→L[ℝ] ℝ) (c : X→Z) (d : X→Z→L[ℝ] Z)
    (haC : Continuous a) (hbC : Continuous b) (hcC : Continuous c) (hdC : Continuous d)
    {B ρ : ℝ} (hB : 0≤B) (hρ : 0≤ρ) (hρB : ρ≤B)
    (ha : ∀ x, 8*(B+1)≤a x) (hb : ∀ x, ‖b x‖≤ρ) (hc : ∀ x, ‖c x‖≤B) (hd : ∀ x, ‖d x‖≤B) :
    ∃ s : X →ᵇ (Z→L[ℝ] ℝ), ‖s‖≤1 ∧ ‖s‖≤2*ρ ∧
      (∀ x, a x • s x+b x=(s (F x)).comp (centerForwardBlock (c x) (d x) (s x))) := by
  let Y := X →ᵇ (Z→L[ℝ] ℝ)
  let S : Set Y := Metric.closedBall 0 1
  let g (s : Y) (x : X) := centerSlopeStep (a x) (b x) (c x) (d x) (s (F x))
  have hB' (x : X) : ‖b x‖≤B := (hb x).trans hρB
  have hNorm (s : S) : ‖s.val‖≤1 := by
    simpa only [S,Metric.mem_closedBall,_root_.dist_zero_right] using s.property
  have hV (s : S) (x : X) : ‖s.val (F x)‖≤1 :=
    (s.val.norm_coe_le_norm (F x)).trans (hNorm s)
  have hG (s : S) : Continuous (g s.val) := by
    have hS : Continuous (fun x => s.val (F x)) := s.val.continuous.comp hF
    have hInv : Continuous (fun x => (a x-s.val (F x) (c x))⁻¹) :=
      (haC.sub (hS.clm_apply hcC)).inv₀ (fun x =>
        (slope_denominator hB (ha x) (hc x) (hV s x)).1.ne')
    exact hInv.smul ((hS.clm_comp hdC).sub hbC)
  have hBound (s : S) (x : X) : ‖g s.val x‖≤1 :=
    centerSlopeStep_norm_le_one hB (ha x) (hB' x) (hc x) (hd x) (hV s x)
  let G (s : S) : Y := BoundedContinuousFunction.ofNormedAddCommGroup (g s.val) (hG s) 1 (hBound s)
  let update (s : S) : S := ⟨G s,by
    change dist (G s) 0≤1
    apply (BoundedContinuousFunction.dist_le (by norm_num : (0:ℝ)≤1)).2
    intro x
    change dist (g s.val x) (0:Z→L[ℝ] ℝ)≤1
    simpa only [_root_.dist_zero_right] using hBound s x⟩
  have hCon : ContractingWith (1/2:ℝ≥0) update := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    change dist (G p) (G q)≤((1/2:ℝ≥0):ℝ)*dist p.val q.val
    apply (BoundedContinuousFunction.dist_le (by positivity)).2
    intro x
    change dist (g p.val x) (g q.val x)≤_
    have hh := centerSlopeStep_contraction hB (ha x) (hB' x) (hc x) (hd x) (hV p x) (hV q x)
    have he : dist (g p.val x) (g q.val x)≤(1/2:ℝ)*dist (p.val (F x)) (q.val (F x)) := by
      simpa only [_root_.dist_eq_norm,g] using hh
    exact he.trans (by
      simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
        mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist (f:=p.val) (g:=q.val) (F x))
          (by positivity : 0≤(1/2:ℝ)))
  letI : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let s₀ : S := ⟨0,by simp [S]⟩
  obtain ⟨s,hs,_⟩ := hCon.exists_fixedPoint s₀ (edist_ne_top _ _)
  have hEq (x : X) : s.val x=g s.val x := by
    have h := congrArg (fun u : S => u.val x) hs
    exact h.symm
  have hSmall : ‖s.val‖≤2*ρ := by
    have h := (BoundedContinuousFunction.norm_le (show 0≤(1/2:ℝ)*‖s.val‖+ρ by positivity)).mpr
      (fun x => by
        have h1 := centerSlopeStep_contraction hB (ha x) (hB' x) (hc x) (hd x) (hV s x) (show ‖(0:Z→L[ℝ] ℝ)‖≤1 by simp)
        have ha₀ : 1≤a x := by linarith only [ha x,hB]
        have ha' : 0 < a x := zero_lt_one.trans_le ha₀
        have h0 : ‖centerSlopeStep (a x) (b x) (c x) (d x) 0‖≤ρ := by
          unfold centerSlopeStep
          simp only [ContinuousLinearMap.zero_apply,sub_zero,ContinuousLinearMap.zero_comp,zero_sub,norm_smul,
            norm_neg,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha')]
          exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ ha').mpr ha₀) |>.trans (hb x)
        rw [hEq x]
        change ‖centerSlopeStep (a x) (b x) (c x) (d x) (s.val (F x))‖≤_
        calc
          _ ≤ ‖centerSlopeStep (a x) (b x) (c x) (d x) (s.val (F x))-
            centerSlopeStep (a x) (b x) (c x) (d x) 0‖+‖centerSlopeStep (a x) (b x) (c x) (d x) 0‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ (1/2:ℝ)*‖s.val‖+ρ := add_le_add
            (h1.trans (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left (s.val.norm_coe_le_norm (F x)) (by norm_num))) h0)
    linarith only [h]
  refine ⟨s.val,hNorm s,hSmall,fun x => ?_⟩
  exact centerSlopeStep_graph_eq (slope_denominator hB (ha x) (hc x) (hV s x)).1.ne' (hEq x)

end

#print axioms centerSlopeStep_contraction
#print axioms centerSlopeStep_graph_eq
#print axioms exists_dominated_center_graph

end
end BasinCrisis
