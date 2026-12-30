import Witness.LanfordRealReturnSecants
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Differentiate the checked two-input estimate along an affine chord,
retaining the small common base size in the pointwise tangent error. -/
theorem LanfordBranchSetup.real_nearby_tangent_weak_defect
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) :
    ∃ η>0, ∃ K≥0, ∀ (g h : oldSmoothEvenDirections) (E : ℝ),
      0<E → E≤η → oldDirectionJetNorm 2 g≤E/2 →
      ∀ x∈Icc (-1:ℝ) 1,
        |normalizedRealReturnTangent (F+g.val) h.val x-normalizedRealReturnTangent F h.val x|
          ≤K*E*oldDirectionJetNorm 1 h := by
  obtain ⟨ε,hε,K,hK,hPair⟩ := B.real_return_two_input_remainder 0
  let η := min ε (1/100)
  refine ⟨η,lt_min hε (by norm_num),K,hK,?_⟩
  intro g h E hE hη hg x hx
  let G := F+g.val
  have hgE : oldDirectionJetNorm 2 g≤E := hg.trans (by linarith only [hE])
  have hG := B.branch.smoothF.add g.property.1
  have hS : G 1≠0 := by
    have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by norm_num
    have h := (oldDirectionJetNorm_bound 2 g 0 (by norm_num) 1 h1).trans
      (hgE.trans (hη.trans (min_le_right _ _)))
    rw [iteratedDeriv_zero] at h
    apply ne_of_lt
    change F 1+g.val 1<0
    rw [B.branch.right_endpoint]
    linarith only [B.scale_interval.1,(abs_le.mp h).2]
  let φ := fun t : ℝ => normalizedRealReturn (fun y => G y+t*h.val y) x-
    t*normalizedRealReturnTangent F h.val x
  have htφ : HasDerivAt φ
      (normalizedRealReturnTangent G h.val x-normalizedRealReturnTangent F h.val x) 0 := by
    have ht := normalizedRealReturn_affine_hasDerivAt (x:=x) hS
      (hG.differentiable (by simp [shapeSmoothOrder]) _)
      (hG.differentiable (by simp [shapeSmoothOrder]) _)
      (h.property.1.differentiable (by simp [shapeSmoothOrder]) _)
      (h.property.1.differentiable (by simp [shapeSmoothOrder]) _)
    simpa only [φ,id_eq,one_mul] using
      ht.sub ((hasDerivAt_id (0:ℝ)).mul_const (normalizedRealReturnTangent F h.val x))
  let N := oldDirectionJetNorm 2 h
  let δ := E/(2*(N+1))
  have hN : 0≤N := oldDirectionJetNorm_nonneg _ _
  have hN₁ : 0<2*(N+1) := by linarith only [hN]
  have hδ : 0<δ := div_pos hE hN₁
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, t∈Ioo 0 δ := Ioo_mem_nhdsGT hδ
  apply le_of_tendsto htφ.tendsto_slope_zero_right.abs
  filter_upwards [hb] with t ht
  have htN : |t| * N≤E/2 := by
    rw [abs_of_pos ht.1]
    have ht' := (lt_div_iff₀ hN₁).1 ht.2
    nlinarith only [ht',ht.1]
  have hg0 : FiniteJetBound 2 g.val (Icc (-1:ℝ) 1) (E/2) :=
    (oldDirectionJetNorm_bound 2 g).weaken le_rfl hg
  have hh0 := (oldDirectionJetNorm_bound 2 h).const_mul_real t
  have hAdded : FiniteJetBound 2 (g+t • h).val (Icc (-1:ℝ) 1) E := by
    have hhS : ContDiff ℝ shapeSmoothOrder h.val := h.property.1
    have hh := FiniteJetBound.add g.property.1 (contDiff_const.mul hhS) hg0 hh0
    exact hh.weaken le_rfl (by linarith only [htN])
  have hDiff : (g+t • h).val-g.val = fun x => t*h.val x := by
    funext x
    change g.val x+t*h.val x-g.val x=_
    ring
  have hDirect : FiniteJetBound 1 ((g+t • h).val-g.val) (Icc (-1:ℝ) 1)
      (|t| * oldDirectionJetNorm 1 h) := by
    rw [hDiff]
    exact (oldDirectionJetNorm_bound 1 h).const_mul_real t
  have H := hPair g (g+t • h) E (|t| * oldDirectionJetNorm 1 h)
    ⟨hE.le,hη.trans (min_le_left _ _)⟩ (by positivity [oldDirectionJetNorm_nonneg 1 h])
    (hg0.weaken le_rfl (by linarith only [hE])) hAdded hDirect 0 le_rfl x hx
  rw [iteratedDeriv_zero,hDiff] at H
  have he₀ : φ 0=normalizedRealReturn G x := by simp [φ]
  have heₜ : φ t =
      normalizedRealReturn (F+(g+t • h).val) x-t*normalizedRealReturnTangent F h.val x := by
    have htarg : (fun y => G y+t*h.val y) = F+(g+t • h).val := by
      funext y
      change (F y+g.val y)+t*h.val y=F y+(g.val y+t*h.val y)
      ring
    simp only [φ,htarg]
  have hLin : normalizedRealReturnTangent F (fun x => t*h.val x) x =
      t*normalizedRealReturnTangent F h.val x := by
    change (normalizedRealReturnTangent F (t • h.val)) x=_
    rw [map_smul]
    rfl
  rw [hLin] at H
  change |t⁻¹*(φ (0+t)-φ 0)|≤_
  rw [zero_add,he₀,heₜ,abs_mul,abs_inv]
  have hh : |normalizedRealReturn (F+(g+t • h).val) x-t*normalizedRealReturnTangent F h.val x-
      normalizedRealReturn G x|≤K*E*(|t| * oldDirectionJetNorm 1 h) := by
    convert H using 2
    ring
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
  rw [show K*E*(|t| * oldDirectionJetNorm 1 h)=|t| * (K*E*oldDirectionJetNorm 1 h) by ring,
    ←mul_assoc,inv_mul_cancel₀ (abs_pos.mpr ht.1.ne').ne',one_mul]

#print axioms LanfordBranchSetup.real_nearby_tangent_weak_defect

end
end FeigenbaumTangency
