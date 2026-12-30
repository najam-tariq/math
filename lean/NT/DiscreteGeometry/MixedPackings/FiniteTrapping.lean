import NT.DiscreteGeometry.MixedPackings.FiniteRigidity

open Set Filter Real
open scoped Topology BigOperators

namespace TSStack
noncomputable section

abbrev Displacements (U : Finset Index) := ↥U → Point

open scoped Classical in
def extendDisplacement (U : Finset Index) (v : Displacements U) (p : Index) : Point :=
  if h : p∈U then v ⟨p,h⟩ else 0

theorem extendDisplacement_apply (U : Finset Index) (v : Displacements U) (p : ↥U) :
    extendDisplacement U v p=v p := by
  simp [extendDisplacement,p.2]

theorem extendDisplacement_supported (U : Finset Index) (v : Displacements U) :
    Supported (extendDisplacement U v) := by
  apply U.finite_toSet.subset
  intro p hp
  by_contra hn
  change p ∉ U at hn
  exact hp (dif_neg hn)

theorem extendDisplacement_smul (U : Finset Index) (v : Displacements U)
    (t : ℝ) (p : Index) :
    extendDisplacement U (t • v) p=t • extendDisplacement U v p := by
  classical
  by_cases h : p∈U <;> simp [extendDisplacement,h]

theorem extendDisplacement_continuous (U : Finset Index) (p : Index) :
    Continuous (fun v : Displacements U => extendDisplacement U v p) := by
  classical
  by_cases h : p∈U
  · simpa only [extendDisplacement,dif_pos h] using
      (continuous_apply (⟨p,h⟩ : ↥U) : Continuous (fun v : Displacements U => v ⟨p,h⟩))
  · simp only [extendDisplacement,dif_neg h]
    exact continuous_const

@[fun_prop] theorem dot4_continuous (p : Point) : Continuous (dot4 p) := by
  unfold dot4 dot3
  apply Continuous.add _ (continuous_const.mul continuous_snd)
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul
    ((continuous_apply i).comp continuous_fst))

@[fun_prop] theorem distSq_zero_continuous : Continuous (distSq 0) := by
  have h : distSq 0 = fun p : Point => (∑ i, (p.1 i)^2)+p.2^2 := by
    funext p
    simp [distSq,sqr]
  rw [h]
  exact (continuous_finset_sum _ (fun i _ => ((continuous_apply i).comp continuous_fst).pow 2)).add
    (continuous_snd.pow 2)

theorem distSq_expand (p q a b : Point) (t : ℝ) :
    distSq (p+t • a) (q+t • b) =
      distSq p q+2*t*dot4 (q-p) (b-a)+t^2*distSq 0 (b-a) := by
  simp [distSq,dot4,dot3,sqr,Fin.sum_univ_three,
    Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,Pi.sub_apply]
  ring

namespace Stacking

variable (S : Stacking)

def FeasibleDisplacement {U : Finset Index} (v : Displacements U) : Prop :=
  ∀ p q : Index, p≠q → 2 ≤ distSq
    (S.center p+extendDisplacement U v p) (S.center q+extendDisplacement U v q)

/-- For each prescribed finite moving set, a whole neighborhood of the
initial configuration contains no other nonoverlapping configuration
with all remaining centers fixed. The compactness argument uses the
actual nonlinear squared-distance inequalities. -/
theorem finite_set_isolated (U : Finset Index) :
    ∃ δ : ℝ, 0<δ ∧ ∀ v : Displacements U, ‖v‖<δ → S.FeasibleDisplacement v → v=0 := by
  classical
  by_contra! h
  have he (n : ℕ) : ∃ v : Displacements U, ‖v‖<((n:ℝ)+1)⁻¹ ∧ S.FeasibleDisplacement v ∧ v≠0 :=
    h _ (by positivity)
  choose v hsmall hfeas hv using he
  let t (n : ℕ) := ‖v n‖
  let g (n : ℕ) : Displacements U := (t n)⁻¹ • v n
  have ht (n : ℕ) : 0<t n := norm_pos_iff.mpr (hv n)
  have hgn (n : ℕ) : ‖g n‖=1 := by
    change ‖(t n)⁻¹ • v n‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ht n))]
    change (t n)⁻¹*(t n)=1
    exact inv_mul_cancel₀ (ht n).ne'
  have hg (n : ℕ) : g n ∈ Metric.sphere (0 : Displacements U) 1 := by
    simpa [Metric.mem_sphere,dist_eq_norm] using hgn n
  obtain ⟨u,hu,φ,hφ,hlim⟩ := (isCompact_sphere (0 : Displacements U) 1).isSeqCompact hg
  have ht0 : Tendsto t atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (ht n).le) (fun n => (hsmall n).le)
    have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) hcast
    exact (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hadd
  have hv_eq (n : ℕ) : v n=t n • g n := by
    change _=t n • ((t n)⁻¹ • v n)
    rw [smul_smul,mul_inv_cancel₀ (ht n).ne',one_smul]
  have huF : S.ContactFeasible (extendDisplacement U u) := by
    intro p q hc
    have hpq : p≠q := by
      rintro rfl
      norm_num [distSq,sqr] at hc
    let D (w : Displacements U) : Point := extendDisplacement U w q-extendDisplacement U w p
    let G (w : Displacements U) := dot4 (S.center q-S.center p) (D w)
    let J (w : Displacements U) := distSq 0 (D w)
    have hD : Continuous D := (extendDisplacement_continuous U q).sub (extendDisplacement_continuous U p)
    have hG : Continuous G := (dot4_continuous _).comp hD
    have hJ : Continuous J := distSq_zero_continuous.comp hD
    have hI (n : ℕ) : 0≤2*G (g n)+t n*J (g n) := by
      have hn := hfeas n p q hpq
      have hvp (j : Index) : extendDisplacement U (v n) j =
          t n • extendDisplacement U (g n) j :=
        (congrArg (fun x => extendDisplacement U x j) (hv_eq n)).trans
          (extendDisplacement_smul U (g n) (t n) j)
      rw [hvp p,hvp q,distSq_expand,hc] at hn
      exact (mul_nonneg_iff_of_pos_left (ht n)).mp
        (show 0≤t n*(2*G (g n)+t n*J (g n)) from by dsimp [G,J,D]; nlinarith only [hn])
    have he := ((hG.continuousAt.tendsto.comp hlim).const_mul 2).add
      ((ht0.comp hφ.tendsto_atTop).mul (hJ.continuousAt.tendsto.comp hlim))
    have hn := le_of_tendsto_of_tendsto' tendsto_const_nhds he (fun n => hI (φ n))
    change (0:ℝ)≤2*G u+0*J u at hn
    change 0≤G u
    linarith only [hn]
  have he := S.finite_support_rigid _ (extendDisplacement_supported U u) huF
  have hzero : u=0 := by
    funext p
    have h := congrFun he p.val
    rw [extendDisplacement_apply] at h
    exact h
  have hnorm : ‖u‖=1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hu
  rw [hzero,norm_zero] at hnorm
  norm_num at hnorm

end Stacking

#print axioms Stacking.finite_set_isolated

end
end TSStack
