import NT.DiscreteGeometry.MixedPackings.PeriodicInfinitesimal
import NT.DiscreteGeometry.MixedPackings.FiniteTrapping
import NT.DiscreteGeometry.MixedPackings.AffineCone
import NT.DiscreteGeometry.MixedPackings.DeterminantTangent

open Set Finset Filter Real
open scoped Topology

namespace TSStack
noncomputable section

/-- A closed homogeneous gauge with trivial first-order kernel rules
out every sufficiently small genuinely feasible nonzero deformation.
The volume constraint is the actual determinant inequality and the
contacts are the actual quadratic distance inequalities. -/
theorem local_isolation_of_strain_kernel
    {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (S : Set V) (hS : IsClosed S) (hSmul : ∀ t : ℝ, ∀ x∈S, t • x∈S)
    (M : V→Mat4) (hM : Continuous M) (hMsmul : ∀ t : ℝ, ∀ x : V, M (t • x)=t • M x)
    (b : I→Point) (D : I→V→Point) (hD : ∀ i, Continuous (D i))
    (hDsmul : ∀ (i : I) (t : ℝ) (x : V), D i (t • x)=t • D i x)
    (hKer : ∀ x∈S, Matrix.trace (M x)≤0 → (∀ i, 0≤dot4 (b i) (D i x)) → x=0) :
    ∃ δ>0, ∀ x∈S, ‖x‖<δ → Matrix.det (1+M x)≤1 →
      (∀ i, distSq 0 (b i)≤distSq 0 (b i+D i x)) → x=0 := by
  classical
  by_contra! h
  have he (n : ℕ) : ∃ v : V, v∈S ∧ ‖v‖<((n:ℝ)+1)⁻¹ ∧ Matrix.det (1+M v)≤1 ∧
      (∀ i, distSq 0 (b i)≤distSq 0 (b i+D i v)) ∧ v≠0 :=
    h _ (by positivity)
  choose v hvS hvSmall hvDet hvF hvNe using he
  let t (n : ℕ) := ‖v n‖
  let g (n : ℕ) : V := (t n)⁻¹ • v n
  have ht (n : ℕ) : 0<t n := norm_pos_iff.mpr (hvNe n)
  have hgS (n : ℕ) : g n∈S := hSmul _ _ (hvS n)
  have hnorm (n : ℕ) : ‖g n‖=1 := by
    change ‖(t n)⁻¹ • v n‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ht n))]
    change (t n)⁻¹*(t n)=1
    exact inv_mul_cancel₀ (ht n).ne'
  have hg (n : ℕ) : g n∈Metric.sphere (0:V) 1 := by
    simpa [Metric.mem_sphere,dist_eq_norm] using hnorm n
  obtain ⟨u,hu,φ,hφ,hlim⟩ := (isCompact_sphere (0:V) 1).isSeqCompact hg
  have huS : u∈S := hS.mem_of_tendsto hlim (Eventually.of_forall fun n => hgS (φ n))
  have ht0 : Tendsto t atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (ht n).le) (fun n => (hvSmall n).le)
    have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) hcast
    exact (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hadd
  have hv_eq (n : ℕ) : v n=t n • g n := by
    change _=t n • ((t n)⁻¹ • v n)
    rw [smul_smul,mul_inv_cancel₀ (ht n).ne',one_smul]
  have huTr : Matrix.trace (M u)≤0 := by
    have hl := tendsto_det_quotient (ι := Fin 4) (l := atTop)
      (t := t ∘ φ) (A := M ∘ g ∘ φ) (A₀ := M u)
      (ht0.comp hφ.tendsto_atTop) (Eventually.of_forall (fun n => (ht (φ n)).ne'))
      (hM.continuousAt.tendsto.comp hlim)
    apply le_of_tendsto' hl
    intro n
    change (Matrix.det (1+t (φ n) • M (g (φ n)))-1)/t (φ n)≤0
    have hm : M (v (φ n))=t (φ n) • M (g (φ n)) :=
      (congrArg M (hv_eq (φ n))).trans (hMsmul _ _)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm ▸ hvDet (φ n))) (ht (φ n)).le
  have huF (i : I) : 0≤dot4 (b i) (D i u) := by
    let F (x : V) := dot4 (b i) (D i x)
    let Q (x : V) := distSq 0 (D i x)
    have hF : Continuous F := (dot4_continuous _).comp (hD i)
    have hQ : Continuous Q := distSq_zero_continuous.comp (hD i)
    have hp (n : ℕ) : 0≤2*F (g n)+t n*Q (g n) := by
      have hvD : D i (v n)=t n • D i (g n) :=
        (congrArg (D i) (hv_eq n)).trans (hDsmul _ _ _)
      have hh := hvF n i
      rw [hvD] at hh
      have hex := distSq_expand (0:Point) (b i) 0 (D i (g n)) (t n)
      simp only [smul_zero,add_zero,sub_zero] at hex
      rw [hex] at hh
      exact (mul_nonneg_iff_of_pos_left (ht n)).mp
        (show 0≤t n*(2*F (g n)+t n*Q (g n)) from by dsimp [F,Q]; nlinarith only [hh])
    have hl := ((hF.continuousAt.tendsto.comp hlim).const_mul 2).add
      ((ht0.comp hφ.tendsto_atTop).mul (hQ.continuousAt.tendsto.comp hlim))
    have h := le_of_tendsto_of_tendsto' tendsto_const_nhds hl (fun n => hp (φ n))
    change 0≤2*F u+0*Q u at h
    change 0≤F u
    linarith only [h]
  have hzero := hKer u huS huTr huF
  have hnu : ‖u‖=1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hu
  rw [hzero,norm_zero] at hnu
  norm_num at hnu

#print axioms local_isolation_of_strain_kernel

end
end TSStack
