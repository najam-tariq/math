import NT.MathematicalPhysics.KitaevSquares.Hamiltonian
import NT.MathematicalPhysics.KitaevSquares.SpinOperators

namespace LocalSquares

open Filter Set
open scoped InnerProductSpace Topology ENNReal ComplexConjugate

noncomputable section

/-- The maximal diagonal graph in the all-up product representation.
A pair is in the graph exactly when the output lies in ℓ² and has the
specified normalized energy multiplier at every configuration. -/
def HGraph (u v : GNS) : Prop := ∀ F : Config, v F=(energy F:ℂ)*u F

def HAdjointGraph (u v : GNS) : Prop :=
  ∀ a b : GNS, HGraph a b → inner ℂ b u=inner ℂ a v

theorem graph_single (F : Config) (a : ℂ) :
    HGraph (lp.single 2 F a) (lp.single 2 F ((energy F:ℂ)*a)) := by
  intro G
  by_cases h : G=F
  · subst G; simp
  · rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,mul_zero]

theorem ket_apply (F G : Config) : ket F G=if G=F then 1 else 0 := by
  simp [ket,lp.single_apply,Pi.single_apply]

theorem graph_ket (F : Config) : HGraph (ket F) ((energy F:ℂ) • ket F) := by
  intro G
  change (energy F:ℂ)*ket F G=(energy G:ℂ)*ket F G
  rw [ket_apply]
  split
  · rename_i h; rw [h]
  · simp

theorem inner_ket (F : Config) (u : GNS) : inner ℂ (ket F) u=u F := by
  rw [ket,lp.inner_single_left,RCLike.inner_apply]
  simp

theorem graph_selfAdjoint (u v : GNS) : HAdjointGraph u v ↔ HGraph u v := by
  constructor
  · intro h F
    have hh := h _ _ (graph_ket F)
    rw [inner_smul_left,inner_ket,inner_ket] at hh
    simpa using hh.symm
  · intro h a b hab
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    congr 1
    funext F
    rw [h F,hab F,RCLike.inner_apply,RCLike.inner_apply]
    simp only [map_mul,Complex.conj_ofReal]
    ring

theorem graph_dense : Dense {u : GNS | ∃ v, HGraph u v} := by
  intro u
  have hu := lp.hasSum_single (p:=2) (by norm_num) u
  apply mem_closure_of_tendsto hu
  apply Filter.Eventually.of_forall
  intro s
  refine ⟨∑ F∈s, lp.single 2 F ((energy F:ℂ)*u F),?_⟩
  intro G
  simp only [lp.coeFn_sum,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun F _=>graph_single F (u F) G)

theorem graph_vacuum : HGraph vacuum 0 := by
  simpa only [energy_vacuum,Complex.ofReal_zero,zero_smul,vacuum] using graph_ket (∅:Config)

theorem graph_kernel {u : GNS} (h : HGraph u 0) : u=(u ∅) • vacuum := by
  apply lp.ext
  funext F
  by_cases hf : F=∅
  · subst F
    simp [lp.coeFn_smul,Pi.smul_apply,vacuum,ket]
  · have he := h F
    have hp : (energy F:ℂ)≠0 := by
      exact_mod_cast (zero_lt_one.trans_le (energy_gap hf)).ne'
    have hz : u F=0 := (mul_eq_zero.mp he.symm).resolve_left hp
    change u F=u ∅*ket ∅ F
    rw [hz,ket_apply,if_neg hf,mul_zero]

theorem graph_unit_eigenvalue : ∃ u : GNS, ‖u‖=1 ∧ u ∅=0 ∧ HGraph u u := by
  obtain ⟨F,hF,hE⟩ := exact_gap_witness
  have h := graph_ket F
  rw [hE,Complex.ofReal_one,one_smul] at h
  refine ⟨ket F,norm_ket F,?_,h⟩
  rw [ket_apply,if_neg hF.symm]

theorem norm_sq_tsum (u : GNS) : ‖u‖^2=∑' F, ‖u F‖^2 := by
  simpa only [show (2:ℝ≥0∞).toReal=2 by norm_num,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p:=2) (by norm_num) u

theorem norm_sq_summable (u : GNS) : Summable (fun F=>‖u F‖^2) := by
  simpa only [show (2:ℝ≥0∞).toReal=2 by norm_num,Real.rpow_two] using
    ((memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp u))

theorem graph_gap_form {u v : GNS} (hu : u ∅=0) (h : HGraph u v) :
    ‖u‖^2 ≤ (inner ℂ u v).re := by
  have hr : HasSum (fun F : Config => (inner ℂ (u F) (v F)).re) (inner ℂ u v).re :=
    (lp.hasSum_inner u v).mapL Complex.reCLM
  have hcoef (F : Config) : (inner ℂ (u F) (v F)).re=energy F*‖u F‖^2 := by
    rw [h F,RCLike.inner_apply]
    rw [show (energy F:ℂ)*u F*conj (u F)=(energy F:ℂ)*(u F*conj (u F)) by ring,
      Complex.mul_conj,←Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hh : ∀ F, ‖u F‖^2≤(inner ℂ (u F) (v F)).re := by
    intro F
    rw [hcoef]
    by_cases hF : F=∅
    · subst F; simp [hu]
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (energy_gap hF) (sq_nonneg ‖u F‖)
  rw [norm_sq_tsum,←hr.tsum_eq]
  exact (norm_sq_summable u).tsum_le_tsum hh hr.summable

#print axioms graph_selfAdjoint
#print axioms graph_dense
#print axioms graph_gap_form
#print axioms graph_unit_eigenvalue

end
end LocalSquares
