import Mathlib

open Set Finset
open scoped BigOperators Classical Topology

namespace Newman
noncomputable section
namespace TableEntropy

def phi (x e : ℝ) : ℝ := x*Real.log x-x*Real.log e-x+e

@[simp] lemma phi_self (e : ℝ) : phi e e=0 := by unfold phi; ring
@[simp] lemma phi_zero (e : ℝ) : phi 0 e=e := by simp [phi]

lemma phi_pos {x e : ℝ} (hx : 0 ≤ x) (he : 0<e) (hne : x ≠ e) : 0<phi x e := by
  by_cases h : x=0
  · simpa [h] using he
  · have hxp : 0<x := lt_of_le_of_ne hx (Ne.symm h)
    have hratio : e/x ≠ 1 := by
      intro h'
      apply hne
      linarith only [(div_eq_iff h).mp h']
    have hl := Real.log_lt_sub_one_of_pos (div_pos he hxp) hratio
    have hmul := mul_lt_mul_of_pos_left hl hxp
    rw [Real.log_div he.ne' h] at hmul
    simp only [mul_sub,mul_div_cancel₀ _ h,mul_one] at hmul
    unfold phi
    linarith only [hmul]

lemma phi_nonneg {x e : ℝ} (hx : 0 ≤ x) (he : 0<e) : 0 ≤ phi x e := by
  by_cases h : x=e
  · rw [h,phi_self]
  · exact (phi_pos hx he h).le

variable {I : Type*} [Fintype I]

def relativeEntropy (x e : I→ℝ) : ℝ := ∑ i, x i*Real.log (x i/e i)

def entropyCore (x e : I→ℝ) : ℝ := ∑ i, phi (x i) (e i)

lemma relativeEntropy_eq_core (x e : I→ℝ) (he : ∀ i, 0<e i) (hm : (∑ i,x i)=∑ i,e i) :
    relativeEntropy x e=entropyCore x e := by
  have hs : (∑ i, x i*Real.log (x i/e i))=∑ i,(x i*Real.log (x i)-x i*Real.log (e i)) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x i=0
    · simp [hx]
    · rw [Real.log_div hx (he i).ne',mul_sub]
  unfold relativeEntropy entropyCore phi
  rw [hs]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hm,sub_add_cancel]

theorem relativeEntropy_pos (x e : I→ℝ) (hx : ∀ i,0 ≤ x i) (he : ∀ i,0<e i)
    (hm : (∑ i,x i)=∑ i,e i) (hne : x ≠ e) : 0<relativeEntropy x e := by
  classical
  rw [relativeEntropy_eq_core x e he hm]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ e i := by
    by_contra! h
    exact hne (funext h)
  have hp := phi_pos (hx i) (he i) hi
  have hle := Finset.single_le_sum (s := Finset.univ) (f := fun j => phi (x j) (e j))
    (fun j _ => phi_nonneg (hx j) (he j)) (Finset.mem_univ i)
  exact hp.trans_le hle

lemma continuous_entropyCore (e : I→ℝ) : Continuous (fun x : I→ℝ => entropyCore x e) := by
  unfold entropyCore phi
  apply continuous_finset_sum _
  intro i _
  exact ((((Real.continuous_mul_log.comp (continuous_apply i)).sub
    ((continuous_apply i).mul continuous_const)).sub (continuous_apply i)).add continuous_const)

/-- On a simplex, strictly positive reference masses give a uniform
positive relative-entropy gap away from the reference table. This
handles zeros in the empirical incidence table exactly. -/
theorem entropy_gap (e : I→ℝ) (he : ∀ i,0<e i) (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0, ∀ x : I→ℝ, x ∈ Icc (0:I→ℝ) 1 → (∑ i,x i)=∑ i,e i →
      ε ≤ ‖x-e‖ → δ ≤ relativeEntropy x e := by
  let S : Set (I→ℝ) := Icc (0:I→ℝ) 1 ∩
    ({x | (∑ i,x i)=∑ i,e i}∩{x | ε ≤ ‖x-e‖})
  have hsum : Continuous (fun x : I→ℝ => ∑ i,x i) :=
    continuous_finset_sum _ (fun i _ => continuous_apply i)
  have hnorm : Continuous (fun x : I→ℝ => ‖x-e‖) :=
    (continuous_id.sub continuous_const).norm
  have hc : IsCompact S :=
    isCompact_Icc.inter_right ((isClosed_eq hsum continuous_const).inter
      (isClosed_le continuous_const hnorm))
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hs (continuous_entropyCore e).continuousOn
    have hne : x ≠ e := by
      intro h
      have hh : ε ≤ ‖x-e‖ := hx.2.2
      rw [h,sub_self,norm_zero] at hh
      exact (not_le_of_gt hε) hh
    have hp := relativeEntropy_pos x e hx.1.1 he hx.2.1 hne
    refine ⟨relativeEntropy x e,hp,fun y hy hmass hdist =>?_⟩
    rw [relativeEntropy_eq_core _ _ he hx.2.1,relativeEntropy_eq_core _ _ he hmass]
    exact hmin (show y ∈ S from ⟨hy,hmass,hdist⟩)
  · refine ⟨1,zero_lt_one,fun x hx hm hn =>?_⟩
    exact (hs ⟨x,hx,hm,hn⟩).elim

#print axioms entropy_gap

end TableEntropy
end
end Newman
