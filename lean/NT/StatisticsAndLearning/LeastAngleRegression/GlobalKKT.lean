import NT.StatisticsAndLearning.LeastAngleRegression.LocalWitness
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace LastLasso

open Finset Set
open scoped BigOperators

noncomputable section

private theorem fit_single (X : Fin 4 → Five) (b : Four) (i : Fin 4) (d : ℝ) (j : Fin 5) :
    fit X (b+Pi.single i d) j = fit X b j + X i j*d := by
  simp only [fit,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hn
    simp [Pi.single_eq_of_ne hn]
  · simp

private theorem l1_single (b : Four) (i : Fin 4) (d : ℝ) :
    (∑ k, |(b+(Pi.single i d : Four)) k|)-(∑ k, |b k|)=|b i+d|-|b i| := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem objective_single (X : Fin 4 → Five) (y : Five)
    (lam : ℝ) (b : Four) (i : Fin 4) (d : ℝ) :
    objective X y lam (b+Pi.single i d)-objective X y lam b =
      (1/2:ℝ)*sqNorm5 (X i)*d^2-d*correlation X (residual X y b) i+
        lam*(|b i+d|-|b i|) := by
  have hr (j : Fin 5) :
      residual X y (b+Pi.single i d) j=residual X y b j-X i j*d := by
    unfold residual
    rw [fit_single]
    ring
  have he : (∑ j,(residual X y (b+Pi.single i d) j)^2) =
      (∑ j,(residual X y b j)^2) - 2*d*correlation X (residual X y b) i+sqNorm5 (X i)*d^2 := by
    simp_rw [hr,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_pow,← Finset.sum_mul,sqNorm5]
    unfold correlation
    rw [Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hpen := l1_single b i d
  unfold objective
  rw [he]
  linear_combination lam * hpen

private theorem forbid_small_descent {u q a : ℝ} (ha : 0≤a) (hu : 0<u) (hq : 0<q)
    (h : ∀ d, 0<d → d≤u → 0≤a*d^2-d*q) : False := by
  have hap : 0<a+1 := by linarith only [ha]
  let d := min u (q/(a+1))
  have hd : 0<d := lt_min hu (div_pos hq hap)
  have h₁ : d≤u := min_le_left _ _
  have h₂ : d≤q/(a+1) := min_le_right _ _
  have ht := h d hd h₁
  have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ hap).mp h₂) hd.le
  nlinarith only [ht,hm,sq_pos_of_pos hd]

/-- Coordinate perturbations show the KKT equations are necessary for
the very same quadratic-plus-absolute-value objective. -/
theorem minimizer_kkt_for (X : Fin 4 → Five) (y : Five) (lam : ℝ) (b : Four)
    (hf : IsLassoFit X y lam b) : KKT X y lam b := by
  intro i
  let p := b i
  let r := correlation X (residual X y b) i
  let a := (1/2:ℝ)*sqNorm5 (X i)
  have ha : 0≤a := by unfold a sqNorm5; positivity
  have h (d : ℝ) : 0≤a*d^2-d*r+lam*(|p+d|-|p|) := by
    rw [← objective_single X y lam b i d]
    exact sub_nonneg.mpr (hf _)
  have hpos (hp : 0≤p) : r≤lam := by
    by_contra! hbad
    apply forbid_small_descent (a:=a) (u:=1) (q:=r-lam) ha (by norm_num) (by linarith)
    intro d hd _
    have hh := h d
    rw [abs_of_nonneg hp,abs_of_nonneg (add_nonneg hp hd.le)] at hh
    linarith only [hh]
  have hneg (hp : p≤0) : -lam≤r := by
    by_contra! hbad
    apply forbid_small_descent (a:=a) (u:=1) (q:=-lam-r) ha (by norm_num) (by linarith)
    intro d hd _
    have hh := h (-d)
    rw [abs_of_nonpos hp,abs_of_nonpos (by linarith)] at hh
    linarith only [hh]
  have hpos' (hp : 0<p) : lam≤r := by
    by_contra! hbad
    apply forbid_small_descent ha hp (q:=lam-r) (by linarith)
    intro d hd hdp
    have hh := h (-d)
    rw [abs_of_pos hp,abs_of_nonneg (by linarith)] at hh
    linarith only [hh]
  have hneg' (hp : p<0) : r≤ -lam := by
    by_contra! hbad
    apply forbid_small_descent (a:=a) (u:=-p) (q:=r+lam) ha (by linarith) (by linarith)
    intro d hd hdp
    have hh := h d
    rw [abs_of_neg hp,abs_of_nonpos (by linarith)] at hh
    linarith only [hh]
  exact ⟨fun hp => le_antisymm (hpos hp.le) (hpos' hp),
    fun hp => le_antisymm (hneg' hp) (hneg hp.le),
    fun h0 => abs_le.mpr ⟨hneg h0.le,hpos h0.ge⟩⟩

theorem minimizer_kkt (y : Five) (lam : ℝ) (b : Four)
    (hf : IsLassoFit design y lam b) : KKT design y lam b :=
  minimizer_kkt_for design y lam b hf

theorem objective_for_continuous (X : Fin 4 → Five) (y : Five) (lam : ℝ) :
    Continuous (objective X y lam) := by
  unfold objective residual fit
  fun_prop

theorem minimizer_for_exists_pos (X : Fin 4 → Five) (y : Five) {lam : ℝ} (h : 0<lam) :
    ∃ b, IsLassoFit X y lam b := by
  let C := (objective X y lam 0)/lam
  let B : Set Four := Set.pi univ fun _ : Fin 4 => Icc (-C) C
  have obj_nonneg (b : Four) : 0≤objective X y lam b := by
    unfold objective
    positivity
  have hC : 0≤C := div_nonneg (obj_nonneg 0) h.le
  have h0 : (0:Four)∈B := by
    intro i _
    exact ⟨by simpa using neg_nonpos.mpr hC,hC⟩
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨b,hb,hmin⟩ := hc.exists_isMinOn ⟨0,h0⟩ (objective_for_continuous X y lam).continuousOn
  refine ⟨b,fun u => ?_⟩
  by_cases hu : u∈B
  · exact hmin hu
  · have hnot : ¬ ∀ i : Fin 4, u i ∈ Icc (-C) C := fun hh => hu (fun i _ => hh i)
    push Not at hnot
    obtain ⟨i,hi⟩ := hnot
    have hb' : C < |u i| := by
      apply lt_of_not_ge
      intro hh
      exact hi (abs_le.mp hh)
    have hi' : |u i| ≤ ∑ j, |u j| :=
      Finset.single_le_sum (f:=fun j => |u j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have hlim := (div_lt_iff₀ h).mp (show objective X y lam 0/lam < (|u i|) from hb')
    have hs : 0≤(1/2:ℝ)*∑ j,(residual X y u j)^2 := by positivity
    have hsu := mul_le_mul_of_nonneg_right hi' h.le
    have huo : objective X y lam 0 < objective X y lam u := calc
      _ < |u i| * lam := hlim
      _ ≤ (∑ j, |u j|)*lam := hsu
      _ ≤ objective X y lam u := by
        unfold objective
        rw [mul_comm (∑ j, |u j|) lam]
        exact le_add_of_nonneg_left hs
    exact (hmin h0).trans huo.le

theorem minimizer_exists_pos (y : Five) {lam : ℝ} (h : 0<lam) :
    ∃ b, IsLassoFit design y lam b :=
  minimizer_for_exists_pos design y h

#print axioms minimizer_kkt_for
#print axioms minimizer_for_exists_pos

#print axioms minimizer_kkt
#print axioms minimizer_exists_pos

end
end LastLasso
