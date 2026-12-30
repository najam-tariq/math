import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

namespace May

open Finset Matrix Set
open scoped BigOperators Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def nonnegativeMatrix (M : Matrix ι ι ℝ) : Prop := ∀ i j, 0≤M i j
def positiveMatrix (M : Matrix ι ι ℝ) : Prop := ∀ i j, 0<M i j

theorem nonneg_mulVec {M : Matrix ι ι ℝ} (hM : nonnegativeMatrix M) {x : ι→ℝ}
    (hx : ∀ i, 0≤x i) (i : ι) : 0≤(M *ᵥ x) i :=
  sum_nonneg (fun j _=>mul_nonneg (hM i j) (hx j))

theorem pos_mulVec_of_some_pos {M : Matrix ι ι ℝ} (hM : positiveMatrix M)
    {x : ι→ℝ} (hx : ∀ i, 0≤x i) (hs : ∃ j, 0<x j) (i : ι) : 0<(M *ᵥ x) i := by
  unfold mulVec dotProduct
  obtain ⟨j,hj⟩ := hs
  exact (mul_pos (hM i j) hj).trans_le
    (single_le_sum (fun k _=>mul_nonneg (hM i k).le (hx k)) (mem_univ _))

theorem simplex_has_positive {x : ι→ℝ} (hx : x∈stdSimplex ℝ ι) : ∃ j, 0<x j := by
  by_contra! h
  have hsum : (∑ i : ι, x i)≤0 := sum_nonpos (fun i _=>h i)
  linarith [hx.2]

theorem mulVec_left_normalized (M : Matrix ι ι ℝ) {y : ι→ℝ} (a : ℝ) :
    M *ᵥ (fun i=>a*y i) = fun i=>a*(M *ᵥ y) i := by
  funext i
  unfold Matrix.mulVec dotProduct
  rw [mul_sum]
  exact sum_congr rfl (fun j _=>by ring)

def maxBox (M : Matrix ι ι ℝ) : ℝ := 1+∑ i : ι, ∑ j : ι, M i j

def feasible (M : Matrix ι ι ℝ) : Set (ℝ × (ι→ℝ)) :=
  (Icc 0 (maxBox M) ×ˢ stdSimplex ℝ ι) ∩ {q | ∀ i, q.1*q.2 i ≤ (M *ᵥ q.2) i}

theorem feasible_compact (M : Matrix ι ι ℝ) : IsCompact (feasible M) := by
  apply (isCompact_Icc.prod (isCompact_stdSimplex ℝ ι)).inter_right
  rw [show {q : ℝ × (ι→ℝ) | ∀ i, q.1*q.2 i≤(M *ᵥ q.2) i} =
      ⋂ i : ι, {q | q.1*q.2 i≤(M *ᵥ q.2) i} by ext; simp]
  apply isClosed_iInter
  intro i
  apply isClosed_le (continuous_fst.mul ((continuous_apply i).comp continuous_snd))
  unfold Matrix.mulVec dotProduct
  exact continuous_finset_sum _ (fun j _=>continuous_const.mul ((continuous_apply j).comp continuous_snd))

theorem total_bound {M : Matrix ι ι ℝ} (hM : nonnegativeMatrix M)
    {q : ℝ×(ι→ℝ)} (hq : q∈feasible M) : q.1<maxBox M := by
  have hX : q.2∈stdSimplex ℝ ι := hq.1.2
  have hSum := sum_le_sum (fun i (_ : i∈(univ : Finset ι))=>hq.2 i)
  have hLim : (∑ i : ι, (M *ᵥ q.2) i)≤∑ i : ι, ∑ j : ι, M i j := by
    apply sum_le_sum
    intro i _
    unfold Matrix.mulVec dotProduct
    apply sum_le_sum
    intro j _
    exact mul_le_of_le_one_right (hM i j) (mem_Icc_of_mem_stdSimplex hX j).2
  rw [←mul_sum,hX.2,mul_one] at hSum
  unfold maxBox
  linarith

theorem rowSum_feasible {M : Matrix ι ι ℝ} (hM : nonnegativeMatrix M) {t : ℝ}
    (ht : 0≤t) (htRow : ∀ i, t≤∑ j, M i j) :
    ∃ x : ι→ℝ, (t,x)∈feasible M := by
  let c : ℝ := (Fintype.card ι:ℝ)⁻¹
  have hCard : 0<(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0<c := inv_pos.mpr hCard
  let x : ι→ℝ := fun _=>c
  have hX : x∈stdSimplex ℝ ι := by
    refine ⟨fun _=>hc.le,?_⟩
    simp only [x,sum_const,card_univ,nsmul_eq_mul,c]
    exact mul_inv_cancel₀ hCard.ne'
  have hb : t≤maxBox M := by
    let i : ι := Classical.choice ‹Nonempty ι›
    have hh : (∑ j, M i j)≤∑ k, ∑ j, M k j :=
      single_le_sum (f:=fun i=> ∑ j, M i j) (fun k _=>sum_nonneg (fun j _=>hM k j)) (mem_univ _)
    unfold maxBox
    linarith [htRow i]
  refine ⟨x,⟨⟨⟨ht,hb⟩,hX⟩,?_⟩⟩
  intro i
  change t*c≤∑ j, M i j*c
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (htRow i) hc.le

/-- The maximizing feasible row ratio gives a real eigenvalue when the
square of the nonnegative matrix is entrywise positive. -/
theorem positive_eigenvalue_from_rows {M : Matrix ι ι ℝ}
    (hM : nonnegativeMatrix M) (hSq : positiveMatrix (M*M))
    {t : ℝ} (ht : 0≤t) (hrow : ∀ i, t≤∑ j, M i j) :
    ∃ lam : ℝ, t≤lam ∧ ∃ x : ι→ℝ, x∈stdSimplex ℝ ι ∧ M *ᵥ x = lam • x := by
  obtain ⟨v,hv⟩ := rowSum_feasible hM ht hrow
  obtain ⟨q,hq,hmax⟩ := (feasible_compact M).exists_isMaxOn ⟨(t,v),hv⟩
    continuous_fst.continuousOn
  let lam := q.1
  let x := q.2
  have hLam : t≤lam := hmax hv
  have hX : x∈stdSimplex ℝ ι := hq.1.2
  have hle (i : ι) : lam*x i≤(M *ᵥ x) i := hq.2 i
  refine ⟨lam,hLam,x,hX,?_⟩
  by_contra hn
  have hstrict : ∃ i, lam*x i<(M *ᵥ x) i := by
    by_contra! hh
    apply hn
    funext i
    exact le_antisymm (hh i) (hle i)
  let y : ι→ℝ := (M*M) *ᵥ x
  have hy (i : ι) : 0<y i := pos_mulVec_of_some_pos hSq hX.1 (simplex_has_positive hX) i
  let e : ι→ℝ := fun i=>(M *ᵥ y) i-lam*y i
  have he (i : ι) : 0<e i := by
    have hh := pos_mulVec_of_some_pos hSq (x:=(M *ᵥ x)-lam • x)
      (fun j=>sub_nonneg.mpr (hle j))
      (by obtain ⟨j,hj⟩ := hstrict; exact ⟨j,sub_pos.mpr hj⟩) i
    change 0<((M*M) *ᵥ ((M *ᵥ x)-lam • x)) i at hh
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec] at hh
    have hcomm : (M*M)*M=M*(M*M) := by rw [mul_assoc]
    rw [hcomm,←Matrix.mulVec_mulVec] at hh
    exact hh
  obtain ⟨j,_,hj⟩ := exists_min_image (univ : Finset ι) (fun i=>e i/y i) univ_nonempty
  let d := min (e j/y j) ((maxBox M-lam)/2)
  have hd : 0<d := lt_min (div_pos (he j) (hy j)) (by linarith [total_bound hM hq])
  have hde (i : ι) : d*y i≤e i := by
    apply (le_div_iff₀ (hy i)).mp
    exact (min_le_left _ _).trans (hj i (mem_univ _))
  let Y := ∑ i, y i
  have hY : 0<Y := sum_pos (fun i _=>hy i) univ_nonempty
  let w : ι→ℝ := fun i=>Y⁻¹*y i
  have hw : w∈stdSimplex ℝ ι := by
    refine ⟨fun i=>mul_nonneg (inv_nonneg.mpr hY.le) (hy i).le,?_⟩
    show (∑ i, Y⁻¹*y i)=1
    rw [←mul_sum]
    exact inv_mul_cancel₀ hY.ne'
  have hNew : (lam+d,w)∈feasible M := by
    refine ⟨⟨⟨by have := hq.1.1.1; change 0≤lam at this; linarith,
        by have := min_le_right (e j/y j) ((maxBox M-lam)/2); linarith [total_bound hM hq]⟩,hw⟩,?_⟩
    intro i
    change (lam+d)*(Y⁻¹*y i) ≤ (M *ᵥ w) i
    have hh : (lam+d)*y i≤(M *ᵥ y) i := by have hh := hde i; dsimp [e] at hh; nlinarith only [hh]
    have hφ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hY.le)
    unfold w
    rw [mulVec_left_normalized]
    change (lam+d)*(Y⁻¹*y i)≤Y⁻¹*(M *ᵥ y) i
    linarith only [hφ]
  have hc : lam+d≤lam := hmax hNew
  linarith

#print axioms positive_eigenvalue_from_rows
end
end May
