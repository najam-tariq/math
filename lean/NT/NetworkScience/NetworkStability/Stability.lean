import NT.NetworkScience.NetworkStability.Determinant
import NT.NetworkScience.NetworkStability.Perron
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

namespace May

open Matrix Finset Set MeasureTheory
open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem characteristic_continuous :
    Continuous (fun p : (ι → ι → ℝ) × ℂ=>characteristic p.1 p.2) := by
  unfold characteristic
  have hD : Continuous (fun M : Matrix ι ι ℂ=>M.det) := by
    simp only [Matrix.det_apply']
    fun_prop
  apply hD.comp
  apply continuous_matrix
  intro i j
  change Continuous (fun p : Interactions ι × ℂ=> p.2*(1 : Matrix ι ι ℂ) i j -
    (p.1 i j:ℂ))
  fun_prop

theorem stable_measurable : MeasurableSet {B : ι→ι→ℝ | Stable B} := by
  let K (n : ℕ) : Set ℂ := Metric.closedBall 0 n ∩ {z | (1:ℝ)≤z.re}
  have hc (n : ℕ) : IsCompact (K n) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  let X (n : ℕ) : Set (ι→ι→ℝ) :=
    {B | ∃ z∈K n, characteristic B z=0}
  have hclosed (n : ℕ) : IsClosed (X n) := by
    letI : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hc n)
    let P : Set ((ι→ι→ℝ) × K n) := {q | characteristic q.1 q.2=0}
    have hP : IsClosed P := isClosed_eq (characteristic_continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
    have hEq : X n = Prod.fst '' P := by
      ext B
      constructor
      · rintro ⟨z,hz,he⟩
        exact ⟨(B,⟨z,hz⟩),he,rfl⟩
      · rintro ⟨⟨B,⟨z,hz⟩⟩,he,rfl⟩
        exact ⟨z,hz,he⟩
    rw [hEq]
    exact isClosedMap_fst_of_compactSpace P hP
  have he : {B : ι→ι→ℝ | Stable B}=(⋃ n : ℕ, X n)ᶜ := by
    ext B
    rw [mem_compl_iff,mem_iUnion]
    change Stable B ↔ ¬ ∃ n z, z∈K n ∧ characteristic B z=0
    constructor
    · intro h
      rintro ⟨n,z,hz,hroot⟩
      have hz' : 1≤z.re := hz.2
      exact (not_lt_of_ge hz') (h z hroot)
    · intro h z hroot
      by_contra! hz
      obtain ⟨n,hn⟩ := exists_nat_ge ‖z‖
      exact h ⟨n,z,⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hn,hz⟩,hroot⟩
  rw [he]
  exact (MeasurableSet.iUnion (fun n=>(hclosed n).measurableSet)).compl

theorem characteristic_real_eigenvalue (B : Interactions ι) {t : ℝ} {x : ι→ℝ}
    (hX : x≠0) (h : B *ᵥ x = t • x) : characteristic B t=0 := by
  unfold characteristic
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun i=>(x i:ℂ), ?_,?_⟩
  · intro hz
    apply hX
    funext i
    have hi : (x i:ℂ)=0 := congrFun hz i
    exact_mod_cast hi
  · rw [sub_mulVec,smul_mulVec,one_mulVec]
    funext i
    have hreal : ∑ j, B i j*x j=t*x i := congrFun h i
    change (t:ℂ)*(x i:ℂ) - ∑ j, (B i j:ℂ)*(x j:ℂ)=0
    exact_mod_cast (by linarith only [hreal] : t*x i-∑ j,B i j*x j=0)

theorem unstable_of_row_sums {B : Interactions ι} [Nonempty ι]
    (hB : nonnegativeMatrix B) (hSq : positiveMatrix ((B+1)*(B+1)))
    {t : ℝ} (ht : 1<t) (hRow : ∀ i, t≤∑ j,B i j) : ¬Stable B := by
  let M := B+1
  have hM : nonnegativeMatrix M := by
    intro i j
    have h1 : 0≤(1 : Matrix ι ι ℝ) i j := by rw [Matrix.one_apply]; split <;> norm_num
    exact add_nonneg (hB i j) h1
  have hR (i : ι) : t+1≤∑ j,M i j := by
    change t+1≤∑ j, (B i j+(1 : Matrix ι ι ℝ) i j)
    have h1 : (∑ j, (1 : Matrix ι ι ℝ) i j)=1 := by
      simp [Matrix.one_apply]
    rw [sum_add_distrib,h1]
    linarith only [hRow i]
  obtain ⟨r,hr,x,hx,he⟩ := positive_eigenvalue_from_rows hM hSq (by linarith) hR
  have hn : x≠0 := by
    intro hz
    have := hx.2
    simp [hz] at this
  have hh : B *ᵥ x=(r-1) • x := by
    unfold M at he
    rw [add_mulVec,one_mulVec] at he
    funext i
    have hi := congrFun he i
    change (B *ᵥ x) i+x i=r*x i at hi
    change (B *ᵥ x) i=(r-1)*x i
    linarith
  intro h
  have hlt := h (r-1:ℝ) (characteristic_real_eigenvalue B hn hh)
  rw [Complex.ofReal_re] at hlt
  linarith

def block (B : Interactions (κ×ι)) (k : κ) : Interactions ι :=
  fun i j=>B (k,i) (k,j)

theorem root_of_block_root {κ : Type*} [Fintype κ] [LinearOrder κ]
    {B : Interactions (κ×ι)}
    (h : ∀ a b : κ×ι, b.1<a.1 → B a b=0)
    (k : κ) (z : ℂ) (hz : characteristic (block B k) z=0) :
    characteristic B z=0 := by
  let M : Matrix (κ×ι) (κ×ι) ℂ := z • (1:Matrix (κ×ι) (κ×ι) ℂ)-B.map Complex.ofReal
  have hM : M.BlockTriangular Prod.fst := by
    intro a b hab
    have hne : a≠b := fun he=>(ne_of_gt hab) (congrArg Prod.fst he)
    change z*(1 : Matrix (κ×ι) (κ×ι) ℂ) a b-(B a b:ℂ)=0
    simp [hne,h a b hab]
  have hb : (M.toSquareBlock Prod.fst k).det=0 := by
    let e : ι ≃ {a : κ×ι // a.1=k} :=
      { toFun := fun i=>⟨(k,i),rfl⟩
        invFun := fun a=>a.val.2
        left_inv := fun _=>rfl
        right_inv := fun a=>Subtype.ext (Prod.ext a.prop.symm rfl) }
    have hsub : (M.toSquareBlock Prod.fst k).submatrix e e =
        z • (1 : Matrix ι ι ℂ)-(block B k).map Complex.ofReal := by
      ext i j
      change z*(1 : Matrix (κ×ι) (κ×ι) ℂ) (k,i) (k,j)-(B (k,i) (k,j):ℂ) =
        z*(1 : Matrix ι ι ℂ) i j-(B (k,i) (k,j):ℂ)
      simp [Matrix.one_apply]
    rw [←Matrix.det_submatrix_equiv_self e]
    rw [hsub]
    exact hz
  change M.det=0
  rw [hM.det_fintype]
  exact prod_eq_zero (mem_univ k) hb

#print axioms stable_measurable
#print axioms unstable_of_row_sums
#print axioms root_of_block_root
end
end May
