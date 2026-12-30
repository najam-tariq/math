import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

namespace May

open Finset Matrix Equiv
open scoped BigOperators

noncomputable section

abbrev Interactions (ι : Type*) := Matrix ι ι ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def characteristic (B : Interactions ι) (z : ℂ) : ℂ :=
  (z • (1 : Matrix ι ι ℂ)-B.map Complex.ofReal).det

/-- All eigenvalues of the source Jacobian B−I have strictly negative real part. -/
def Stable (B : Interactions ι) : Prop :=
  ∀ z : ℂ, characteristic B z=0 → z.re<1

def edges (p : Perm ι) : Finset (ι×ι) :=
  p.support.map ⟨fun i=>(p i,i),fun _ _ h=>congrArg Prod.snd h⟩

theorem mem_edges {p : Perm ι} {i j : ι} :
    (i,j)∈edges p ↔ j∈p.support ∧ p j=i := by
  simp only [edges,mem_map,Function.Embedding.coeFn_mk,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,h,rfl⟩
    exact ⟨hx,h⟩
  · exact fun ⟨hx,he⟩=>⟨j,hx,he,rfl⟩

@[simp] theorem card_edges (p : Perm ι) : (edges p).card=p.support.card :=
  card_map _

theorem edges_injective : Function.Injective (edges (ι:=ι)) := by
  intro p q h
  apply Equiv.ext
  intro i
  by_cases hp : i∈p.support
  · have he : (p i,i)∈edges p := mem_edges.mpr ⟨hp,rfl⟩
    rw [h] at he
    exact (mem_edges.mp he).2.symm
  · have hq : i∉q.support := by
      intro hq
      have he : (q i,i)∈edges q := mem_edges.mpr ⟨hq,rfl⟩
      rw [←h] at he
      exact hp (mem_edges.mp he).1
    rw [Equiv.Perm.notMem_support.mp hp,Equiv.Perm.notMem_support.mp hq]

theorem edges_distinct_rows {p : Perm ι} {a b : ι×ι}
    (ha : a∈edges p) (hb : b∈edges p) (hr : a.1=b.1) : a=b := by
  have he : p a.2=p b.2 := (mem_edges.mp ha).2.trans (hr.trans (mem_edges.mp hb).2.symm)
  exact Prod.ext hr (p.injective he)

theorem edges_off_diagonal {p : Perm ι} {a : ι×ι} (ha : a∈edges p) :
    a.1≠a.2 := by
  rw [←(mem_edges.mp ha).2]
  exact Equiv.Perm.mem_support.mp (mem_edges.mp ha).1

def degree (p : Perm ι) : ℕ := p.support.card

def degreeFiber (k : ℕ) : Finset (Perm ι) := Finset.univ.filter (fun p=>degree p=k)

theorem degreeFiber_zero : degreeFiber (ι:=ι) 0={1} := by
  ext p
  simp [degreeFiber,degree,Finset.card_eq_zero,Equiv.Perm.support_eq_empty_iff]

theorem degreeFiber_one : degreeFiber (ι:=ι) 1=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  exact Equiv.Perm.card_support_ne_one p (mem_filter.mp h).2

theorem degree_le (p : Perm ι) : degree p≤Fintype.card ι :=
  p.support.card_le_univ

theorem degreeFiber_card [LinearOrder ι] (k : ℕ) :
    (degreeFiber (ι:=ι) k).card≤(Fintype.card ι)^k := by
  classical
  let f (p : {p : Perm ι // p∈degreeFiber k}) : Fin k→ι :=
     fun i => p.val (p.val.support.orderEmbOfFin (mem_filter.mp p.prop).2 i)
  have hr (p : {p : Perm ι // p∈degreeFiber k}) : Set.range (f p)=p.val.support := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      exact p.val.apply_mem_support.mpr (orderEmbOfFin_mem _ _ i)
    · intro ha
      have hpre : p.val.symm a ∈ p.val.support :=
        p.val.apply_mem_support.mp (by simpa using ha)
      obtain ⟨i,hi⟩ := (Set.ext_iff.mp (range_orderEmbOfFin p.val.support
        (mem_filter.mp p.prop).2) (p.val.symm a)).2 hpre
      exact ⟨i,by change p.val _=a; rw [hi,p.val.apply_symm_apply]⟩
  have hinj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    have hS : p.val.support=q.val.support := by
      exact Finset.coe_injective ((hr p).symm.trans (he ▸ hr q))
    have hf (i : Fin k) : p.val.support.orderEmbOfFin (mem_filter.mp p.prop).2 i =
        q.val.support.orderEmbOfFin (mem_filter.mp q.prop).2 i := by
      have helper {s t : Finset ι} (he : s=t) (hs : s.card=k) (ht : t.card=k) :
          s.orderEmbOfFin hs i=t.orderEmbOfFin ht i := by
        subst t
        rfl
      exact helper hS (mem_filter.mp p.prop).2 (mem_filter.mp q.prop).2
    apply Equiv.ext
    intro i
    by_cases hi : i∈p.val.support
    · obtain ⟨j,hj⟩ := (Set.ext_iff.mp (range_orderEmbOfFin p.val.support
          (mem_filter.mp p.prop).2) i).2 hi
      have hh := congrFun he j
      change p.val (_ : ι)=q.val (_ : ι) at hh
      rw [←hf j,hj] at hh
      exact hh
    · have hq : i∉q.val.support := by rwa [←hS]
      rw [Equiv.Perm.notMem_support.mp hi,Equiv.Perm.notMem_support.mp hq]
  simpa using Fintype.card_le_of_injective f hinj

def signReal (p : Perm ι) : ℝ := ((Equiv.Perm.sign p : ℤˣ):ℤ)

def signedCycle (p : Perm ι) : ℝ := signReal p * (-1)^degree p

def monomial (B : Interactions ι) (p : Perm ι) : ℝ :=
  ∏ e∈edges p, B e.1 e.2

def term (B : Interactions ι) (p : Perm ι) : ℝ := signedCycle p * monomial B p

def coeff (B : Interactions ι) (k : ℕ) : ℝ := ∑ p∈degreeFiber k, term B p

def coefficientMass (B : Interactions ι) : ℝ := ∑ k∈Icc 2 (Fintype.card ι), |coeff B k|

theorem coeff_zero (B : Interactions ι) : coeff B 0=1 := by
  simp [coeff,degreeFiber_zero,term,signedCycle,signReal,monomial,edges,degree]

theorem coeff_one (B : Interactions ι) : coeff B 1=0 := by
  simp [coeff,degreeFiber_one]

theorem determinant_term (B : Interactions ι) (hB : ∀ i, B i i=0) (z : ℂ)
    (p : Perm ι) :
    (((Equiv.Perm.sign p : ℤˣ):ℤ):ℂ) *
      (∏ i : ι, ((1 : Matrix ι ι ℂ)-z • B.map Complex.ofReal) (p i) i) =
          (term B p:ℂ)*z^degree p := by
  have hOne {i : ι} (hi : i∉p.support) :
      ((1 : Matrix ι ι ℂ)-z • B.map Complex.ofReal) (p i) i=1 := by
    rw [Equiv.Perm.notMem_support.mp hi]
    simp [hB]
  have ha : ∏ i : ι, ((1 : Matrix ι ι ℂ)-z • B.map Complex.ofReal) (p i) i =
      ∏ i∈p.support, ((1 : Matrix ι ι ℂ)-z • B.map Complex.ofReal) (p i) i :=
    (prod_subset (subset_univ p.support) (fun i _ hi=>hOne hi)).symm
  have hm : (∏ i∈p.support, ((1 : Matrix ι ι ℂ)-z • B.map Complex.ofReal) (p i) i) =
      (-z)^degree p*(monomial B p:ℂ) := by
    unfold monomial edges degree
    rw [Finset.prod_map]
    push_cast
    rw [← Finset.prod_const,← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    simp [Equiv.Perm.mem_support.mp hi]
  rw [ha,hm,neg_pow]
  unfold term signedCycle signReal
  push_cast
  ring

theorem determinant_expansion (B : Interactions ι) (hB : ∀ i, B i i=0) (z : ℂ) :
    ((1 : Matrix ι ι ℂ)-z • B.map Complex.ofReal).det =
      ∑ k∈Finset.range (Fintype.card ι+1), (coeff B k:ℂ)*z^k := by
  rw [Matrix.det_apply']
  have ht := sum_congr (rfl (a:= (Finset.univ : Finset (Perm ι)))) (fun p _=>determinant_term B hB z p)
  rw [ht]
  have hmaps : ∀ p∈(Finset.univ : Finset (Perm ι)), degree p ∈ Finset.range (Fintype.card ι+1) :=
    fun p _=>Finset.mem_range.mpr (Nat.lt_succ_of_le (degree_le p))
  rw [←sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro k hk
  unfold coeff degreeFiber
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

theorem determinant_ne_one_le (B : Interactions ι) (hB : ∀ i, B i i=0)
    (z : ℂ) (hz : ‖z‖≤1) :
    ‖((1 : Matrix ι ι ℂ)-z • B.map Complex.ofReal).det-1‖≤coefficientMass B := by
  rw [determinant_expansion B hB z]
  have hzero : (0:ℕ)∈Finset.range (Fintype.card ι+1) := by simp
  have hremove :
      (∑ k∈Finset.range (Fintype.card ι+1), (coeff B k:ℂ)*z^k)-1 =
      ∑ k∈Icc 2 (Fintype.card ι), (coeff B k:ℂ)*z^k := by
    have h := sum_erase_add (Finset.range (Fintype.card ι+1))
        (fun k=>(coeff B k:ℂ)*z^k) hzero
    simp only [coeff_zero,pow_zero,Complex.ofReal_one,mul_one] at h
    rw [←h,add_sub_cancel_right]
    have hi : (Finset.range (Fintype.card ι+1)).erase 0 =
        (Icc 2 (Fintype.card ι)) ∪ (if 1≤Fintype.card ι then {1} else ∅) := by
      ext k
      by_cases hk : 1≤Fintype.card ι
      · simp [hk,Finset.mem_Icc]; omega
      · simp [hk,Finset.mem_Icc]; omega
    rw [hi,sum_union]
    · split <;> simp [coeff_one]
    · apply disjoint_left.mpr
      intro k hk
      split <;> simp_all [Finset.mem_Icc] <;> omega
  rw [hremove]
  unfold coefficientMass
  refine (norm_sum_le _ _).trans (sum_le_sum (fun k _=>?_))
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have hp : ‖z‖^k≤1 := pow_le_one₀ (norm_nonneg _) hz
  simpa using mul_le_mul_of_nonneg_left hp (abs_nonneg (coeff B k))

theorem stable_of_mass_lt_one (B : Interactions ι) (hB : ∀ i, B i i=0)
    (h : coefficientMass B<1) : Stable B := by
  intro z hroot
  by_contra! hn
  have hnorm : 1≤‖z‖ := hn.trans (Complex.re_le_norm z)
  have hnz : z≠0 := by
    intro he
    norm_num [he] at hnorm
  have hzinv : ‖z⁻¹‖≤1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hnorm
  let M : Matrix ι ι ℂ := 1-z⁻¹ • B.map Complex.ofReal
  have hM : z • M = z • (1 : Matrix ι ι ℂ)-B.map Complex.ofReal := by
    unfold M
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hnz,one_smul]
  have hc : M.det=0 := by
    have he : (z • M).det=0 := hM ▸ hroot
    rw [det_smul] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hnz)
  have hh := determinant_ne_one_le B hB (z⁻¹) hzinv
  change ‖M.det-1‖≤coefficientMass B at hh
  rw [hc,zero_sub,norm_neg,norm_one] at hh
  linarith

#print axioms stable_of_mass_lt_one
#print axioms degreeFiber_card

end
end May
