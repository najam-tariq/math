import NT.MetricGeometry.SparseBranches.SparseGraphs
import Mathlib.Data.Rat.Defs

open Finset
namespace SparseBranching

def cutEdgeIndex (n : ℕ) : Fin (2^(n+1)) ≃ Fin (2^n)×Bool where
  toFun i := (⟨i.val/2,by
    have hi : i.val<2^n*2 := by simpa only [pow_succ] using i.isLt
    omega⟩,decide (i.val%2=1))
  invFun p := ⟨2*p.1.val+(if p.2 then 1 else 0),by
    have hi := p.1.isLt
    rw [pow_succ]
    split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change 2*(i.val/2)+(if decide (i.val%2=1) then 1 else 0)=i.val
    by_cases h : i.val%2=1 <;> simp [h] <;> omega
  right_inv p := by
    rcases p with ⟨i,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b <;> simp <;> omega
    · cases b <;> simp <;> omega

lemma oldBit_count_le (n : ℕ) : n.sqrt≤(n+1).sqrt := Nat.sqrt_le_sqrt (by omega)

lemma newBit_count_le (n : ℕ) : (n+1).sqrt≤n.sqrt+1 := Nat.sqrt_succ_le_succ_sqrt n

def IsBranchStep (n : ℕ) : Prop := ∃ j : ℕ, 0<j ∧ j^2=n+1

theorem branchStep_iff_newBit (n : ℕ) : IsBranchStep n ↔ (n+1).sqrt=n.sqrt+1 := by
  constructor
  · rintro ⟨j,hj,he⟩
    have h := Nat.sqrt_eq' j
    rw [he] at h
    have hjOld : n.sqrt<j := Nat.sqrt_lt'.mpr (by rw [he]; omega)
    have hUpper := newBit_count_le n
    omega
  · intro h
    let j := (n+1).sqrt
    have hj : 0<j := by unfold j; omega
    have he : j^2≤n+1 := Nat.sqrt_le' _
    have hge : ¬ j^2≤n := by
      intro hn
      have hh := Nat.le_sqrt'.mpr hn
      unfold j at hh
      omega
    exact ⟨j,hj,by omega⟩

theorem noBranchStep_sameBits (n : ℕ) (h : ¬IsBranchStep n) :
    (n+1).sqrt=n.sqrt := by
  have h' := mt (branchStep_iff_newBit n).mpr h
  have h₁ := oldBit_count_le n
  have h₂ := newBit_count_le n
  omega

def oldBit (n : ℕ) : BranchBit n ↪ BranchBit (n+1) :=
  Fin.castLEEmb (oldBit_count_le n)

def restrictSheet (n : ℕ) (s : Sheet (n+1)) : Sheet n := s ∘ oldBit n

/-- Preserve the old bits and fill any new bit with the supplied
Boolean. At most one coordinate is new. -/
def fillSheet (n : ℕ) (s : Sheet n) (b : Bool) : Sheet (n+1) :=
  fun j => if h : j.val<n.sqrt then s ⟨j.val,h⟩ else b

theorem restrict_fillSheet (n : ℕ) (s : Sheet n) (b : Bool) :
    restrictSheet n (fillSheet n s b)=s := by
  funext j
  simp [restrictSheet,oldBit,fillSheet,j.isLt]

theorem fillSheet_eq_of_sameBits (n : ℕ) (hs : (n+1).sqrt=n.sqrt) (s : Sheet (n+1)) :
    fillSheet n (restrictSheet n s) false=s := by
  funext j
  have h : j.val<n.sqrt := by rw [← hs]; exact j.isLt
  simp [fillSheet,h,restrictSheet,oldBit]

def newestBit (n : ℕ) (hs : (n+1).sqrt=n.sqrt+1) : BranchBit (n+1) :=
  ⟨n.sqrt,by omega⟩

theorem fillSheet_newestBit (n : ℕ) (hs : (n+1).sqrt=n.sqrt+1)
    (s : Sheet n) (b : Bool) : fillSheet n s b (newestBit n hs)=b := by
  simp [fillSheet,newestBit]

theorem fillSheet_eq_of_newBit (n : ℕ) (hs : (n+1).sqrt=n.sqrt+1) (s : Sheet (n+1)) :
    fillSheet n (restrictSheet n s) (s (newestBit n hs))=s := by
  funext j
  have he := j.isLt
  by_cases hj : j.val<n.sqrt
  · simp [fillSheet,hj,restrictSheet,oldBit]
  · have hi : newestBit n hs=j := Fin.ext (by change n.sqrt=j.val; omega)
    simp [fillSheet,hj,hi]

/-- The folded edge is an old edge plus its chosen half. The copy
label of a freshly introduced bit is not retained. -/
def subdividedFoldEdge (n : ℕ) (e : Edges (n+1)) : Edges n×Bool :=
  (((cutEdgeIndex n e.1).1,restrictSheet n e.2),(cutEdgeIndex n e.1).2)

def sameBits_fold_equiv (n : ℕ) (h : ¬IsBranchStep n) :
    Edges (n+1) ≃ Edges n×Bool where
  toFun := subdividedFoldEdge n
  invFun e := ((cutEdgeIndex n).symm (e.1.1,e.2),fillSheet n e.1.2 false)
  left_inv e := by
    apply Prod.ext
    · exact (cutEdgeIndex n).left_inv e.1
    · exact fillSheet_eq_of_sameBits n (noBranchStep_sameBits n h) e.2
  right_inv e := by
    rcases e with ⟨⟨i,s⟩,b⟩
    simp only [subdividedFoldEdge,Equiv.apply_symm_apply,restrict_fillSheet]

def branch_fold_equiv (n : ℕ) (h : IsBranchStep n) :
    Edges (n+1) ≃ (Edges n×Bool)×Bool where
  toFun e := (subdividedFoldEdge n e,e.2 (newestBit n ((branchStep_iff_newBit n).mp h)))
  invFun e := ((cutEdgeIndex n).symm (e.1.1.1,e.1.2),fillSheet n e.1.1.2 e.2)
  left_inv e := by
    apply Prod.ext
    · exact (cutEdgeIndex n).left_inv e.1
    · exact fillSheet_eq_of_newBit n ((branchStep_iff_newBit n).mp h) e.2
  right_inv e := by
    rcases e with ⟨⟨⟨i,s⟩,b⟩,a⟩
    simp only [subdividedFoldEdge,Equiv.apply_symm_apply,restrict_fillSheet,fillSheet_newestBit]

/-- The weight of one entire old edge. Its two halves each carry
half this mass in the subdivided graph. -/
def edgeMass (n : ℕ) : ℚ := ((2:ℚ)^(n+n.sqrt))⁻¹

theorem edgeMass_total (n : ℕ) : (Fintype.card (Edges n):ℚ)*edgeMass n=1 := by
  rw [edges_card,Nat.cast_pow,Nat.cast_ofNat,edgeMass,
    mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]

theorem nonbranch_fold_mass (n : ℕ) (h : ¬IsBranchStep n) :
    edgeMass (n+1)=edgeMass n/2 := by
  have hs := noBranchStep_sameBits n h
  simp only [edgeMass,hs,show n+1+n.sqrt=n+n.sqrt+1 by omega,pow_succ]
  rw [mul_inv_rev,div_eq_mul_inv,mul_comm]

theorem branch_fold_mass (n : ℕ) (h : IsBranchStep n) :
    2*edgeMass (n+1)=edgeMass n/2 := by
  have hs := (branchStep_iff_newBit n).mp h
  simp only [edgeMass,hs,show n+1+(n.sqrt+1)=n+n.sqrt+2 by omega,pow_add]
  rw [mul_inv_rev,div_eq_mul_inv]
  norm_num
  ring

#print axioms branchStep_iff_newBit
#print axioms sameBits_fold_equiv
#print axioms branch_fold_equiv
#print axioms branch_fold_mass

end SparseBranching
