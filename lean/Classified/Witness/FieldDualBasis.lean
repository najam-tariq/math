module

public import Witness.FieldBasisAction

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

variable {x : PSL(n,K)} {u v a b : V K n}

theorem Edge.pair (h : Edge x u v) (hl : Same u a) (hr : Same v b) : b ⬝ᵥ a=0 := by
  obtain ⟨_,_,he⟩ := hl.symm
  obtain ⟨_,_,hf⟩ := hr.symm
  rw [he,hf,smul_dotProduct,dotProduct_smul,h.orth,smul_zero,smul_zero]

theorem Edge.rebase (h : Edge x u v) (hl : Same u a) (hr : Same v b) :
    ∃ c : K, Edge x a (c • b) := by
  obtain ⟨l,hl,rfl⟩ := hl
  obtain ⟨r,hr,rfl⟩ := hr
  have hp := h.pair (a:=a) (b:=b) ⟨l,hl,rfl⟩ ⟨r,hr,rfl⟩
  have hn : a≠0 := by intro he; exact h.left (by rw [he,smul_zero])
  have hm : b≠0 := by intro he; exact h.right (by rw [he,smul_zero])
  refine ⟨l*r,hn,smul_ne_zero (mul_ne_zero hl hr) hm,by rw [smul_dotProduct,hp,smul_zero],?_⟩
  refine Eq.trans ?_ h.value
  apply congrArg (project n)
  apply Subtype.ext
  change T a ((l*r) • b) = T (l • a) (r • b)
  rw [T,T,SemigroupAction.mul_smul,smul_vecMulVec,vecMulVec_smul]

def Preserves (f : MulAut (PSL(n,K))) : Prop :=
  ∀ i j (h : i≠j) (c : K), ∃ d : K, f (gen i j h c)=gen i j h d

variable {f : MulAut (PSL(n,K))} {U W : Labels K n}

theorem Labelling.frame (h : Labelling f U W) (hn : 3≤n) (ho : Oriented U W) :
    ∃ a b : Fin n → V K n, (∀ i j, b i ⬝ᵥ a j = if i=j then 1 else 0) ∧
      ∀ i j (hij : i≠j) (c : Kˣ), ∃ d : K, Edge (f (gen i j hij (c:K))) (a i) (d • b j) := by
  choose r hr using (show ∀ i : Fin n, ∃ j, i≠j from fun i => by
    obtain ⟨j,hj,_⟩ := field_third hn i i
    exact ⟨j,hj⟩)
  let a := fun i => U i (r i) 1
  let b := fun i => W (r i) i 1
  have hu (i j : Fin n) (hij : i≠j) (c : Kˣ) : Same (U i j c) (a i) :=
    ho.1 i j (r i) hij (hr i) c 1
  have hv (i j : Fin n) (hij : i≠j) (c : Kˣ) : Same (W i j c) (b j) := by
    simpa only [flip,neg_neg] using ho.2 j i (r j) hij.symm (hr j) (-c) (-1)
  have off (i j) (hij : i≠j) : b j ⬝ᵥ a i=0 :=
    (h.rank i j hij 1).pair (hu i j hij 1) (hv i j hij 1)
  have dia (i) : b i ⬝ᵥ a i≠0 := by
    intro hz
    obtain ⟨k,hik,hkr⟩ := field_third hn i (r i)
    obtain ⟨d,hd⟩ := (h.rank (r i) i (hr i).symm 1).rebase
      (hu _ _ (hr i).symm 1) (hv _ _ (hr i).symm 1)
    obtain ⟨e,he⟩ := (h.rank i k hik 1).rebase (hu _ _ hik 1) (hv _ _ hik 1)
    have hc := hd.comm_orth he (by rw [smul_dotProduct,hz,smul_zero])
      (by rw [smul_dotProduct,off _ _ hkr.symm,smul_zero])
    exact adjacent_ne (r i) i k (hr i).symm hkr.symm hik (one_ne_zero (α:=K))
      one_ne_zero (f.injective (by rw [map_mul,map_mul]; exact hc.eq))
  refine ⟨a,fun i => (b i ⬝ᵥ a i)⁻¹ • b i,?_,?_⟩
  · intro i j
    rw [smul_dotProduct,smul_eq_mul]
    split
    · subst j; exact inv_mul_cancel₀ (dia i)
    · rename_i hne
      rw [off _ _ (Ne.symm hne),mul_zero]
  · intro i j hij c
    exact (h.rank i j hij c).rebase (hu i j hij c)
      ((hv i j hij c).trans (Same.symm ⟨_,inv_ne_zero (dia j),rfl⟩))

theorem Labelling.normalize (h : Labelling f U W) (hn : 3≤n) (ho : Oriented U W) :
    ∃ g : Change K n, Preserves ((basisAut K n g)⁻¹*f) := by
  obtain ⟨a,b,hd,ha⟩ := h.frame hn ho
  let A : Mat K n := Matrix.of fun i j => a j i
  let B : Mat K n := Matrix.of b
  have hBA : B*A=1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hd i j
  let g : Change K n := ⟨A,B,mul_eq_one_comm.mp hBA,hBA⟩
  refine ⟨g,?_⟩
  intro i j hij c
  by_cases hc : c=0
  · exact ⟨0,by rw [hc,zero_gen,map_one]⟩
  obtain ⟨d,he⟩ := ha i j hij (Units.mk0 c hc)
  refine ⟨d,?_⟩
  have ht : basisAut K n g (gen i j hij d)=f (gen i j hij c) := by
    rw [gen,basis_apply]
    refine Eq.trans ?_ he.value
    apply congrArg (project n)
    apply Subtype.ext
    rw [basis_entry]
    rfl
  rw [MulAut.mul_apply,←ht,←MulAut.mul_apply,inv_mul_cancel]
  rfl

#print axioms Labelling.frame
#print axioms Labelling.normalize

end HS.AlmostSimple.FieldGeometry
