module

public import Witness.FieldOrders

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

theorem basis_eq (g : Change K n) (i j r s : Fin n) (h : i≠j) (h' : r≠s) (a : K)
    (he : basisAut K n g (gen i j h 1)=gen r s h' a) :
    g.val*single i j 1=single r s a*g.val := by
  have h0 : (Pi.single r 1 : V K n)≠0 := by
    intro hz
    simpa using congrFun hz r
  have h1 : (elementary r s h' a).val *ᵥ Pi.single r 1=Pi.single r 1 := by
    rw [elementary,mulVec_element,dotProduct_single_one]
    simp [h']
  have h2 : ((convert g (elementary i j h 1)).val-1) *
      ((convert g (elementary i j h 1)).val-1)=0 := by
    have hd : (g⁻¹).val.row j ⬝ᵥ g.val.col i=0 := by
      change ((g⁻¹).val*g.val) j i=0
      rw [show (g⁻¹).val*g.val=1 from g.inv_val,Matrix.one_apply_ne h.symm]
    rw [basis_entry,one_smul,add_sub_cancel_left,vecMulVec_mul_vecMulVec,hd,
      zero_smul,vecMulVec_zero]
  have ht := lift_eq h0 h1 h2 he
  have hw := congrArg Subtype.val ht
  change g.val*(elementary i j h 1).val*(g⁻¹).val=(elementary r s h' a).val at hw
  have hz := congrArg (fun M : Mat K n => M*g.val) hw
  try dsimp only at hz
  rw [Matrix.mul_assoc,show (g⁻¹).val*g.val=1 from g.inv_val,Matrix.mul_one,
    elementary_raw,elementary_raw,Matrix.transvection,Matrix.transvection,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul] at hz
  exact add_left_cancel hz

theorem graph_not_semi (hn : 3≤n) : ¬Semi (graph K n) := by
  rintro ⟨g,σ,he⟩
  have hz : g.val=0 := by
    ext l i
    obtain ⟨j,hij,hjl⟩ := field_third hn i l
    have h1 := congrArg (fun f : MulAut (PSL(n,K)) => f (gen i j hij 1)) he
    try dsimp only at h1
    rw [graph_gen,MulAut.mul_apply,field_gen,map_one] at h1
    have hc := congrArg (fun M : Mat K n => M l j) (basis_eq g i j j i hij hij.symm _ h1.symm)
    try dsimp only at hc
    rw [Matrix.mul_single_apply_same,Matrix.single_mul_apply_of_ne (h:=hjl.symm),mul_one] at hc
    exact hc
  have hh := g.val_inv
  rw [hz,Matrix.zero_mul] at hh
  have h := congrArg (fun M : Mat K n => M (lo hn) (lo hn)) hh
  simp at h

open ProjectiveFull

theorem fixes_trivial (hn : 3≤n) (g : PGL(n,K))
    (hf : ∀ i j (h : i≠j), projectiveBasis K n g (gen i j h 1)=gen i j h 1) :
    g=1 := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  have he (i j) (h : i≠j) := basis_eq g i j i j h h 1 (hf i j h)
  apply (QuotientGroup.eq_one_iff g).mpr
  rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨g.val (lo hn) (lo hn),?_⟩
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq]
    by_cases h : lo hn=i
    · rw [h]
    have hh := congrArg (fun M : Mat K n => M (lo hn) i) (he _ _ h)
    try dsimp only at hh
    rwa [Matrix.mul_single_apply_same,Matrix.single_mul_apply_same,mul_one,one_mul] at hh
  · obtain ⟨k,_,hkj⟩ := field_third hn i j
    have hh := congrArg (fun M : Mat K n => M i k) (he j k hkj.symm)
    try dsimp only at hh
    rw [Matrix.mul_single_apply_same,Matrix.single_mul_apply_of_ne (h:=hij),mul_one] at hh
    simp [Matrix.scalar_apply,hij,hh]

theorem semi_unique (hn : 3≤n) {g h : PGL(n,K)} {σ τ : K ≃+* K}
    (he : projectiveBasis K n g * fieldAut n σ=projectiveBasis K n h * fieldAut n τ) :
    g=h ∧ σ=τ := by
  have hg : g=h := by
    apply inv_mul_eq_one.mp
    apply fixes_trivial hn
    intro i j hij
    have ht := congrArg (fun f : MulAut (PSL(n,K)) => f (gen i j hij 1)) he
    try dsimp only at ht
    rw [MulAut.mul_apply,MulAut.mul_apply,field_gen,field_gen,map_one,map_one] at ht
    rw [map_mul,map_inv,MulAut.mul_apply,←ht,←MulAut.mul_apply,inv_mul_cancel]
    rfl
  subst h
  refine ⟨rfl,?_⟩
  ext a
  have ht := congrArg (fun f : MulAut (PSL(n,K)) => f (gen _ _ (ends hn).ne a)) (mul_left_cancel he)
  try dsimp only at ht
  rw [field_gen,field_gen] at ht
  exact gen_inj _ _ (ends hn).ne ht

theorem semi_card (hn : 3≤n) :
    Nat.card (semis K n)=Nat.card (PGL(n,K))*Nat.card (K ≃+* K) := by
  let F : PGL(n,K) × (K ≃+* K) → semis K n := fun x =>
    ⟨projectiveBasis K n x.1 * fieldAut n x.2,by
      obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective x.1
      exact ⟨g,x.2,by rw [←hg]; rfl⟩⟩
  have hi : Function.Injective F := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have ht := semi_unique (g:=a) (h:=c) (σ:=b) (τ:=d) hn (congrArg Subtype.val he)
    exact Prod.ext ht.1 ht.2
  have hs : Function.Surjective F := by
    rintro ⟨f,g,σ,rfl⟩
    exact ⟨(ProjGenLinGroup.mk g,σ),Subtype.ext rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩),Nat.card_prod]

#print axioms semi_card
#print axioms graph_not_semi

end HS.AlmostSimple.FieldGeometry
