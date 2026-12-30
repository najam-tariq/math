module

public import Witness.BinarySixRepetition
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Block

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise

namespace HS.AlmostSimple

open BinarySixBlock

private abbrev K := ZMod 2
private abbrev Mat := Matrix (Fin 6) (Fin 6) K

private def upperMonoid : Submonoid (BinarySL 6) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' ha hb := Matrix.BlockTriangular.mul ha hb

/-- The upper triangular subgroup. Its diagonal is one because the field is binary. -/
def binarySixUpper : Subgroup (BinarySL 6) :=
  { upperMonoid with
    inv_mem' := fun {g} hg => show g⁻¹ ∈ upperMonoid by
      rw [← one_mul g⁻¹, ← pow_one g, ← pow_orderOf_eq_one g, ← pow_sub g (orderOf_pos g)]
      exact upperMonoid.pow_mem hg _ }

theorem binarySix_upper_mem (g : BinarySL 6) :
    g ∈ binarySixUpper ↔ g.val.BlockTriangular id := Iff.rfl

theorem binarySix_upper_diagonal (g : binarySixUpper) (i : Fin 6) : g.val.val i i = 1 := by
  have htri : g.val.val.BlockTriangular id := g.property
  have hp : ∏ j, g.val.val j j = 1 :=
    (Matrix.det_of_upperTriangular htri).symm.trans g.val.prop
  have hne : g.val.val i i ≠ 0 := by
    intro h
    exact one_ne_zero (hp.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
  exact (by decide : ∀ t : K, t ≠ 0 → t = 1) _ hne

private abbrev UpperPosition := {p : Fin 6 × Fin 6 // p.1 < p.2}

private def upperEntries (f : UpperPosition → K) : Mat :=
  fun i j => if h : i<j then f ⟨(i,j),h⟩ else if i=j then 1 else 0

private theorem upperEntries_tri (f : UpperPosition → K) : (upperEntries f).BlockTriangular id := by
  intro i j h
  change j < i at h
  simp [upperEntries,not_lt_of_gt h,ne_of_gt h]

private theorem upperEntries_det (f : UpperPosition → K) : (upperEntries f).det = 1 := by
  rw [Matrix.det_of_upperTriangular (upperEntries_tri f)]
  simp [upperEntries]

private def binarySixUpperEquiv : binarySixUpper ≃ (UpperPosition → K) where
  toFun g p := g.val.val p.val.1 p.val.2
  invFun f := ⟨⟨upperEntries f,upperEntries_det f⟩,upperEntries_tri f⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [upperEntries,h]
    · subst j
      simpa [upperEntries] using (binarySix_upper_diagonal g i).symm
    · have ht : g.val.val.BlockTriangular id := g.property
      simp [upperEntries,not_lt_of_gt h,ne_of_gt h,ht h]
  right_inv f := by
    funext p
    simp [upperEntries,p.property]

theorem binarySix_upper_card : Nat.card binarySixUpper = 32768 := by
  rw [Nat.card_congr binarySixUpperEquiv,Nat.card_fun,
    show Nat.card K=2 by rw [Nat.card_eq_fintype_card,ZMod.card],
    show Nat.card UpperPosition=15 by rw [Nat.card_eq_fintype_card]; decide +kernel]
  decide

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def binarySixSylow : Sylow 2 (BinarySL 6) := Sylow.ofCard binarySixUpper (by
  rw [binarySix_upper_card,binarySix_card,show (20158709760:ℕ)=2^15*615195 by decide]
  rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd (by decide)]
  decide)

@[simp] theorem binarySix_sylow_eq_upper : (binarySixSylow : Subgroup (BinarySL 6)) = binarySixUpper :=
  Sylow.coe_ofCard _ _

#print axioms binarySix_upper_card
#print axioms binarySix_sylow_eq_upper

private def upperElementary (i j : Fin 6) (h : i<j) : binarySixUpper :=
  ⟨binaryTransvection ⟨i,j,h.ne,1⟩,
    Matrix.blockTriangular_transvection (b:=id) h.le 1⟩

def binarySixTopRight : binarySixUpper :=
  upperElementary 0 5 (by decide)

private theorem center_comm_single (z : binarySixUpper)
    (hz : z ∈ Subgroup.center binarySixUpper) (i j : Fin 6) (h : i<j) :
    single i j 1 * z.val.val = z.val.val * single i j 1 := by
  have hc := (Subgroup.mem_center_iff.mp hz) (upperElementary i j h)
  have hm := congrArg (fun a : binarySixUpper => a.val.val) hc
  change (1+single i j 1)*z.val.val = z.val.val*(1+single i j 1) at hm
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one] at hm
  exact add_left_cancel hm

private theorem center_column_zero (z : binarySixUpper)
    (hz : z ∈ Subgroup.center binarySixUpper) (i j p : Fin 6) (h : i<j) (hp : p≠i) :
    z.val.val p i = 0 := by
  have hm := congrArg (fun M : Mat => M p j) (center_comm_single z hz i j h)
  change ((single i j 1 : Mat) * z.val.val) p j = (z.val.val * (single i j 1 : Mat)) p j at hm
  rw [Matrix.single_mul_apply_of_ne (h := hp), Matrix.mul_single_apply_same, mul_one] at hm
  exact hm.symm

private theorem center_row_zero (z : binarySixUpper)
    (hz : z ∈ Subgroup.center binarySixUpper) (i j q : Fin 6) (h : i<j) (hq : q≠j) :
    z.val.val j q = 0 := by
  have hm := congrArg (fun M : Mat => M i q) (center_comm_single z hz i j h)
  change ((single i j 1 : Mat) * z.val.val) i q = (z.val.val * (single i j 1 : Mat)) i q at hm
  rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne (hbj := hq),one_mul] at hm
  exact hm

private theorem center_off_diagonal (z : binarySixUpper)
    (hz : z ∈ Subgroup.center binarySixUpper) (i j : Fin 6) (h : i<j)
    (hex : i≠0 ∨ j≠5) : z.val.val i j=0 := by
  by_cases hj : j<5
  · let k : Fin 6 := ⟨j.val+1,by omega⟩
    exact center_column_zero z hz j k i (by change j.val<j.val+1; omega) h.ne
  · have h4 : j=5 := by omega
    have hi : i≠0 := hex.resolve_right (not_not_intro h4)
    let k : Fin 6 := ⟨i.val-1,by omega⟩
    exact center_row_zero z hz k i j (by change i.val - 1 < i.val; omega) h.ne.symm

/-- The only possible nonidentity central element is the top-right transvection. -/
theorem binarySix_upper_center_cases (z : binarySixUpper)
    (hz : z ∈ Subgroup.center binarySixUpper) : z=1 ∨ z=binarySixTopRight := by
  have hform : z.val.val = 1+single 0 5 (z.val.val 0 5) := by
    ext i j
    have htri : z.val.val.BlockTriangular id := z.property
    by_cases hi : i=0
    · subst i
      by_cases hj : j=5
      · subst j
        simp
      · rcases lt_trichotomy (0:Fin 6) j with h | h | h
        · simp [center_off_diagonal z hz 0 j h (Or.inr hj),h.ne,Matrix.single,Ne.symm hj]
        · subst j
          simp [Matrix.single,binarySix_upper_diagonal z 0]
        · omega
    · rcases lt_trichotomy i j with h | h | h
      · simp [h.ne,Matrix.single,Ne.symm hi,center_off_diagonal z hz i j h (Or.inl hi)]
      · subst j
        simp [Matrix.single,Ne.symm hi,binarySix_upper_diagonal z i]
      · simp [Matrix.single,Ne.symm hi,h.ne',htri h]
  rcases (by decide : ∀ a : K, a=0 ∨ a=1) (z.val.val 0 5) with h | h
  · left
    apply Subtype.ext
    apply Subtype.ext
    simpa [h] using hform
  · right
    apply Subtype.ext
    apply Subtype.ext
    change z.val.val = 1 + single 0 5 1
    rw [hform,h]

#print axioms binarySix_upper_center_cases

private theorem topRight_mul (g : binarySixUpper) : (single 0 5 1 : Mat)*g.val.val = single 0 5 1 := by
  ext i j
  have ht : g.val.val.BlockTriangular id := g.property
  by_cases hi : i=0
  · subst i
    rw [Matrix.single_mul_apply_same,one_mul]
    by_cases hj : j=5
    · subst j
      simpa using binarySix_upper_diagonal g 5
    · have hj' : j < 5 := by omega
      simp [Matrix.single,Ne.symm hj,ht hj']
  · rw [Matrix.single_mul_apply_of_ne (h := hi)]
    simp [Matrix.single,Ne.symm hi]

private theorem mul_topRight (g : binarySixUpper) : g.val.val*(single 0 5 1 : Mat) = single 0 5 1 := by
  ext i j
  have ht : g.val.val.BlockTriangular id := g.property
  by_cases hj : j=5
  · subst j
    rw [Matrix.mul_single_apply_same,mul_one]
    by_cases hi : i=0
    · subst i
      simpa using binarySix_upper_diagonal g 0
    · have hi' : 0 < i := Fin.pos_iff_ne_zero.mpr hi
      simp [Matrix.single,Ne.symm hi,ht hi']
  · rw [Matrix.mul_single_apply_of_ne (hbj := hj)]
    simp [Matrix.single,Ne.symm hj]

theorem binarySix_topRight_center : binarySixTopRight ∈ Subgroup.center binarySixUpper := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply Subtype.ext
  change g.val.val * (1+single 0 5 1) = (1+single 0 5 1) * g.val.val
  rw [Matrix.mul_add, Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,mul_topRight,topRight_mul]

theorem binarySix_topRight_ne_one : binarySixTopRight.val ≠ 1 := by
  intro h
  have he := congrArg (fun x : BinarySL 6 => x.val 0 5) h
  exact (by decide : binarySixTopRight.val.val 0 5 ≠ (1 : BinarySL 6).val 0 5) he

private theorem fixes_unique_center {G : Type*} [Group G] (H : Subgroup G)
    (k : MulAut G) (hm : H.map k.toMonoidHom = H) (t : H)
    (ht : t ∈ Subgroup.center H) (hne : t.val ≠ 1)
    (hcases : ∀ z : H, z ∈ Subgroup.center H → z=1 ∨ z=t) : k t.val = t.val := by
  have hkT : k t.val ∈ H := by
    have hmem : k t.val ∈ H.map k.toMonoidHom :=
      Subgroup.mem_map.mpr ⟨_,t.property,rfl⟩
    exact (congrArg (fun L : Subgroup G => k t.val ∈ L) hm).mp hmem
  let z : H := ⟨k t.val,hkT⟩
  have hz : z ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hy : y.val ∈ H.map k.toMonoidHom :=
      (congrArg (fun L : Subgroup G => y.val ∈ L) hm).mpr y.property
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp hy
    change k x = y.val at he
    have hc : x*t.val = t.val*x :=
      congrArg (fun w : H => w.val) ((Subgroup.mem_center_iff.mp ht) ⟨x,hx⟩)
    apply Subtype.ext
    change y.val * k t.val = k t.val * y.val
    rw [← he,← map_mul,← map_mul,hc]
  have hz' : z ≠ 1 := by
    intro h
    have hc : k t.val = 1 := congrArg (fun a : H => a.val) h
    exact hne (k.injective (hc.trans (map_one k).symm))
  exact congrArg (fun a : H => a.val) ((hcases z hz).resolve_left hz')

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
/-- Automorphisms preserve the conjugacy class of the nontrivial central
element of the upper unitriangular Sylow subgroup. -/
theorem binarySix_automorphism_topRight_conj (f : MulAut (BinarySL 6)) :
    ∃ g : BinarySL 6, f binarySixTopRight.val = MulAut.conj g binarySixTopRight.val := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (BinarySL 6) binarySixSylow (f • binarySixSylow)
  let k : MulAut (BinarySL 6) := MulAut.conj g⁻¹ * f
  have hk : k • binarySixSylow = binarySixSylow := by
    dsimp only [k]
    rw [SemigroupAction.mul_smul,← hg,Sylow.smul_def,← SemigroupAction.mul_smul,
      ← map_mul,inv_mul_cancel,map_one,one_smul]
  have hm : binarySixUpper.map k.toMonoidHom = binarySixUpper := by
    have hh := congrArg (fun S : Sylow 2 (BinarySL 6) => S.toSubgroup) hk
    change (k • binarySixSylow : Sylow 2 (BinarySL 6)).toSubgroup = binarySixSylow.toSubgroup at hh
    rw [Sylow.pointwise_smul_def,Subgroup.pointwise_smul_def,binarySix_sylow_eq_upper] at hh
    exact hh
  have he := fixes_unique_center binarySixUpper k hm binarySixTopRight
    binarySix_topRight_center binarySix_topRight_ne_one binarySix_upper_center_cases
  refine ⟨g,?_⟩
  have h := congrArg (MulAut.conj g) he
  simpa [k,MulAut.mul_apply,MulAut.conj_apply,mul_assoc] using h

#print axioms binarySix_topRight_center
#print axioms binarySix_automorphism_topRight_conj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- An automorphic image of the chosen transvection is one plus an outer
product of nonzero vectors with zero pairing. This is the 1953-element
search space for normalized second generator images. -/
theorem binarySix_automorphism_topRight_rankOne (f : MulAut (BinarySL 6)) :
    ∃ u v : Fin 6 → K, u ≠ 0 ∧ v ≠ 0 ∧ v ⬝ᵥ u = 0 ∧
      (f binarySixTopRight.val).val = 1 + vecMulVec u v := by
  obtain ⟨g,hg⟩ := binarySix_automorphism_topRight_conj f
  let a : Fin 6 → K := Pi.single 0 1
  let b : Fin 6 → K := Pi.single 5 1
  let u := g.val *ᵥ a
  let v := b ᵥ* (g⁻¹).val
  have raw_mul (x y : BinarySL 6) : x.val*y.val = (x*y).val := rfl
  have hInv : (g⁻¹).val*g.val = (1:Mat) := by
    rw [raw_mul,inv_mul_cancel]
    rfl
  have hInv' : g.val*(g⁻¹).val = (1:Mat) := by
    rw [raw_mul,mul_inv_cancel]
    rfl
  refine ⟨u,v,?_,?_,?_,?_⟩
  · intro hz
    have hu : (g⁻¹).val *ᵥ u = a := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec,hInv,Matrix.one_mulVec]
    rw [hz,Matrix.mulVec_zero] at hu
    exact (by decide : a ≠ 0) hu.symm
  · intro hz
    have hv : v ᵥ* g.val = b := by
      dsimp only [v]; rw [Matrix.vecMul_vecMul,hInv,Matrix.vecMul_one]
    rw [hz,Matrix.zero_vecMul] at hv
    exact (by decide : b ≠ 0) hv.symm
  · dsimp only [u,v]
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,hInv,Matrix.vecMul_one]
    decide
  · rw [hg]
    change g.val*(1+single 0 5 1)*(g⁻¹).val = 1+vecMulVec u v
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,hInv',Matrix.single_eq_single_vecMulVec_single,
      Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

#print axioms binarySix_automorphism_topRight_rankOne
end HS.AlmostSimple
