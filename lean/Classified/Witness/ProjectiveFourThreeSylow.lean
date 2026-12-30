module

public import Witness.ProjectiveFourThreeRepetition
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Block

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise

namespace HS.AlmostSimple.TernaryRankOne

private abbrev Pos := {p : Fin 4 × Fin 4 // p.1 < p.2}

private theorem upper_diag_mul {A B : Mat 4} (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (i : Fin 4) : (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hA h,zero_mul]
    · rw [hB h,mul_zero])

private def upperMonoid : Submonoid Four where
  carrier := {g | g.val.BlockTriangular id ∧ ∀ i, g.val i i=1}
  one_mem' := ⟨Matrix.blockTriangular_one,Matrix.one_apply_eq⟩
  mul_mem' {a b} ha hb := by
    change (a.val*b.val).BlockTriangular id ∧ ∀ i, (a.val*b.val) i i=1
    refine ⟨Matrix.BlockTriangular.mul ha.1 hb.1,fun i => ?_⟩
    rw [upper_diag_mul ha.1 hb.1,ha.2 i,hb.2 i,one_mul]

/-- The upper unitriangular subgroup of the determinant-one matrices. -/
def slFourThreeUpper : Subgroup Four :=
  { upperMonoid with
    inv_mem' := fun {g} hg => show g⁻¹ ∈ upperMonoid by
      rw [← one_mul g⁻¹, ← pow_one g, ← pow_orderOf_eq_one g, ← pow_sub g (orderOf_pos g)]
      exact upperMonoid.pow_mem hg _ }

private theorem upper_tri (g : slFourThreeUpper) : g.val.val.BlockTriangular id := g.property.1

private theorem upper_diag (g : slFourThreeUpper) (i : Fin 4) : g.val.val i i = 1 :=
  g.property.2 i

private def upperEntries (f : Pos → K) : Mat 4 :=
  fun i j => if h : i<j then f ⟨(i,j),h⟩ else if i=j then 1 else 0

private theorem upperEntries_tri (f : Pos → K) : (upperEntries f).BlockTriangular id := by
  intro i j h
  change j < i at h
  simp [upperEntries,not_lt_of_gt h,ne_of_gt h]

private theorem upperEntries_det (f : Pos → K) : (upperEntries f).det = 1 := by
  rw [Matrix.det_of_upperTriangular (upperEntries_tri f)]
  simp [upperEntries]

private def upperEquiv : slFourThreeUpper ≃ (Pos → K) where
  toFun g p := g.val.val p.val.1 p.val.2
  invFun f := ⟨⟨upperEntries f,upperEntries_det f⟩,
    upperEntries_tri f,fun i => by simp [upperEntries]⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [upperEntries,h]
    · subst j
      simpa [upperEntries] using (upper_diag g i).symm
    · simp [upperEntries,not_lt_of_gt h,ne_of_gt h,upper_tri g h]
  right_inv f := by
    funext p
    simp [upperEntries,p.property]

theorem slFourThree_upper_card : Nat.card slFourThreeUpper = 729 := by
  rw [Nat.card_congr upperEquiv,Nat.card_fun,
    show Nat.card K=3 by rw [Nat.card_eq_fintype_card,ZMod.card],
    show Nat.card Pos=6 by rw [Nat.card_eq_fintype_card]; decide +kernel]
  decide

private def projectUpper : slFourThreeUpper →* PSL(4,K) :=
  (project 4).comp slFourThreeUpper.subtype

private theorem projectUpper_injective : Function.Injective projectUpper := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g hg
  have he₁ : g.val ∈ Subgroup.center Four := (QuotientGroup.eq_one_iff _).mp hg
  obtain ⟨c,_,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp he₁
  have h00 := congrArg (fun A : Mat 4 => A 0 0) he
  change (Matrix.scalar (Fin 4) c) 0 0 = g.val.val 0 0 at h00
  rw [upper_diag] at h00
  have hc : c=1 := by simpa [Matrix.scalar_apply,Matrix.diagonal_apply_eq] using h00
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Subtype.ext
  rw [← he,hc]
  exact map_one (Matrix.scalar (Fin 4))

/-- The projective upper unitriangular subgroup retains all six entries. -/
def pslFourThreeUpper : Subgroup (PSL(4,K)) := projectUpper.range

private def upperProjective : slFourThreeUpper →* pslFourThreeUpper where
  toFun g := ⟨projectUpper g,⟨g,rfl⟩⟩
  map_one' := Subtype.ext (map_one projectUpper)
  map_mul' a b := Subtype.ext (map_mul projectUpper a b)

private noncomputable def upperProjectiveEquiv : slFourThreeUpper ≃* pslFourThreeUpper :=
  MulEquiv.ofBijective upperProjective
    ⟨fun a b h => projectUpper_injective (congrArg Subtype.val h),by
      rintro ⟨_,g,rfl⟩
      exact ⟨g,rfl⟩⟩

theorem pslFourThree_upper_card : Nat.card pslFourThreeUpper = 729 :=
  (Nat.card_congr upperProjectiveEquiv.symm.toEquiv).trans slFourThree_upper_card

private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

def pslFourThreeSylow : Sylow 3 (PSL(4,K)) := Sylow.ofCard pslFourThreeUpper (by
  rw [pslFourThree_upper_card,pslFourThree_card,show (6065280:ℕ)=3^6*8320 by decide]
  rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_three,Nat.factorization_eq_zero_of_not_dvd (by decide)]
  decide)

@[simp] theorem pslFourThree_sylow_eq_upper :
    (pslFourThreeSylow : Subgroup (PSL(4,K))) = pslFourThreeUpper :=
  Sylow.coe_ofCard _ _

private def upperElementary (i j : Fin 4) (h : i<j) (a : K) : slFourThreeUpper :=
  ⟨elementary i j h.ne a,by
    change (elementary i j h.ne a).val.BlockTriangular id ∧
      ∀ k, (elementary i j h.ne a).val k k=1
    rw [show (elementary i j h.ne a).val=1+single i j a from element_basis i j h.ne a]
    exact ⟨Matrix.blockTriangular_transvection (b:=id) h.le a,fun k => by
      by_cases hk : i=k
      · subst k; simp [Matrix.single,h.ne.symm]
      · simp [Matrix.single,hk]⟩⟩

def topRight (a : K) : slFourThreeUpper := upperElementary 0 3 (by decide) a

private theorem center_comm_single (z : slFourThreeUpper)
    (hz : z ∈ Subgroup.center slFourThreeUpper) (i j : Fin 4) (h : i<j) :
    single i j 1 * z.val.val = z.val.val * single i j 1 := by
  have hc := (Subgroup.mem_center_iff.mp hz) (upperElementary i j h 1)
  have hm := congrArg (fun a : slFourThreeUpper => a.val.val) hc
  change (elementary i j h.ne 1).val*z.val.val = z.val.val*(elementary i j h.ne 1).val at hm
  rw [show (elementary i j h.ne 1).val=1+single i j 1 from element_basis i j h.ne 1] at hm
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one] at hm
  exact add_left_cancel hm

private theorem center_column_zero (z : slFourThreeUpper)
    (hz : z ∈ Subgroup.center slFourThreeUpper) (i j p : Fin 4) (h : i<j) (hp : p≠i) :
    z.val.val p i = 0 := by
  have hm := congrArg (fun M : Mat 4 => M p j) (center_comm_single z hz i j h)
  change ((single i j 1 : Mat 4) * z.val.val) p j = (z.val.val * (single i j 1 : Mat 4)) p j at hm
  rw [Matrix.single_mul_apply_of_ne (h := hp), Matrix.mul_single_apply_same, mul_one] at hm
  exact hm.symm

private theorem center_row_zero (z : slFourThreeUpper)
    (hz : z ∈ Subgroup.center slFourThreeUpper) (i j q : Fin 4) (h : i<j) (hq : q≠j) :
    z.val.val j q = 0 := by
  have hm := congrArg (fun M : Mat 4 => M i q) (center_comm_single z hz i j h)
  change ((single i j 1 : Mat 4) * z.val.val) i q = (z.val.val * (single i j 1 : Mat 4)) i q at hm
  rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne (hbj := hq),one_mul] at hm
  exact hm

private theorem center_off_diagonal (z : slFourThreeUpper)
    (hz : z ∈ Subgroup.center slFourThreeUpper) (i j : Fin 4) (h : i<j)
    (hex : i≠0 ∨ j≠3) : z.val.val i j=0 := by
  by_cases hj : j<3
  · let k : Fin 4 := ⟨j.val+1,by omega⟩
    exact center_column_zero z hz j k i (by change j.val<j.val+1; omega) h.ne
  · have h4 : j=3 := by omega
    have hi : i≠0 := hex.resolve_right (not_not_intro h4)
    let k : Fin 4 := ⟨i.val-1,by omega⟩
    exact center_row_zero z hz k i j (by change i.val - 1 < i.val; omega) h.ne.symm

theorem slFourThree_upper_center_form (z : slFourThreeUpper)
    (hz : z ∈ Subgroup.center slFourThreeUpper) : ∃ a : K, z=topRight a := by
  refine ⟨z.val.val 0 3,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [show (topRight (z.val.val 0 3)).val.val=1+single 0 3 (z.val.val 0 3)
    from element_basis 0 3 (by decide) _]
  ext i j
  have ht := upper_tri z
  by_cases hi : i=0
  · subst i
    by_cases hj : j=3
    · subst j
      simp
    · rcases lt_trichotomy (0:Fin 4) j with h | h | h
      · simp [center_off_diagonal z hz 0 j h (Or.inr hj),h.ne,Matrix.single,Ne.symm hj]
      · subst j
        simp [Matrix.single,upper_diag z 0]
      · omega
  · rcases lt_trichotomy i j with h | h | h
    · simp [h.ne,Matrix.single,Ne.symm hi,center_off_diagonal z hz i j h (Or.inl hi)]
    · subst j
      simp [Matrix.single,Ne.symm hi,upper_diag z i]
    · simp [Matrix.single,Ne.symm hi,h.ne',ht h]

private theorem topRight_mul (a : K) (g : slFourThreeUpper) : (single 0 3 a : Mat 4)*g.val.val = single 0 3 a := by
  ext i j
  have ht : g.val.val.BlockTriangular id := upper_tri g
  by_cases hi : i=0
  · subst i
    rw [Matrix.single_mul_apply_same]
    by_cases hj : j=3
    · subst j
      simp [upper_diag g 3]
    · have hj' : j < 3 := by omega
      simp [Matrix.single,Ne.symm hj,ht hj']
  · rw [Matrix.single_mul_apply_of_ne (h := hi)]
    simp [Matrix.single,Ne.symm hi]

private theorem mul_topRight (a : K) (g : slFourThreeUpper) : g.val.val*(single 0 3 a : Mat 4) = single 0 3 a := by
  ext i j
  have ht : g.val.val.BlockTriangular id := upper_tri g
  by_cases hj : j=3
  · subst j
    rw [Matrix.mul_single_apply_same]
    by_cases hi : i=0
    · subst i
      simp [upper_diag g 0]
    · have hi' : 0 < i := Fin.pos_iff_ne_zero.mpr hi
      simp [Matrix.single,Ne.symm hi,ht hi']
  · rw [Matrix.mul_single_apply_of_ne (hbj := hj)]
    simp [Matrix.single,Ne.symm hj]

theorem slFourThree_topRight_center (a : K) : topRight a ∈ Subgroup.center slFourThreeUpper := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply Subtype.ext
  change g.val.val * (topRight a).val.val = (topRight a).val.val * g.val.val
  rw [show (topRight a).val.val=1+single 0 3 a from element_basis 0 3 (by decide) a]
  rw [Matrix.mul_add, Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,mul_topRight,topRight_mul]

private theorem center_of_map (z : slFourThreeUpper)
    (hz : z∈Subgroup.center slFourThreeUpper) :
    upperProjective z ∈ Subgroup.center pslFourThreeUpper := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨w,rfl⟩ := upperProjectiveEquiv.surjective y
  change upperProjective w * upperProjective z = upperProjective z * upperProjective w
  rw [←map_mul,←map_mul,(Subgroup.mem_center_iff.mp hz) w]

private theorem center_back (z : slFourThreeUpper)
    (hz : upperProjective z ∈ Subgroup.center pslFourThreeUpper) :
    z∈Subgroup.center slFourThreeUpper := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply upperProjectiveEquiv.injective
  change upperProjective (y*z) = upperProjective (z*y)
  rw [map_mul,map_mul]
  exact (Subgroup.mem_center_iff.mp hz) (upperProjective y)

/-- Every automorphic image of the top-right transvection is conjugate
to a top-right transvection. This property refers to the projective
group; it does not assume the automorphism lifts to the matrix group. -/
theorem pslFourThree_automorphism_topRight (f : MulAut (PSL(4,K))) :
    ∃ (g : PSL(4,K)) (a : K),
      f (projectUpper (topRight 1)) = MulAut.conj g (projectUpper (topRight a)) := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (PSL(4,K)) pslFourThreeSylow (f • pslFourThreeSylow)
  let k : MulAut (PSL(4,K)) := MulAut.conj g⁻¹ * f
  have hk : k • pslFourThreeSylow = pslFourThreeSylow := by
    dsimp only [k]
    rw [SemigroupAction.mul_smul,← hg,Sylow.smul_def,← SemigroupAction.mul_smul,
      ← map_mul,inv_mul_cancel,map_one,one_smul]
  have hm : pslFourThreeUpper.map k.toMonoidHom = pslFourThreeUpper := by
    have hh := congrArg (fun S : Sylow 3 (PSL(4,K)) => S.toSubgroup) hk
    change (k • pslFourThreeSylow : Sylow 3 (PSL(4,K))).toSubgroup = pslFourThreeSylow.toSubgroup at hh
    rw [Sylow.pointwise_smul_def,Subgroup.pointwise_smul_def,pslFourThree_sylow_eq_upper] at hh
    exact hh
  let t := upperProjective (topRight 1)
  have ht := center_of_map (topRight 1) (slFourThree_topRight_center 1)
  have hkT : k t.val ∈ pslFourThreeUpper := by
    have hmem : k t.val ∈ pslFourThreeUpper.map k.toMonoidHom :=
      Subgroup.mem_map.mpr ⟨_,t.property,rfl⟩
    exact (congrArg (fun S : Subgroup (PSL(4,K)) => k t.val ∈ S) hm).mp hmem
  let w : pslFourThreeUpper := ⟨k t.val,hkT⟩
  have hw : w ∈ Subgroup.center pslFourThreeUpper := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hy : y.val ∈ pslFourThreeUpper.map k.toMonoidHom  :=
      (congrArg (fun S : Subgroup (PSL(4,K)) => y.val ∈ S) hm).mpr y.property
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp hy
    change k x = y.val at he
    have hc : x*t.val = t.val*x :=
      congrArg (fun u : pslFourThreeUpper => u.val) ((Subgroup.mem_center_iff.mp ht) ⟨x,hx⟩)
    apply Subtype.ext
    change y.val * k t.val = k t.val * y.val
    rw [← he,←map_mul,←map_mul,hc]
  obtain ⟨z,hz⟩ := upperProjectiveEquiv.surjective w
  have hz' : upperProjective z ∈ Subgroup.center pslFourThreeUpper := hz ▸ hw
  obtain ⟨a,rfl⟩ := slFourThree_upper_center_form z (center_back z hz')
  have he : projectUpper (topRight a)=k (projectUpper (topRight 1)) :=
    congrArg (fun u : pslFourThreeUpper => u.val) hz
  refine ⟨g,a,?_⟩
  have h := congrArg (MulAut.conj g) he.symm
  simpa [k,MulAut.mul_apply,MulAut.conj_apply,mul_assoc] using h

theorem pslFourThree_automorphism_topRight_rankOne (f : MulAut (PSL(4,K))) :
    ∃ (u v : V 4) (h : v ⬝ᵥ u=0),
      f (project 4 (topRight 1).val) = project 4 (element u v h) := by
  obtain ⟨g,a,hg⟩ := pslFourThree_automorphism_topRight f
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Four) g
  let u : V 4 := Pi.single 0 1
  have ht : (topRight a).val∈rootGroup u :=
    ⟨Pi.single 3 a,by rw [dotProduct_single_one]; simp,rfl⟩
  obtain ⟨v,hv,h⟩ := conj_root_mem x ht
  refine ⟨x.val *ᵥ u,v,hv,?_⟩
  change f (project 4 (topRight 1).val)=project 4 (element _ _ _)
  change f (project 4 (topRight 1).val) =
    MulAut.conj (project 4 x) (project 4 (topRight a).val) at hg
  rw [hg,MulAut.conj_apply,←map_inv,←map_mul,←map_mul]
  exact congrArg (project 4) (Subtype.ext h)

#print axioms pslFourThree_automorphism_topRight_rankOne
#print axioms slFourThree_upper_center_form
#print axioms slFourThree_topRight_center
#print axioms slFourThree_upper_card
#print axioms pslFourThree_upper_card
#print axioms pslFourThree_sylow_eq_upper
end HS.AlmostSimple.TernaryRankOne
