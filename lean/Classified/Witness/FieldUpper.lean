module

public import Witness.FieldRootLift

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

private abbrev Pos (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private theorem upper_diag_mul {A B : Mat K n} (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (i : Fin n) : (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hA h,zero_mul]
    · rw [hB h,mul_zero])

private def upperMonoid : Submonoid (SL(n,K)) where
  carrier := {g | g.val.BlockTriangular id ∧ ∀ i, g.val i i=1}
  one_mem' := ⟨Matrix.blockTriangular_one,Matrix.one_apply_eq⟩
  mul_mem' {a b} ha hb := by
    change (a.val*b.val).BlockTriangular id ∧ ∀ i, (a.val*b.val) i i=1
    refine ⟨Matrix.BlockTriangular.mul ha.1 hb.1,fun i => ?_⟩
    rw [upper_diag_mul ha.1 hb.1,ha.2 i,hb.2 i,one_mul]

/-- The upper unitriangular subgroup of the determinant-one matrices. -/
def upper (K : Type) [Field K] [Finite K] (n : ℕ) : Subgroup (SL(n,K)) :=
  { upperMonoid with
    inv_mem' := fun {g} hg => show g⁻¹ ∈ upperMonoid by
      rw [← one_mul g⁻¹, ← pow_one g, ← pow_orderOf_eq_one g, ← pow_sub g (orderOf_pos g)]
      exact (upperMonoid (K:=K) (n:=n)).pow_mem hg _ }

variable [Finite K]

private theorem upper_tri (g : upper K n) : g.val.val.BlockTriangular id := g.property.1

private theorem upper_diag (g : upper K n) (i : Fin n) : g.val.val i i = 1 :=
  g.property.2 i

private def upperEntries (f : Pos n → K) : Mat K n :=
  fun i j => if h : i<j then f ⟨(i,j),h⟩ else if i=j then 1 else 0

omit [Finite K] in
private theorem upperEntries_tri (f : Pos n → K) : (upperEntries f).BlockTriangular id := by
  intro i j h
  change j < i at h
  simp [upperEntries,not_lt_of_gt h,ne_of_gt h]

omit [Finite K] in
private theorem upperEntries_det (f : Pos n → K) : (upperEntries f).det = 1 := by
  rw [Matrix.det_of_upperTriangular (upperEntries_tri f)]
  simp [upperEntries]

private def upperEquiv : upper K n ≃ (Pos n → K) where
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

theorem upper_pgroup {p d : ℕ} [Fact p.Prime] (hq : Nat.card K=p^d) (n : ℕ) :
    IsPGroup p ((upper K n).map (project n)) := by
  apply IsPGroup.map
  apply IsPGroup.iff_card.mpr
  refine ⟨d*Nat.card (Pos n),?_⟩
  rw [Nat.card_congr (upperEquiv (K:=K) (n:=n)),Nat.card_fun,hq,pow_mul]

def lo (hn : 3≤n) : Fin n := ⟨0,by omega⟩
def hi (hn : 3≤n) : Fin n := ⟨n-1,by omega⟩

theorem ends (hn : 3≤n) : lo hn<hi hn := by
  change 0<n-1
  omega

theorem in_upper (i j : Fin n) (h : i<j) :
    elementary i j h.ne (1:K)∈upper K n := by
  refine ⟨?_,?_⟩
  · rw [elementary_raw]; exact Matrix.blockTriangular_transvection (b:=id) h.le 1
  · intro k
    rw [elementary_raw]
    by_cases hk : i=k
    · subst k; simp [Matrix.transvection,Matrix.single,h.ne']
    · simp [Matrix.transvection,Matrix.single,hk]

private theorem central_single (g : SL(n,K))
    (hc : ∀ u∈upper K n, Commute (project n u) (project n g))
    (i j : Fin n) (h : i<j) : single i j 1*g.val=g.val*single i j 1 := by
  have hu : (Pi.single i 1 : V K n)≠0 := by
    intro he
    simpa using congrFun he i
  have he := congrArg Subtype.val (comm_lift g (Pi.single i 1) (Pi.single j 1)
    (by rw [dotProduct_single_one]; simp [h.ne]) hu (hc _ (in_upper i j h)).symm).symm.eq
  change (elementary i j h.ne 1).val*g.val=g.val*(elementary i j h.ne 1).val at he
  rw [elementary_raw,Matrix.transvection,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one] at he
  exact add_left_cancel he

private theorem off_corner (hn : 3≤n) (g : SL(n,K)) (hc : ∀ u∈upper K n, Commute (project n u) (project n g))
    (i j : Fin n) (hne : i≠j) (hex : i≠lo hn ∨ j≠hi hn) : g.val i j=0 := by
  rcases hex with h|h
  · have hlt : lo hn< i := lt_of_le_of_ne (show 0≤ i.val from Nat.zero_le _) h.symm
    have hh := congrArg (fun M : Mat K n => M (lo hn) j) (central_single g hc _ _ hlt)
    try dsimp only at hh
    rw [Matrix.single_mul_apply_same,Matrix.mul_single_apply_of_ne (hbj:=hne.symm),one_mul] at hh
    exact hh
  · have hlt : j<hi hn := lt_of_le_of_ne (show j.val≤n-1 by omega) h
    have hh := congrArg (fun M : Mat K n => M i (hi hn)) (central_single g hc _ _ hlt)
    try dsimp only at hh
    rw [Matrix.single_mul_apply_of_ne (h:=hne),Matrix.mul_single_apply_same,mul_one] at hh
    exact hh.symm


theorem central_corner (hn : 3≤n) (g : SL(n,K))
    (hc : ∀ u∈upper K n, Commute (project n u) (project n g)) :
    ∃ a : K, project n g=gen (lo hn) (hi hn) (ends hn).ne a := by
  have diag (i : Fin n) : g.val i i=g.val (lo hn) (lo hn) := by
    by_cases e : i=lo hn
    · rw [e]
    have hlt : lo hn< i := lt_of_le_of_ne (show 0≤ i.val from Nat.zero_le _) (Ne.symm e)
    have he := congrArg (fun M : Mat K n => M (lo hn) i) (central_single g hc _ _ hlt)
    try dsimp only at he
    rwa [Matrix.single_mul_apply_same,Matrix.mul_single_apply_same,one_mul,mul_one] at he
  let c := g.val (lo hn) (lo hn)
  have tri : g.val.BlockTriangular id := by
    intro i j h
    change j< i at h
    exact off_corner hn g hc i j h.ne' (.inl (by intro he; subst i; exact (Nat.not_lt_zero j.val) h))
  have hd : c^Fintype.card (Fin n)=1 := by
    have he := (Matrix.det_of_upperTriangular tri).symm.trans g.prop
    simp_rw [diag] at he
    rwa [Finset.prod_const,Finset.card_univ] at he
  have hne : c≠0 := by
    intro h
    rw [h,Fintype.card_fin,zero_pow (by omega : n≠0)] at hd
    exact zero_ne_one hd
  let z : SL(n,K) := ⟨Matrix.scalar _ c,by
    simp only [Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ]; exact hd⟩
  have hz : project n z=1 := (QuotientGroup.eq_one_iff z).mpr
    (Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨c,hd,rfl⟩)
  let a := g.val (lo hn) (hi hn) / c
  have hg : g=z * elementary (lo hn) (hi hn) (ends hn).ne a := by
    apply Subtype.ext
    change g.val=Matrix.scalar _ c * (elementary _ _ _ a).val
    rw [Matrix.scalar_apply,←Matrix.smul_eq_diagonal_mul,elementary_raw,Matrix.transvection]
    ext i j
    by_cases e : i=j
    · subst j
      rw [diag i]
      by_cases hl : lo hn=i
      · subst i; simp [Matrix.single,(ends hn).ne',c]
      · simp [Matrix.single,hl,c]
    by_cases hl : i=lo hn
    · subst i
      by_cases hj : j=hi hn
      · subst j; simp [a,e,mul_div_cancel₀ _ hne]
      · simp [Matrix.single,off_corner hn g hc _ _ e (Or.inr hj),e,Ne.symm hj]
    · simp [Matrix.single,off_corner hn g hc _ _ e (Or.inl hl),e,Ne.symm hl]
  exact ⟨a,by rw [hg,map_mul,hz,one_mul]; rfl⟩

#print axioms upper_pgroup
#print axioms central_corner

end HS.AlmostSimple.FieldGeometry
