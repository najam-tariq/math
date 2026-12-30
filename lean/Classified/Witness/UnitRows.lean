module

public import Witness.UnitFrame

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix FieldRankOne
open scoped MatrixGroups
variable {n d q : ℕ}

def rows (H : Plane K n (d+1)) : ShearRows K d →* PSU K n :=
  (QuotientGroup.mk' _).comp ((hyper H).comp (shear K d))

theorem rows_inj [Finite K] (h : FieldSize K q) (hn : 3≤n)
    (H : Plane K n (d+1)) : Function.Injective (rows H) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨a,_,_,ha⟩ := center_scalar h hn (g:=hyper H (shear K d x))
    ((QuotientGroup.eq_one_iff _).mp hx)
  have he := scalar_left H _ a ha
  apply Multiplicative.toAdd.injective
  funext i
  have hi := congrArg (fun M : Rect K (d+1) (d+1) => M 0 i.succ) he
  change (1+vecMulVec (Pi.single 0 1) (FieldRankOne.row x) : Rect K (d+1) (d+1)) 0 i.succ =
    (Matrix.scalar _ a) 0 i.succ at hi
  have hne : (0:Fin (d+1))≠i.succ := (Fin.succ_ne_zero _).symm
  simpa [Matrix.scalar_apply,vecMulVec_apply,hne,FieldRankOne.row] using hi

theorem rows_degree [Finite K] (h : FieldSize K q) (hd : 3≤d) (hn : 2*d≤n)
    (α : Type) [Finite α] [MulAction (PSU K n) α] [FaithfulSMul (PSU K n) α] :
    q^(2*(d-1))≤Nat.card α := by
  obtain ⟨k,rfl⟩ : ∃ k, d=k+3 := ⟨d-3,by omega⟩
  obtain ⟨H⟩ := plane_nonempty h hn
  have he : Nat.card (ShearRows K (k+2))=q^(2*(k+2)) := by
    rw [Nat.card_congr (Multiplicative.toAdd : ShearRows K (k+2) ≃ V K (k+2)),
      Nat.card_fun,Nat.card_fin,h.card,pow_mul]
  rw [show k+3-1=k+2 by omega,←he]
  apply degree_ge_of_conjugate_subgroup (rows H) (rows_inj h (by omega) H)
  intro x y hx hy
  obtain ⟨g,hg⟩ := isConj_iff.mp ((shear_to_ones x hx).trans (shear_to_ones y hy).symm)
  let π := (QuotientGroup.mk' (Subgroup.center (SU K n))).comp (hyper H)
  exact ⟨π g,by have h := congrArg π hg; rw [map_mul,map_mul,map_inv] at h; exact h⟩

#print axioms rows_degree

end
end HS.AlmostSimple.Hermitian
