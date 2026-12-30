module

public import Witness.UnitNormal

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

def scaleU (h : FieldSize K q) (n : ℕ) : Circle K q →* U K n where
  toFun z := ⟨diagonal (fun _ => z.val.val),diag_mem _ (fun _ => by
    rw [norm_pow h]; exact congrArg Units.val (show z.val^(q+1)=1 from z.property))⟩
  map_one' := Subtype.ext diagonal_one
  map_mul' a b := Subtype.ext (diagonal_mul_diagonal (fun _ : Fin n => a.val.val)
    (fun _ => b.val.val)).symm

theorem scale_trivial (h : FieldSize K q) (a : Circle K q) :
    scaleU h n a∈(unitAction K n).ker := by
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _) x
  change π K n (castConj (scaleU h n a) g)=π K n g
  apply congrArg (π K n)
  apply incl_inj
  rw [incl_cast,mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change diagonal (fun _ => a.val.val)*g.val=g.val*diagonal (fun _ => a.val.val)
  ext i j
  rw [diagonal_mul,mul_diagonal,mul_comm]

theorem action_dvd [Finite K] (h : FieldSize K q) (hn : 3≤n) :
    Nat.card (unitAction K n).range ∣ Nat.card (SU K n) := by
  let f := (scaleU h n).codRestrict (unitAction K n).ker (scale_trivial h)
  have hi : Function.Injective f := by
    intro a b he
    let i : Fin n := ⟨0,by omega⟩
    have hh := congrArg (fun z : (unitAction K n).ker => z.val.val i i) he
    apply Subtype.ext
    apply Units.ext
    simpa [f,scaleU] using hh
  have hd := Subgroup.card_dvd_of_injective f hi
  rw [kernel_size h] at hd
  have he : Nat.card (U K n)=(q+1)*Nat.card (SU K n) := by
    cases n with
    | zero => omega
    | succ m =>
      have ht := BinarySp.card_fibers (detClass (K:=K) (n:=m+1)) _ (det_fiber (K:=K) (n:=m))
      rw [norm_card h (star_one K) one_ne_zero] at ht
      exact ht
  have hk := (unitAction K n).ker.index_mul_card
  rw [Subgroup.index_ker,he] at hk
  apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0<q+1)
  rw [←hk,mul_comm (q+1)]
  exact Nat.mul_dvd_mul_left _ hd

#print axioms action_dvd

end
end HS.AlmostSimple.Hermitian
