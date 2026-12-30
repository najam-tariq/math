module
public import Bridge.LayerIndex
public import Bridge.FixedSlice
public import CFSG.Timmesfeld.Orders.ExceptionalTwistedUnipotent

public section
namespace HS.Classified.Layers
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open Finset Descent
open scoped commutatorElement

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {τ : Tag} {d : ℕ} (w : Frame τ d)
variable (K : Type) [Field K]

@[expose] def Frame.dual : Frame τ d where
  k := w.k
  z := w.z
  u := w.v
  v := w.u
  hz := w.hz
  hu := w.hv
  hv := w.hu
  height := w.height
  u1 := w.v1
  v1 := w.u1
  complement i := (add_comm _ _).trans (w.complement i)
  neq i j := Ne.symm (w.neq j i)
  inj := by
    intro i j e
    apply w.inj
    apply add_left_cancel (a:=w.v i)
    rw [w.complement,e,w.complement]
  top := w.top
  scalar := w.scalar

theorem Frame.row_commutes : Pairwise (fun i j =>
    ∀ b c : Multiplicative K, Commute (pinnedHom τ K (w.u i) b) (pinnedHom τ K (w.u j) c)) :=
  fun i j hij b c => congrArg Subtype.val (w.uc i j hij b c).eq

@[expose] noncomputable def Frame.row : (Fin d → Multiplicative K) →* ModGL τ K :=
  MonoidHom.noncommPiCoprod (fun i => pinnedHom τ K (w.u i)) (w.row_commutes K)

theorem Frame.row_range :
    (w.row K).range = rootSpan τ K (Set.range w.u) := by
  simp only [Frame.row, MonoidHom.noncommPiCoprod_range, rootSpan, iSup_range,rootSubgroup_eq_range]
#print axioms Frame.row_range

theorem Frame.abelian :
    Descent.abelian (rootSpan τ K (Set.range w.u)) := by
  rw [← w.row_range]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  show w.row K x * w.row K y = w.row K y * w.row K x
  rw [←map_mul,←map_mul,mul_comm]

theorem Frame.central :
    Descent.central (rootSpan τ K (Set.range w.u)) (rootSubgroup τ K w.z) := by
  rw [← w.row_range, rootSubgroup_eq_range]
  rintro _ ⟨x,rfl⟩ _ ⟨z,rfl⟩
  apply Commute.symm
  rw [Frame.row,MonoidHom.noncommPiCoprod_apply]
  exact noncommProd_commute _ _ _ _ fun i _ =>
    (show Commute (pinnedHom τ K (w.u i) (x i)) (pinnedHom τ K w.z z) from
      congrArg Subtype.val (w.uz i (x i) z).eq).symm

theorem Frame.shear (h : ∀ i, (w.factor i:K) ≠ 0) :
    moves (rootSpan τ K (Set.range w.u)) (rootSpan τ K (Set.range w.v))
      (rootSubgroup τ K w.z) := by
  classical
  rw [← w.row_range,rootSubgroup_eq_range]
  rintro _ ⟨x,rfl⟩ hx _ ⟨z,rfl⟩
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 1 := by
    by_contra! h'
    exact hx ((congrArg (w.row K) (show x=1 from funext h')).trans (map_one _))
  let f := fun j => pinnedHom τ K (w.u j) (x j)
  have comm : Pairwise fun j k => Commute (f j) (f k) := fun _ _ e => w.row_commutes K e _ _
  let R := (univ.erase i).noncommProd f (comm.set_pairwise _)
  have hm : w.row K x = R * f i := by
    rw [Frame.row,MonoidHom.noncommPiCoprod_apply]
    exact (noncommProd_erase_mul univ (mem_univ i) f (comm.set_pairwise _)).symm
  have hxi : (x i).toAdd ≠ 0 := fun he => hi (Multiplicative.toAdd.injective he)
  let b := Multiplicative.ofAdd (z.toAdd / ((w.factor i:K)*(x i).toAdd))
  let g := pinnedHom τ K (w.v i) b
  have hg : g ∈ rootSubgroup τ K (w.v i) := by rw [rootSubgroup_eq_range]; exact ⟨b,rfl⟩
  have hle : rootSubgroup τ K (w.v i) ≤ rootSpan τ K (Set.range w.v) :=
    by unfold rootSpan; apply le_iSup₂_of_le (w.v i) (Set.mem_range_self i); exact le_rfl
  refine ⟨g,hle hg,?_⟩
  have hR : Commute g R := noncommProd_commute _ _ _ _
    (fun j hj => congrArg Subtype.val (w.vc i j (ne_of_mem_erase hj) b (x j)).eq)
  have he : (w.factor i:K)*b.toAdd*(x i).toAdd=z.toAdd := by
    rw [mul_comm _ b.toAdd,mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (h i) hxi)
  have hh := w.bracket i b (x i)
  rw [he,commutatorElement_def,mul_inv_eq_iff_eq_mul] at hh
  have heq : g*f i*g⁻¹ = f i*pinnedHom τ K w.z z :=
    congrArg Subtype.val (hh.trans (w.uz i (x i) z).eq.symm)
  rw [hm,←mul_assoc g,hR.eq,mul_assoc,mul_assoc,←mul_assoc g,heq,mul_assoc]

#print axioms Frame.abelian
#print axioms Frame.central
#print axioms Frame.shear

end HS.Classified.Layers
