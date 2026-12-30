module
public import Bridge.LayerSpan
public import Bridge.RootD4
public import Bridge.RootE6
import all Bridge.RootFrames

public section
namespace HS.Classified.Layers
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.Timmesfeld.ExceptionalOrders Descent
open scoped Pointwise
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {t : TwistTag} {d : ℕ} (w : Frame t.tag d) {K : Type} [Field K]

structure Invariant (t : TwistTag) {d : ℕ} (w : Frame t.tag d) : Prop where
  z : permLattice t.perm w.z = w.z
  u : ∀ i, ∃ j, w.u j = permLattice t.perm (w.u i)
  v : ∀ i, ∃ j, w.v j = permLattice t.perm (w.v i)

theorem checkD4 : Invariant .D4 frameD4 := by constructor <;> decide +kernel
theorem checkE6 : Invariant .E6 frameE6 := by constructor <;> decide +kernel

theorem Invariant.dual (h : Invariant t w) : Invariant t w.dual :=
  ⟨h.z,h.v,h.u⟩

theorem positive {τ : Tag} {x : Vec τ} (hx : IsRoot τ x)
    {k} (hk : 0 < x k) : 0 < height x := by
  have h := hx.nonneg_or_nonpos.resolve_right (fun he => hk.not_ge (he k))
  exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ => h j) (Ne.symm hx.height_ne_zero)

theorem pos_u (α : Vec t.tag) (ha : α ∈ Set.range w.u) : IsRoot t.tag α ∧ 0 < height α := by
  obtain ⟨i,rfl⟩ := ha
  exact ⟨w.hu i,positive (w.hu i) (by rw [w.u1 i];decide : 0 < w.u i w.k)⟩

theorem closed_u : ∀ α ∈ Set.range w.u, ∀ β ∈ Set.range w.u, ∀ m n : ℕ,
    1 ≤ m → 1 ≤ n → IsRoot t.tag (m • α + n • β) → m • α + n • β ∈ Set.range w.u := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ m n hm hn hs
  have hsum := (w.only (w.u1 i).ge (w.u1 j).ge hm hn hs).2.2
  exact (w.neq i j (add_right_cancel (hsum.trans (w.complement j).symm))).elim

theorem stable_u (h : Invariant t w) (α : Vec t.tag) (ha : α ∈ Set.range w.u) :
    permLattice t.perm α ∈ Set.range w.u := by
  obtain ⟨i,rfl⟩ := ha
  exact h.u i

#print axioms checkD4
#print axioms checkE6
#print axioms closed_u
end HS.Classified.Layers
