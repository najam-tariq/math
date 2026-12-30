module
public import Bridge.Directions
public import CFSG.LieType.Chevalley.RootCommutator
public import CFSG.Blueprint.ChevalleyRootGroupsTorus

/-! A root of degree two, and a family of degree-one pairs adding to it. -/
public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open OrbitDifference
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

abbrev Vec (τ : Tag) := Fin τ.rank → ℤ

structure Frame (τ : Tag) (d : ℕ) where
  k : Fin τ.rank
  z : Vec τ
  u : Fin d → Vec τ
  v : Fin d → Vec τ
  hz : IsRoot τ z
  hu : ∀ i, IsRoot τ (u i)
  hv : ∀ i, IsRoot τ (v i)
  height : z k = 2
  u1 : ∀ i, u i k = 1
  v1 : ∀ i, v i k = 1
  complement : ∀ i, v i + u i = z
  neq : ∀ i j, u i ≠ v j
  inj : Function.Injective u
  top : ∀ w, IsRoot τ w → 2 ≤ w k → w = z
  scalar : ∑ j, τ.cartan k j * z j = 1

variable {τ : Tag} {d : ℕ}
abbrev size (τ : Tag) := τ.rootCertificate.roots.length
abbrev entry (τ : Tag) (n : ℕ) := τ.rootCertificate.root n

@[expose] def check (k : Fin τ.rank) (z : ℕ) (u v : Fin d → ℕ) : Prop :=
  z < size τ ∧ entry τ z k = 2 ∧
  (∑ j, τ.cartan k j * entry τ z j) = 1 ∧
  (∀ m : Fin (size τ), 2 ≤ entry τ m k → m.val = z) ∧
  (∀ i, u i < size τ ∧ v i < size τ ∧ entry τ (u i) k = 1 ∧ entry τ (v i) k = 1 ∧
    ∀ j, entry τ (v i) j + entry τ (u i) j = entry τ z j) ∧
  (∀ i j, u i ≠ v j) ∧ (∀ i j, u i = u j → i=j)

instance (k : Fin τ.rank) (z : ℕ) (u v : Fin d → ℕ) : Decidable (check (τ:=τ) k z u v) := by
  unfold check
  infer_instance

theorem entry_root {n : ℕ} (hn : n < size τ) : IsRoot τ (entry τ n) :=
  RootCertificate.isRoot_root τ.rootCertificate_check n hn

theorem entry_eq {i j : ℕ} (hi : i < size τ) (hj : j < size τ)
    (he : entry τ i = entry τ j) : i=j := by
  let f : Fin (size τ) → {v // IsRoot τ v} := fun k => ⟨entry τ k,entry_root k.isLt⟩
  have sur : Function.Surjective f := by
    rintro ⟨v,hv⟩
    obtain ⟨n,hn,hv'⟩ := (RootCertificate.isRoot_iff τ.rootCertificate_check).mp hv
    exact ⟨⟨n,hn⟩,Subtype.ext hv'⟩
  have hc : Fintype.card (Fin (size τ)) = Fintype.card {v // IsRoot τ v} := by
    rw [Fintype.card_fin,card_isRoot, size,τ.rootCertificate_length]
  have hh := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,hc⟩
  exact congrArg Fin.val (hh.1 (show f ⟨i,hi⟩ = f ⟨j,hj⟩ from Subtype.ext he))

def frame (k : Fin τ.rank) (z : ℕ) (u v : Fin d → ℕ) (h : check (τ:=τ) k z u v) :
    Frame τ d where
  k := k
  z := entry τ z
  u i := entry τ (u i)
  v i := entry τ (v i)
  hz := entry_root h.1
  hu i := entry_root (h.2.2.2.2.1 i).1
  hv i := entry_root (h.2.2.2.2.1 i).2.1
  height := h.2.1
  u1 i := (h.2.2.2.2.1 i).2.2.1
  v1 i := (h.2.2.2.2.1 i).2.2.2.1
  complement i := funext (h.2.2.2.2.1 i).2.2.2.2
  neq i j e := h.2.2.2.2.2.1 i j (entry_eq (h.2.2.2.2.1 i).1 (h.2.2.2.2.1 j).2.1 e)
  inj := by
    intro i j he
    exact h.2.2.2.2.2.2 i j (entry_eq (h.2.2.2.2.1 i).1 (h.2.2.2.2.1 j).1 he)
  top := by
    intro w hw ht
    obtain ⟨m,hm,rfl⟩ := (RootCertificate.isRoot_iff τ.rootCertificate_check).mp hw
    have he : m = z := h.2.2.2.1 ⟨m,hm⟩ ht
    subst m; rfl
  scalar := h.2.2.1

#print axioms frame

end HS.Classified.Layers
