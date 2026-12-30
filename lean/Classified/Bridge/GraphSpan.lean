module
public import Bridge.Invariant
import all Bridge.Descent
import CFSG.LieType.Chevalley.OddExceptionalOuterTwoRank
import CFSG.LieType.Chevalley.SylowOpposition
public section
namespace HS.Classified.Layers
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.Timmesfeld.ExceptionalOrders Descent
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {t : TwistTag} {d : ℕ} (w : Frame t.tag d)
variable {K : Type} [Field K] [Finite K] (σ : K ≃+* K) {p f : ℕ}
variable (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p^f)^t.order)
  (hσ : ∀ c, σ c = c^(p^f))

include hp hf hK hσ in
theorem period : ∀ g, (twistHom t K σ.toRingHom)^[t.order] g = g := by
  apply twistHom_iterate_order_of_pow_eq_one
  have he (m : ℕ) (x : K) : (σ.toRingHom ^ m) x = x ^ ((p^f)^m) := by
    induction m with
    | zero => rw [pow_zero,pow_zero,pow_one]; rfl
    | succ n ih =>
      rw [pow_succ' σ.toRingHom,RingHom.mul_def,RingHom.comp_apply,ih]
      exact (hσ _).trans (by rw [←pow_mul,pow_succ (p^f)])
  ext x
  letI := Fintype.ofFinite K
  rw [he,← hK,Nat.card_eq_fintype_card]
  exact FiniteField.pow_card _

include hp hf hK hσ in
theorem size_fixed (S : Set (Vec t.tag))
    (hS : ∀ v ∈ S, IsRoot t.tag v ∧ 0 < height v)
    (hi : ∀ v ∈ S, permLattice t.perm v ∈ S)
    (hc : ∀ α ∈ S, ∀ β ∈ S, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      IsRoot t.tag (a • α + b • β) → a • α + b • β ∈ S) :
    Nat.card (rootSpan t.tag K S ⊓ fix (twistHom t K σ.toRingHom) : Subgroup _) =
      (p^f)^S.ncard := by
  have hle := rootSpan_le_adjointGroup (τ:=t.tag) K S
  have he : rootSpan t.tag K S ⊓ fix (twistHom t K σ.toRingHom) =
      rootSpan t.tag K S ⊓ twistedFixedGroup t K σ.toRingHom := by
    ext x
    exact ⟨fun h => ⟨h.1,hle h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [he]
  exact card_rootSpan_inf_twistedFixedGroup (σ:=σ.toRingHom) σ.surjective
    (card_orbitField (t:=t) hp hf hK hσ) hS hi hc

theorem stable_span {S : Set (Vec t.tag)}
    (hS : ∀ v ∈ S, IsRoot t.tag v) (hi : ∀ v ∈ S, permLattice t.perm v ∈ S) :
    stable (twistHom t K σ.toRingHom) (rootSpan t.tag K S) := by
  have h : (rootSpan t.tag K S).map (twistHom t K σ.toRingHom) ≤ rootSpan t.tag K S := by
    rw [map_twistHom_rootSpan t K (σ:=σ.toRingHom) σ.surjective hS]
    exact rootSpan_mono (Set.image_subset_iff.mpr fun x hx => hi x hx)
  exact fun x hx => h ⟨x,hx,rfl⟩

theorem fixed_le_group {S : Set (Vec t.tag)}
    (hS : ∀ v ∈ S, IsRoot t.tag v ∧ 0 < height v) :
    rootSpan t.tag K S ⊓ fix (twistHom t K σ.toRingHom) ≤ graphFixedRootGroup t K σ.toRingHom := by
  refine le_trans ?_ (graphFixedPosUnipotent_le_graphFixedRootGroup t K _)
  intro x hx
  have hm : rootSpan t.tag K S ≤ posUnipotent t.tag K :=
    rootSpan_mono (fun v hv => hS v hv)
  exact ⟨hm hx.1,rootSpan_le_adjointGroup K S hx.1,hx.2⟩

#print axioms period
#print axioms size_fixed
#print axioms stable_span
#print axioms fixed_le_group

theorem pos_z : ∀ α ∈ ({w.z} : Set (Vec t.tag)), IsRoot t.tag α ∧ 0 < height α := by
  rintro _ rfl
  exact ⟨w.hz,positive w.hz (by rw [w.height];decide : 0 < w.z w.k)⟩

theorem stable_z (h : Invariant t w) : ∀ v ∈ ({w.z} : Set (Vec t.tag)), permLattice t.perm v ∈ ({w.z} : Set _) := by
  rintro _ rfl
  exact h.z

theorem root_singleton (K : Type) [Field K] :
    rootSpan t.tag K {w.z} = rootSubgroup t.tag K w.z := by simp [rootSpan]

theorem closed_z :
    ∀ α ∈ ({w.z} : Set _), ∀ β ∈ ({w.z} : Set _), ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      IsRoot t.tag (m • α + n • β) → m • α + n • β ∈ ({w.z} : Set _) := by
  rintro _ rfl _ rfl m n hm hn hh
  have h2 : 1 ≤ w.z w.k := by rw [w.height]; decide
  obtain ⟨rfl,rfl,he⟩ := w.only h2 h2 hm hn hh
  simpa only [one_smul,Set.mem_singleton_iff] using he

include hp hf hK hσ in
theorem fixed_z (h : Invariant t w) :
    Nat.card (rootSubgroup t.tag K w.z ⊓ fix (twistHom t K σ.toRingHom) : Subgroup _) = p^f := by
  have he := size_fixed σ hp hf hK hσ _ (pos_z w) (stable_z w h) (closed_z w)
  rwa [Set.ncard_singleton,pow_one,root_singleton] at he
#print axioms fixed_z

end HS.Classified.Layers
