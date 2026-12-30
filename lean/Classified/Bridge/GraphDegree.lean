module
public import Bridge.GraphSpan
import CFSG.LieType.Chevalley.OddExceptionalOuterTwoRank
import CFSG.LieType.Chevalley.SylowOpposition
public section

namespace HS.Classified.Layers
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.Timmesfeld.ExceptionalOrders Descent
open CFSG.LocalAnalysis.ComponentInitial
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {t : TwistTag} {d : ℕ} (w : Frame t.tag d)
variable {K : Type} [Field K] [Finite K] (σ : K ≃+* K) {p f : ℕ}
variable (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p^f)^t.order)
  (hσ : ∀ c, σ c = c^(p^f))

theorem fixed_under {U : Subgroup (ModGL t.tag K)} [Finite (ModGL t.tag K)]
    (x : ModGL t.tag K) (hx : x ∈ U ⊓ fix (twistHom t K σ.toRingHom)) :
    twistHom t K σ.toRingHom x = x := (fix_iff _ _).mp hx.2

theorem root_ab : abelian (rootSubgroup t.tag K w.z) := by
  rw [rootSubgroup_eq_range]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [commute_iff_eq,←map_mul,←map_mul,mul_comm]

include hp hf hK in
theorem z_exponent : ∀ z ∈ rootSubgroup t.tag K w.z, z^p = 1 := by
  have hp' := (show t.order = 2 ∨ t.order = 3 by cases t <;> decide)
  letI : CharP K p := finite_field_prime_power_characteristic hp
    (show 1 ≤ f*t.order from Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    (hK.trans (pow_mul p f t.order).symm)
  rw [rootSubgroup_eq_range]
  rintro _ ⟨x,rfl⟩
  have he : x^p = 1 := by
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul,CharP.cast_eq_zero K p]
  rw [←map_pow,he,map_one]

include hp hf hK hσ in
theorem twisted_degree (hi : Invariant t w) (X : Type) [Finite X]
    [MulAction (graphFixedRootGroup t K σ.toRingHom) X]
    [FaithfulSMul (graphFixedRootGroup t K σ.toRingHom) X] :
    (p^f)^d ≤ Nat.card X := by
  letI : Finite (ModGL t.tag K) := finite_modGL
  let T := twistHom t K σ.toRingHom
  let A := rootSpan t.tag K (Set.range w.u) ⊓ fix T
  let B := rootSpan t.tag K (Set.range w.v)
  let Z := rootSubgroup t.tag K w.z
  have hcA : Nat.card A = (p^f)^d := by
    have h := size_fixed σ hp hf hK hσ _ (pos_u w) (stable_u w hi) (closed_u w)
    rwa [Set.ncard_range_of_injective w.inj,Nat.card_fin] at h
  have hcZ : Nat.card Z = (p^f)^t.order := by
    rw [←hK]
    exact (Nat.card_congr (rootSubgroupEquiv t.tag K w.z).symm.toEquiv).trans
      (Nat.card_congr Multiplicative.toAdd)
  have hT : ∀ x, T^[t.order] x = x := period σ hp hf hK hσ
  have zstable : stable T Z := by
    rw [show Z = rootSpan t.tag K {w.z} from (root_singleton w K).symm]
    exact stable_span σ (fun α hα => (pos_z w α hα).1) (stable_z w hi)
  have hlen : t.order = 2 ∨ t.order = 3 := by cases t <;> decide
  have hne := transfer_survives T Z zstable (root_ab w) hp (z_exponent w hp hf hK)
    hlen (one_lt_pow₀ hp.one_lt (by omega : f≠0)) hcZ (fixed_z w σ hp hf hK hσ hi)
  rw [←hcA]
  have hZ : Z ⊓ fix T ≤ graphFixedRootGroup t K σ.toRingHom := by
    rw [show Z = rootSpan t.tag K {w.z} from (root_singleton w K).symm]
    exact fixed_le_group σ (pos_z w)
  have hv := w.shear K (w.laced t.isSimplyLaced)
  exact fixed_bound hlen hT (fixed_le_group σ (pos_u w)) (fixed_le_group σ (pos_u w.dual)) hZ
    (stable_span σ (fun v h => (pos_u w.dual v h).1) (stable_u w.dual (Invariant.dual w hi)))
    zstable (w.dual.abelian K) (root_ab w) (w.dual.central K)
    (fun x h => w.central K x h.1) (fixed_under σ) le_rfl
    (fun x h => hv x h.1) hne X

#print axioms root_ab
#print axioms z_exponent
#print axioms twisted_degree

include hp hf in
theorem twisted_index {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hi : Invariant t w) (h : TwistedChevalleyModel S t (p^f))
    (H : Subgroup S) (hne : H ≠ ⊤) : (p^f)^d ≤ H.index := by
  obtain ⟨F,_,_,γ,hF,hγ,⟨e⟩⟩ := exists_mulEquiv_graphFixedRootGroup_card t hp hf h
  let J := graphFixedRootGroup t F γ.toRingHom
  letI : MulAction J (S ⧸ H) := MulAction.compHom _ e.symm.toMonoidHom
  letI : FaithfulSMul J (S ⧸ H) :=
    ⟨fun hxy => e.symm.injective (HS.AlmostSimple.cosetAction_injective_of_simple H hne (Equiv.ext hxy))⟩
  exact twisted_degree w γ hp hf hF hγ hi (S ⧸ H)

#print axioms twisted_index

end HS.Classified.Layers
