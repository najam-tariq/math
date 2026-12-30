module

public import Bridge.LayerCommute

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open OrbitDifference
open scoped commutatorElement
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {τ : Tag} {d : ℕ} (w : Frame τ d)
variable {K : Type} [Field K]

theorem Frame.not_opposite (i : Fin d) : w.v i ≠ -w.u i := by
  intro he
  have hv := congrFun he w.k
  rw [Pi.neg_apply,w.u1,w.v1] at hv
  norm_num at hv

theorem Frame.single (i : Fin d) : commPairs τ (w.v i) (w.u i) = [(1,1)] := by
  have hm := (root_commutator_formula.{0} τ (w.hv i) (w.hu i)
    (Ne.symm (w.neq i i)) (w.not_opposite i)).2.1
  apply list_eq_singleton_of_forall_eq _ (commPairs_nodup _ _) _
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hp⟩ := (hm _).mp h
    have h1 := w.only (w.v1 i).ge (w.u1 i).ge ha hb hp
    exact Prod.ext h1.1 h1.2.1
  · apply (hm _).mpr
    refine ⟨by decide,by decide,?_⟩
    simp only [one_smul,w.complement,w.hz]

@[expose] noncomputable def Frame.factor (i : Fin d) := commConst τ (w.v i) (w.u i) (1,1)

theorem Frame.factor_bound (i : Fin d) :
    1 ≤ |w.factor i| ∧ |w.factor i| ≤ RootOps.commConstBound τ :=
  (commConst_spec.{0} (w.hv i) (w.hu i) (Ne.symm (w.neq i i)) (w.not_opposite i)).1
    (1,1) (by rw [w.single]; simp)

#print axioms Frame.factor_bound

theorem Frame.laced (h : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (i : Fin d) :
    (w.factor i : K) ≠ 0 := by
  have hb := w.factor_bound i
  have hx : RootOps.commConstBound τ = 1 := by rcases h with rfl|rfl|rfl|rfl <;> rfl
  rw [hx] at hb
  have : w.factor i = 1 ∨ w.factor i = -1 := (abs_eq zero_le_one).mp (le_antisymm hb.2 hb.1)
  rcases this with h|h <;> simp [h]

theorem Frame.bracket (i : Fin d) (b a : Multiplicative K) :
    ⁅point K (w.v i) b, point K (w.u i) a⁆ =
      point K w.z (Multiplicative.ofAdd ((w.factor i:K)*b.toAdd*a.toAdd)) := by
  have hp := (commConst_spec (w.hv i) (w.hu i) (Ne.symm (w.neq i i))
    (w.not_opposite i)).2 K b.toAdd a.toAdd
  rw [w.single] at hp
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    one_smul,mul_one,pow_one,w.complement] at hp
  rw [commutatorElement_def]
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, point_apply,pinnedX_neg]
  exact hp

@[expose] noncomputable def Frame.directions (h : ∀ i, (w.factor i:K) ≠ 0) :
    Directions (Fin d) (Multiplicative K) (Multiplicative K) (adjointGroup τ K) where
  u i := point K (w.u i)
  v := point K w.z
  commute := fun i j hij => w.uc i j hij
  mix := w.uz
  shear i a ha z := by
    have hz : a.toAdd ≠ 0 := fun he => ha (Multiplicative.toAdd.injective he)
    let b := Multiplicative.ofAdd (z.toAdd / ((w.factor i:K)*a.toAdd))
    refine ⟨point K (w.v i) b,?_,fun j hj c => w.vc i j hj _ c⟩
    have he : (w.factor i:K) * b.toAdd * a.toAdd = z.toAdd := by
      rw [mul_comm _ b.toAdd, mul_assoc]
      exact div_mul_cancel₀ _ (mul_ne_zero (h i) hz)
    have h' := w.bracket i b a
    rw [he,commutatorElement_def, mul_inv_eq_iff_eq_mul] at h'
    exact h'.trans (w.uz i a z).eq.symm

#print axioms Frame.laced
#print axioms Frame.bracket
#print axioms Frame.directions
end HS.Classified.Layers
