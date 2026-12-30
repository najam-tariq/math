module

public import Witness.PolarSignature
public import Witness.ProjectiveFull

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

open ProjectiveFull
variable {p d : ℕ} [Finite V] [Finite K] [Fact p.Prime] [CharP K p]

abbrev out : MulAut (P B) →* OuterAut (P B) := QuotientGroup.mk' _

theorem compare_coeff (h : Setup B p) (hV : Nat.card V=Nat.card K^(2*d))
    {v x y : V} (hv : v≠0) (hx : x≠0) (hy : y≠0)
    {a b : Kˣ} {f g : MulAut (P B)}
    (hf : Coeff B f v x (fun t => a.val*t)) (hg : Coeff B g v y (fun t => b.val*t))
    (he : (QuotientGroup.mk a : Kˣ ⧸ Powers K 2)=QuotientGroup.mk b) :
    out B f=out B g := by
  obtain ⟨u,hu⟩ := QuotientGroup.eq.mp he
  change u^2=a⁻¹*b at hu
  have heq : a.val*(u.val)^2=b.val := by
    have ht : a*u^2=b := by rw [hu,mul_inv_cancel_left]
    exact congrArg Units.val ht
  obtain ⟨k,_,hk⟩ := move_in B ⊤ (fun _ _ => Subgroup.mem_top _) hx (smul_ne_zero u.ne_zero hy)
  let i := MulAut.conj (proj B k)
  have ht : ∀ t, (i*f) (root B v t)=g (root B v t) := by
    intro t
    rw [MulAut.mul_apply,hf t,hg t]
    change proj B k * root B x (a.val*t) * (proj B k)⁻¹=root B y (b.val*t)
    rw [root_conj,hk,root,tr_scale,root,←mul_assoc,mul_comm (u.val^2),heq]
  have hm : g⁻¹*(i*f) ∈ innerAut (P B) := by
    apply rigid B h.odd h.two h.divides hV hv
    intro t
    rw [MulAut.mul_apply,ht,←MulAut.mul_apply,inv_mul_cancel]
    rfl
  have hz : out B (g⁻¹*(i*f))=1 := (QuotientGroup.eq_one_iff _).mpr hm
  have hi : out B i=1 := (QuotientGroup.eq_one_iff _).mpr ⟨proj B k,rfl⟩
  rw [map_mul,map_inv,map_mul,hi,one_mul] at hz
  exact (inv_mul_eq_one.mp hz).symm

theorem kernel_le (h : Setup B p) (hV : Nat.card V=Nat.card K^(2*d)) :
    Nat.card (outerSignature B h).ker ≤ 2 := by
  classical
  obtain ⟨v,hv⟩ := h.nonzero
  have rep (x : (outerSignature B h).ker) : ∃ (f : MulAut (P B)) (w : V) (c : Kˣ),
      out B f=x.val ∧ w≠0 ∧ Coeff B f v w (fun t => c.val*t) := by
    obtain ⟨f,hf⟩ := (show Function.Surjective (out B) from QuotientGroup.mk'_surjective _) x.val
    have ht : outerSignature B h (out B f)=1 := hf.symm ▸ (show outerSignature B h x.val=1 from x.property)
    have he : Tag B f (signature B h f) := (tagged B h f).choose_spec
    rw [show signature B h f=1 from ht] at he
    obtain ⟨w,c,hw,hc⟩ := he v hv
    exact ⟨f,w,c,hf,hw,hc⟩
  choose f w c hf hw hc using rep
  let C : (outerSignature B h).ker → Kˣ ⧸ Powers K 2 := fun x => QuotientGroup.mk (c x)
  have hi : Function.Injective C := by
    intro x y he
    exact Subtype.ext ((hf x).symm.trans ((compare_coeff B h hV hv (hw x) (hw y)
      (hc x) (hc y) he).trans (hf y)))
  exact (Nat.card_le_card_of_injective C hi).trans (power_quotient_le K 2)

#print axioms compare_coeff
#print axioms kernel_le

end
end HS.AlmostSimple.Polar
