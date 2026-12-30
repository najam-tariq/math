module

public import Witness.PolarCoefficients

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

def Tag (f : MulAut (P B)) (σ : RingAut K) :=
  ∀ v : V, v≠0 → ∃ w : V, ∃ c : Kˣ, w≠0 ∧ Coeff B f v w (fun t => (c:K)*σ t)

variable {f g : MulAut (P B)} {σ τ : RingAut K}

theorem tag_inner (x : P B) : Tag B (MulAut.conj x) 1 := by
  obtain ⟨x,rfl⟩ := (show Function.Surjective (proj B) from QuotientGroup.mk'_surjective _) x
  intro v hv
  refine ⟨x.val v,1,x.val.map_ne_zero_iff.mpr hv,fun t => ?_⟩
  change proj B x * root B v t * (proj B x)⁻¹=root B (x.val v) (1*t)
  rw [root_conj,one_mul]

theorem Tag.mul (hf : Tag B f σ) (hg : Tag B g τ) : Tag B (f*g) (σ*τ) := by
  intro v hv
  obtain ⟨y,a,hy,ha⟩ := hg v hv
  obtain ⟨w,b,hw,hb⟩ := hf y hy
  refine ⟨w,b*Units.map σ.toMonoidHom a,hw,fun t => ?_⟩
  rw [MulAut.mul_apply,ha t,hb _]
  dsimp only
  rw [map_mul,←mul_assoc]
  rfl

variable {p : ℕ} [Fact p.Prime] [CharP K p]

structure Setup (B : Form K V) (p : ℕ) : Prop where
  odd : Odd p
  two : (2:K)≠0
  divides : p ∣ Nat.card V
  nonzero : ∃ x : V, x≠0

omit [Fact p.Prime] in
theorem tag_unique (h : Setup B p) (hf : Tag B f σ) (hg : Tag B f τ) : σ=τ := by
  obtain ⟨v,hv⟩ := h.nonzero
  obtain ⟨x,a,hx,ha⟩ := hf v hv
  obtain ⟨y,b,hy,hb⟩ := hg v hv
  have he (t) : root B x (a.val*σ t)=root B y (b.val*τ t) := (ha t).symm.trans (hb t)
  obtain ⟨l,_,hl⟩ := root_line B h.odd hx (mul_ne_zero a.ne_zero (by simp)) (he 1)
  have hh (t) : l^2*(a.val*σ t)=b.val*τ t := by
    apply root_inj B h.odd hy
    have ht := he t
    rw [hl,root,tr_scale] at ht
    exact ht
  have h1 := hh 1
  simp only [map_one,mul_one] at h1
  ext t
  apply mul_left_cancel₀ b.ne_zero
  exact (by rw [←hh t,←mul_assoc,h1])

variable [Finite K] [Finite V]

theorem tagged (h : Setup B p) (f : MulAut (P B)) : ∃ σ : RingAut K, Tag B f σ := by
  obtain ⟨v,hv⟩ := h.nonzero
  obtain ⟨w,hw,he⟩ := root_image B h.odd h.two h.divides f hv
  choose φ hφ using he
  obtain ⟨σ,hσ⟩ := Coeff.std B h.odd h.two hv hw (show Coeff B f v w φ from hφ)
  refine ⟨σ,?_⟩
  intro x hx
  obtain ⟨g,_,hg⟩ := move_in B ⊤ (fun _ _ => Subgroup.mem_top _) hv hx
  obtain ⟨k,hk⟩ := (show Function.Surjective (proj B) from QuotientGroup.mk'_surjective _) (f (proj B g))
  refine ⟨k.val w,Units.mk0 (φ 1) (Coeff.nonzero B h.odd hv (show Coeff B f v w φ from hφ)),
    k.val.map_ne_zero_iff.mpr hw,fun t => ?_⟩
  change f (root B x t)=root B (k.val w) (φ 1 * σ t)
  rw [←hg,←root_conj,map_mul,map_mul,map_inv,hφ,hσ t,←hk,root_conj]

def signature (h : Setup B p) : MulAut (P B) →* RingAut K where
  toFun f := (tagged B h f).choose
  map_one' := tag_unique B h (tagged B h _).choose_spec (by
    simpa using tag_inner B (1:P B))
  map_mul' f g := tag_unique B h (tagged B h _).choose_spec
    (Tag.mul B (tagged B h f).choose_spec (tagged B h g).choose_spec)

def outerSignature (h : Setup B p) : OuterAut (P B) →* RingAut K :=
  QuotientGroup.lift _ (signature B h) (by
    rintro _ ⟨x,rfl⟩
    exact tag_unique B h (tagged B h _).choose_spec (tag_inner B x))

#print axioms tag_unique
#print axioms outerSignature

end
end HS.AlmostSimple.Polar
