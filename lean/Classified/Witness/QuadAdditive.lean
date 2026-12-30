module

public import Witness.QuadCone

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


def ConeMap (f : E ≃+ E) := ∀ x, Q (f x)=0 ↔ Q x=0

theorem additive_parameter {A G : Type} [AddCommGroup A] [Group G] [Finite A]
    (t : Multiplicative A →* G) (hi : Function.Injective t)
    (F : MulAut G) (hf : t.range.map F.toMonoidHom=t.range) :
    ∃ f : A ≃+ A, ∀ x, F (t (Multiplicative.ofAdd x))=t (Multiplicative.ofAdd (f x)) := by
  have hh (x : A) : ∃ y : A, F (t (Multiplicative.ofAdd x))=t (Multiplicative.ofAdd y) := by
    have hm : F (t (Multiplicative.ofAdd x))∈t.range := by
      rw [←hf]
      exact ⟨_,⟨_,rfl⟩,rfl⟩
    obtain ⟨y,hy⟩ := hm
    exact ⟨y.toAdd,hy.symm⟩
  choose f he using hh
  have hin : Function.Injective f := by
    intro x y h
    exact Multiplicative.ofAdd.injective (hi (F.injective (by rw [he,he,h])))
  refine ⟨{ Equiv.ofBijective f ⟨hin,Finite.surjective_of_injective hin⟩ with
    map_add' := ?_ },he⟩
  intro x y
  apply Multiplicative.ofAdd.injective
  apply hi
  change t (Multiplicative.ofAdd (f (x+y)))=t (Multiplicative.ofAdd (f x)*Multiplicative.ofAdd (f y))
  rw [←he,show Multiplicative.ofAdd (x+y)=Multiplicative.ofAdd x*Multiplicative.ofAdd y from rfl,
    map_mul,map_mul,he,he,map_mul]

theorem shared_equiv {G : Type} [Group G] (U : Subgroup G) (F : MulAut G)
    (hf : U.map F.toMonoidHom=U) (a : G) : Shared U (F a) ↔ Shared U a := by
  have hh (b) : F b∈U ↔ b∈U := by
    constructor
    · intro h
      rw [←hf] at h
      obtain ⟨c,hc,he⟩ := h
      exact F.injective he ▸ hc
    intro h
    rw [←hf]
    exact ⟨b,h,rfl⟩
  refine ⟨fun h => ?_,shared_map F hh⟩
  have he (b) : F.symm b∈U ↔ b∈U := by simpa using (hh (F.symm b)).symm
  simpa using shared_map F.symm he h

theorem cone_parameter [Finite K] [Finite E] (h : TwoPairs Q) (hr : Regular Q) (ht : TransNull Q)
    (F : MulAut (project (orth (plane Q))))
    (hf : (pointGroup Q h).map F.toMonoidHom=pointGroup Q h) :
    ∃ f : E ≃+ E, ConeMap Q f ∧ ∀ x, F (tr Q h x)=tr Q h (f x) := by
  obtain ⟨f,he⟩ := additive_parameter (pointMap Q h) (point_injective Q h) F hf
  refine ⟨f,fun x => ?_,he⟩
  change ∀ x, F (tr Q h x)=tr Q h (f x) at he
  rw [singular_criterion Q h hr ht,singular_criterion Q h hr ht,f.map_eq_zero_iff,
    ←he,shared_equiv _ F hf]

#print axioms cone_parameter

end
end HS.AlmostSimple.Quadratic
