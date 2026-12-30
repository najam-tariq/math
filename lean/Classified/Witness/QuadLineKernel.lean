module

public import Witness.QuadAllAxes

@[expose] public section

open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem same_factor {T : orth Q} (ht : ∀ x, Q x=0 → ∃ a : K, T.val x=a • x)
    (hv : Q v=0) (hw : Q w=0) (hp : polar Q v w=0)
    (hl : E →ₗ[K] K) (hlv : hl v=1) (hlw : hl w=0)
    {a : K} (ha : T.val v=a • v) : T.val w=a • w := by
  obtain ⟨b,hb⟩ := ht w hw
  obtain ⟨c,hc⟩ := ht (v+w) (by rw [QuadraticMap.map_add Q,hv,hw,hp,zero_add,zero_add])
  rw [map_add,ha,smul_add] at hc
  have he := congrArg hl hc
  rw [hb,map_add,map_add,map_smul,map_smul,map_smul,map_smul,hlv,hlw] at he
  have h : a=c := by simpa using he
  rw [←h] at hc
  exact add_left_cancel hc

theorem line_kernel (h : TwoPairs Q) (T : orth (plane Q))
    (ht : ∀ x, plane Q x=0 → ∃ a : K, T.val x=a • x) :
    ∃ a : K, ∀ x, T.val x=a • x := by
  obtain ⟨a,ha⟩ := ht _ (left_zero Q)
  obtain ⟨b,hb⟩ := ht _ (right_zero Q)
  have hm (x : E) (hx : Q x=0) : T.val (mid K x)=a • mid K x :=
    same_factor _ ht (left_zero Q) ((mid_eval Q _).trans hx) (by rw [left_pair]; rfl)
      (LinearMap.fst K K (K × E)) rfl rfl ha
  have he : a=b := by
    obtain ⟨x,y,_,_,hx,_,hp,_⟩ := h
    have hn : mid K x≠0 := by
      intro e
      have e' : x=0 := congrArg (fun t => t.2.2) e
      simp [e'] at hp
    apply smul_left_injective K hn
    change a • mid K x=b • mid K x
    rw [←hm x hx]
    exact same_factor _ ht (right_zero Q) ((mid_eval Q _).trans hx) (by rw [right_pair]; rfl)
      ((LinearMap.fst K K E).comp (LinearMap.snd K K (K × E))) rfl rfl hb
  subst b
  have hu : ∀ x, T.val (mid K x)=a • mid K x := by
    apply singular_generate Q h (fun x => T.val (mid K x)=a • mid K x) hm
    intro x y hx hy
    rw [show mid K (x-y)=mid K x-mid K y by simp [mid],map_sub,hx,hy,smul_sub]
  refine ⟨a,fun x => ?_⟩
  have hx : x=x.1 • left K E + x.2.1 • right K E + mid K x.2.2 := by
    ext <;> simp [left,right,mid]
  generalize x.1=r, x.2.1=s, x.2.2=t at hx
  rw [hx,map_add,map_add,map_smul,map_smul,ha,hb,hu,smul_add,smul_add,
    smul_comm r a,smul_comm s a]

#print axioms line_kernel

end
end HS.AlmostSimple.Quadratic
