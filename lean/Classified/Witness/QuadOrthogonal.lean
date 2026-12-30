module

public import Witness.QuadComplement
public import Witness.QuadCentralFix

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


variable {p : ℕ} [Fact p.Prime]

theorem no_fixed_pair [Finite E] (h : TwoPairs Q) (hd : p ∣ Nat.card E)
    (P : Subgroup (Omega (plane Q))) (hp : IsPGroup p P) (hc : SelfCentral (plane Q) P)
    (k : orth (plane Q)) (hl : k.val (left K E)∈fixedSpace (plane Q) P)
    (hr : k.val (right K E)∈fixedSpace (plane Q) P) : False := by
  obtain ⟨u,hu,hf⟩ := fixed_complement Q hd P hp k hl hr
  let a : Omega (plane Q) := ⟨k*push Q u*k⁻¹,
    Subgroup.Normal.conj_mem (H:=Omega (plane Q)) _ (push_mem Q h u) k⟩
  have ha (g : Omega (plane Q)) (hg : g∈P) : Commute g a := by
    rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change g.val*(k*push Q u*k⁻¹)*g.val⁻¹=k*push Q u*k⁻¹
    rw [push,shear_conj _ k (left_zero Q) (by simp [mid]),
      shear_conj _ g.val ((k.property _).trans (left_zero Q))
        ((preserve _ k _ _).trans (by simp [mid])),hl g hg,hf g hg]
  have hz (g) (hg : g∈Subgroup.center (Omega (plane Q))) :
      ∃ c : K, ∀ v, g.val.val v=c • v := by
    obtain ⟨c,_,he⟩ := plane_center Q h hg
    exact ⟨c,he⟩
  have he (v) : a.val.val (k.val v)=k.val ((push Q u).val v) := by
    change (k*push Q u*k⁻¹).val (k.val v)=_
    rw [act_mul,act_mul,show (k⁻¹).val (k.val v)=v from k.val.symm_apply_apply v]
  have hh := central_fixes _ hz P hc a ha hl (k.val.map_ne_zero_iff.mpr
    (fun e => one_ne_zero (α:=K) (congrArg Prod.fst e))) (by rw [he,push_left]) hr
  rw [he,push_right] at hh
  exact hu (congrArg (fun v => v.2.2) (k.val.injective hh))

theorem fixed_orthogonal [Finite E] (h : TwoPairs Q) (hr : Regular Q) (hd : p ∣ Nat.card E)
    (P : Subgroup (Omega (plane Q))) (hp : IsPGroup p P) (hc : SelfCentral (plane Q) P)
    {x y : PlaneSpace K E} (hx : x∈fixedSpace (plane Q) P) (hy : y∈fixedSpace (plane Q) P)
    (hx0 : plane Q x=0) (hy0 : plane Q y=0) : polar (plane Q) x y=0 := by
  by_contra hn
  let c := (polar (plane Q) x y)⁻¹
  obtain ⟨k,hk,hk'⟩ := chart_pair Q hr hx0 (y:=c • y)
    (by rw [QuadraticMap.map_smul,hy0,smul_zero]) (by rw [polar_smul_right]; exact inv_mul_cancel₀ hn)
  exact no_fixed_pair Q h hd P hp hc k (hk.symm ▸ hx)
    (by rw [hk']; exact (fixedSpace _ P).smul_mem c hy)

#print axioms fixed_orthogonal

end
end HS.AlmostSimple.Quadratic
