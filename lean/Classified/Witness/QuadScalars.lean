module

public import Witness.QuadCommuting

@[expose] public section

open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


abbrev Omega (Q : QuadraticForm K E) := commutator (orth Q)

theorem scalar_center {g : Omega Q} {c : K} (he : ∀ v, g.val.val v=c • v) :
    g∈Subgroup.center (Omega Q) := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  apply ortho_ext
  intro v
  change x.val.val (g.val.val v)=g.val.val (x.val.val v)
  rw [he,he,map_smul]

theorem plane_center (h : TwoPairs Q) {g : Omega (plane Q)}
    (hz : g∈Subgroup.center (Omega (plane Q))) :
    ∃ c : K, c*c=1 ∧ ∀ v, g.val.val v=c • v := by
  have ha (k : orth (plane Q)) (x : E) : Commute (k⁻¹*g.val*k) (push Q x) := by
    have hm := Subgroup.Normal.conj_mem (H:=Omega (plane Q))
      _ (push_mem Q h x) k
    have he := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz (⟨_,hm⟩ : Omega (plane Q)))
    change k*push Q x*k⁻¹*g.val=g.val*(k*push Q x*k⁻¹) at he
    rw [commute_iff_eq]
    calc
      _ = k⁻¹*(g.val*(k*push Q x*k⁻¹))*k := by group
      _ = _ := by rw [←he]; group
  obtain ⟨c,hc,u,hu⟩ := comm_push_scalar Q h (g:=g.val) (by simpa using ha 1)
  obtain ⟨k,hk⟩ := swap_singular _ (left_zero Q) (right_zero Q) (by rw [left_pair]; exact one_ne_zero)
  have ht := congrArg k.val (comm_push_left Q h (ha k))
  rw [act_mul,act_mul,hk,map_smul,hk] at ht
  have ht' : g.val.val (right K E)=_ := (k.val.apply_symm_apply _).symm.trans ht
  rw [hu,push_right] at ht'
  have hx : c • u=0 := congrArg (fun v : PlaneSpace K E => v.2.2) ht' |>.trans (smul_zero _)
  have h0 : u=0 := by
    simpa only [←mul_smul,hc,one_smul,smul_zero] using congrArg (c • ·) hx
  refine ⟨c,hc,fun v => ?_⟩
  rw [hu,h0,push_eval]
  simp

theorem scalar_power {g : Omega Q} {c : K} (he : ∀ v, g.val.val v=c • v) (n : ℕ) (v : E) :
    (g^n).val.val v=c^n • v := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_smul,←ih,Subgroup.coe_mul,act_mul,he]

theorem center_primary (h : TwoPairs Q) (p : ℕ) [Fact p.Prime] [CharP K p]
    {g : Omega (plane Q)} (hz : g∈Subgroup.center (Omega (plane Q)))
    {n : ℕ} (hp : g^(p^n)=1) : g=1 := by
  obtain ⟨c,_,he⟩ := plane_center Q h hz
  have ht := scalar_power _ he (p^n) (left K E)
  rw [hp] at ht
  have hc : c^(p^n)=1 := by
    simpa [left,smul_eq_mul] using (congrArg Prod.fst ht.symm)
  have hc' : c=1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n:=p^n)
    (by rw [sub_pow_char_pow,hc,one_pow,sub_self]))
  apply Subtype.ext
  apply ortho_ext
  intro v
  rw [he,hc',one_smul]; rfl

#print axioms plane_center
#print axioms center_primary

end
end HS.AlmostSimple.Quadratic
