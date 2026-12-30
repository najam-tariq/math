module

public import Witness.ProjectiveThreeThreeSimple

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

private abbrev K := ZMod 3
private abbrev V := Fin 3 → K
private abbrev Mat := Matrix (Fin 3) (Fin 3) K

private def e (i : Fin 3) : V := Pi.single i 1

private def cols (x y z : V) : Mat := fun i j => ![x i,y i,z i] j

private def act (g : SLThreeThree) (v : V) : V := g.val.mulVec v

private theorem act_mul (g h : SLThreeThree) (v : V) : act (g*h) v = act g (act h v) := by
  simp [act, Matrix.mulVec_mulVec]

private theorem act_one (v : V) : act 1 v = v := by simp [act]

private theorem act_zero (g : SLThreeThree) : act g 0 = 0 := by simp [act]

private theorem act_smul (g : SLThreeThree) (a : K) (v : V) : act g (a • v) = a • act g v := by
  exact Matrix.mulVec_smul _ _ _

private theorem act_pow_eigen (g : SLThreeThree) (v : V) (a : K) (he : act g v = a • v) (n : ℕ) :
    act (g^n) v = a^n • v := by
  induction n with
  | zero => simp [act_one]
  | succ n ih => rw [pow_succ,act_mul,he,act_smul,ih,smul_smul,pow_succ,mul_comm]

private theorem act_col (g : SLThreeThree) (i : Fin 3) (j : Fin 3) :
    act g (e i) j = g j i := by
  rw [act,e,Matrix.mulVec_single_one]
  rfl

private theorem cols_eq (g : SLThreeThree) :
    cols (act g (e 0)) (act g (e 1)) (act g (e 2)) = g.val := by
  ext i j
  fin_cases j <;> simp [cols,act_col]

private theorem act_cols (g : SLThreeThree) (x y z : V) (hg : g.val = cols x y z) :
    act g (e 0) = x ∧ act g (e 1) = y ∧ act g (e 2) = z := by
  refine ⟨funext fun i => ?_,funext fun i => ?_,funext fun i => ?_⟩
  all_goals rw [act_col]; exact congrFun (congrFun hg i) _

private theorem fixedColumnCheck : ∀ y z : V,
    (cols (e 0) y z).det = 1 → (cols (e 0) y z)^13 = 1 → cols (e 0) y z = 1 := by
  decide +kernel

private def planeCol (a b : K) : V := ![a,b,0]

private theorem invariantPlaneCheck : ∀ (a b : K) (z : V),
    (cols (e 1) (planeCol a b) z).det = 1 → (cols (e 1) (planeCol a b) z)^13 ≠ 1 := by
  decide +kernel

private theorem completePair : ∀ v : V, v ≠ 0 → v ≠ e 0 → v ≠ -e 0 →
    ∃ (i : Fin 3) (a : K), (cols (e 0) v (a • e i)).det = 1 := by
  decide +kernel

private theorem det_cyclic (w : V) : (cols (e 0) (e 1) w).det = w 2 := by
  simp [Matrix.det_fin_three,cols,e]

private theorem det_last (w : V) : (cols (e 1) (e 2) w).det = w 0 := by
  simp [Matrix.det_fin_three,cols,e]

/-- The determinant-one companion matrix with last column `[1,b,a]`. -/
def slThreeThreeCompanion (a b : K) : SLThreeThree :=
  ⟨cols (e 1) (e 2) ![1,b,a], by simp [det_last]⟩

private theorem matrix_pow_of_pow (g : SLThreeThree) (h13 : g^13=1) : g.val^13=1 := by
  exact congrArg Subtype.val h13

set_option maxHeartbeats 2000000 in
/-- A nonidentity element of order thirteen admits a determinant-one
cyclic basis. Only the two small column tests are computational. -/
theorem slThreeThree_order_thirteen_companion (g : SLThreeThree) (h13 : g^13=1) (hg : g≠1) :
    ∃ (a b : K) (t : SLThreeThree), t⁻¹*g*t = slThreeThreeCompanion a b := by
  let v := act g (e 0)
  have he0 : e 0 ≠ 0 := by decide
  have hv0 : v ≠ 0 := by
    intro hz
    have he : act g⁻¹ v = e 0 := by dsimp only [v]; rw [← act_mul,inv_mul_cancel,act_one]
    rw [hz,act_zero] at he
    exact he0 he.symm
  have hv1 : v ≠ e 0 := by
    intro h
    have hr : cols (e 0) (act g (e 1)) (act g (e 2)) = g.val := h ▸ cols_eq g
    have he := fixedColumnCheck (act g (e 1)) (act g (e 2))
      (hr.symm ▸ g.prop) (hr.symm ▸ matrix_pow_of_pow g h13)
    exact hg (Subtype.ext (hr.symm.trans he))
  have hvn : v ≠ -e 0 := by
    intro h
    have hn : act g (e 0) = (-1:K) • e 0 := by simpa only [neg_one_smul] using h
    have he := act_pow_eigen g (e 0) (-1) hn 13
    rw [h13,act_one,show (-1:K)^13 = -1 by decide,neg_one_smul] at he
    exact (by decide : e 0 ≠ -e 0) he
  obtain ⟨i,a,hp⟩ := completePair v hv0 hv1 hvn
  let P : SLThreeThree := ⟨cols (e 0) v (a • e i),hp⟩
  have hp0 := (act_cols P _ _ _ rfl).1
  have hp1 := (act_cols P _ _ _ rfl).2.1
  let C := P⁻¹*g*P
  have hC0 : act C (e 0) = e 1 := by
    dsimp only [C]
    rw [act_mul,act_mul,hp0,show act g (e 0)=v by rfl,← hp1,← act_mul,inv_mul_cancel,act_one]
  have hC13 : C^13 = 1 := by
    rw [show C = MulAut.conj P⁻¹ g by simp [C],← map_pow,h13,map_one]
  let w := act C (e 1)
  have hw : w 2 ≠ 0 := by
    intro hz
    have hplane : w = planeCol (w 0) (w 1) := by ext j; fin_cases j <;> simp [planeCol,hz]
    have hr : cols (e 1) (planeCol (w 0) (w 1)) (act C (e 2)) = C.val := by
      rw [← hplane,← hC0]; exact cols_eq C
    exact invariantPlaneCheck (w 0) (w 1) (act C (e 2)) (hr.symm ▸ C.prop)
      (hr.symm ▸ matrix_pow_of_pow C hC13)
  let m := cols (e 0) (e 1) w
  let s := w 2
  have hd : (s • m).det = 1 := by
    rw [Matrix.det_smul,Fintype.card_fin,show m.det = s from det_cyclic w]
    exact (by decide : ∀ t : K, t ≠ 0 → t^3*t=1) s hw
  let Q : SLThreeThree := ⟨s • m,hd⟩
  have hQ : Q.val = cols (s • e 0) (s • e 1) (s • w) := by
    ext u j
    fin_cases j <;> rfl
  obtain ⟨hQ0,hQ1,hQ2⟩ := act_cols Q _ _ _ hQ
  let F := Q⁻¹*C*Q
  have hF0 : act F (e 0) = e 1 := by
    dsimp only [F]
    rw [act_mul, act_mul, hQ0, act_smul, hC0, ← hQ1, ← act_mul, inv_mul_cancel, act_one]
  have hF1 : act F (e 1) = e 2 := by
    dsimp only [F]
    rw [act_mul, act_mul, hQ1, act_smul, show act C (e 1)=w by rfl,
      ← hQ2, ← act_mul, inv_mul_cancel, act_one]
  let u := act F (e 2)
  have he : cols (e 1) (e 2) u = F.val := by rw [← hF0,← hF1]; exact cols_eq F
  have hu0 : u 0 = 1 := (det_last u).symm.trans ((congrArg Matrix.det he).trans F.prop)
  have hu : u = ![1,u 1,u 2] := by ext j; fin_cases j <;> simp [hu0]
  refine ⟨u 2,u 1,P*Q,?_⟩
  have hEq : F = slThreeThreeCompanion (u 2) (u 1) := by
    apply Subtype.ext
    change F.val = cols (e 1) (e 2) _
    rw [← hu,he]
  simpa [F,C,mul_assoc] using hEq

#print axioms slThreeThree_order_thirteen_companion

end HS.AlmostSimple
