import NT.StatisticsAndLearning.LeastAngleRegression.Branch
import Mathlib.MeasureTheory.Order.Lattice

namespace LastLasso

open Finset Set
open scoped BigOperators

noncomputable section

abbrev Signature := Fin 4 → Option Bool

def mask (p : Signature) : Finset (Fin 4) := univ.filter fun i => p i ≠ none

def signs (p : Signature) : Four := fun i =>
  match p i with
  | none => 0
  | some true => 1
  | some false => -1

def branch (p : Signature) (t : Four) (lam : ℝ) : Four :=
  principal (mask p) (t-lam•signs p)

theorem mem_mask {p : Signature} {i : Fin 4} : i∈mask p ↔ p i≠none := by simp [mask]

theorem branch_affine (p : Signature) (t : Four) (lam : ℝ) :
    branch p t lam=principal (mask p) t-lam•principal (mask p) (signs p) :=
  principal_linearity _ _ _ _

theorem branch_active_subset (p : Signature) (t : Four) (lam : ℝ) :
    active (branch p t lam) ⊆ mask p := by
  intro i hi
  by_contra h
  have hz : branch p t lam i=0 := (principal_solves _ _).2 i h
  simp [active,hz] at hi

theorem branch_residual_active (p : Signature) (t : Four) (lam : ℝ) {i : Fin 4}
    (hi : i∈mask p) : t i-gramMul (branch p t lam) i=lam*signs p i := by
  have h := (principal_solves (mask p) (t-lam•signs p)).1 i hi
  change gramMul (branch p t lam) i=t i-lam*signs p i at h
  linarith only [h]

theorem gram_linear (b c : Four) (a : ℝ) :
    gramMul (b-a•c)=gramMul b-a•gramMul c := by
  funext i
  fin_cases i <;> simp [gramMul,Pi.smul_apply,smul_eq_mul] <;> ring

theorem continuous_gramMul : Continuous gramMul := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [gramMul] <;> fun_prop

theorem continuous_branch (p : Signature) :
    Continuous (fun z : Four×ℝ => branch p z.1 z.2) := by
  unfold branch
  exact (principal_continuous _).comp (continuous_fst.sub (continuous_snd.smul continuous_const))

def intercept (p : Signature) (i : Fin 4) (side : Bool) (t : Four) : ℝ :=
  let u := principal (mask p) t
  match p i with
  | none => if side then t i-gramMul u i else -(t i-gramMul u i)
  | some true => -u i
  | some false => u i

def slope (p : Signature) (i : Fin 4) (side : Bool) : ℝ :=
  let v := principal (mask p) (signs p)
  match p i with
  | none => if side then 1-gramMul v i else 1+gramMul v i
  | some true => -v i
  | some false => v i

/-- Non-strict signs allow a branch to share its endpoints with its neighbors. -/
def Feasible (p : Signature) (t : Four) (lam : ℝ) : Prop :=
  0≤lam ∧ ∀ k : Fin 4×Bool, intercept p k.1 k.2 t ≤ lam*slope p k.1 k.2

theorem intercept_continuous (p : Signature) (i : Fin 4) (side : Bool) :
    Continuous (intercept p i side) := by
  have h (i : Fin 4) : Continuous (fun t : Four => (principal (mask p) t) i) :=
    (continuous_apply i).comp (principal_continuous _)
  have hg (i : Fin 4) : Continuous (fun t : Four => (gramMul (principal (mask p) t)) i) :=
    (continuous_apply i).comp (continuous_gramMul.comp (principal_continuous _))
  change Continuous (fun t => intercept p i side t)
  rcases e : p i with _ | b
  · cases side
    · simpa only [intercept,e,Bool.false_eq_true,if_false] using ((continuous_apply i).sub (hg i)).neg
    · simpa only [intercept,e,if_true] using (continuous_apply i).sub (hg i)
  · cases b
    · simpa only [intercept,e] using h i
    · simpa only [intercept,e] using (h i).neg

theorem feasible_closed (p : Signature) :
    IsClosed {z : Four×ℝ | Feasible p z.1 z.2} := by
  have he : {z : Four×ℝ | Feasible p z.1 z.2} =
      {z : Four×ℝ | 0 ≤ z.2} ∩ ⋂ k : Fin 4×Bool,
        {z | intercept p k.1 k.2 z.1 ≤ z.2*slope p k.1 k.2} := by
    ext z
    simp [Feasible]
  rw [he]
  exact (isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun k =>
    isClosed_le ((intercept_continuous p k.1 k.2).comp continuous_fst)
      (continuous_snd.mul continuous_const))

theorem branch_signed (p : Signature) (t : Four) (lam : ℝ) :
    Feasible p t lam ↔ 0≤lam ∧ ∀ i : Fin 4,
      match p i with
      | none => |t i-gramMul (branch p t lam) i|≤lam
      | some true => 0≤branch p t lam i
      | some false => branch p t lam i≤0 := by
  rw [Feasible]
  apply and_congr_right
  intro _
  constructor
  · intro hh i
    have ht := hh (i,true)
    have hf := hh (i,false)
    rw [branch_affine]
    have hG := gram_linear (principal (mask p) t) (principal (mask p) (signs p)) lam
    rcases e : p i with _ | b
    · simp only [e,intercept,slope,ite_true, Bool.false_eq_true,ite_false] at ht hf
      rw [hG, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_le]
      constructor <;> linarith only [ht,hf]
    · cases b <;> simp only [e,intercept,slope,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ht ⊢ <;>
        linarith only [ht]
  · intro hh k
    obtain ⟨i,d⟩ := k
    have hi := hh i
    rw [branch_affine] at hi
    have hG := gram_linear (principal (mask p) t) (principal (mask p) (signs p)) lam
    rcases e : p i with _ | b
    · simp only [e,hG,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,abs_le] at hi
      cases d <;> simp [e,intercept,slope] <;> linarith only [hi.1,hi.2]
    · cases b <;> simp only [e,intercept,slope,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢ <;>
        linarith only [hi]

theorem feasible_kkt {p : Signature} {t : Four} {lam : ℝ}
    (h : Feasible p t lam) : GramKKT t lam (branch p t lam) := by
  obtain ⟨h0,hs⟩ := (branch_signed _ _ _).mp h
  intro i
  have hi := hs i
  rcases e : p i with _ | b
  · have hn : i∉mask p := by simp [mem_mask,e]
    have hb : branch p t lam i=0 := (principal_solves _ _).2 i hn
    simp only [e] at hi
    simp [KKTCoord,hb,hi]
  · have hm : i∈mask p := by simp [mem_mask,e]
    rw [branch_residual_active _ _ _ hm]
    cases b
    · have hb : branch p t lam i≤0 := by simpa [e] using hi
      simp only [signs,e, mul_neg, mul_one]
      exact ⟨fun hp => (not_lt_of_ge hb hp).elim,fun _ => rfl,
        fun _ => by rw [abs_neg,abs_of_nonneg h0]⟩
    · have hb : 0≤branch p t lam i := by simpa [e] using hi
      simp only [signs,e,mul_one]
      exact ⟨fun _ => rfl,fun hn => (not_lt_of_ge hb hn).elim,
        fun _ => by rw [abs_of_nonneg h0]⟩

def signatureOf (b : Four) : Signature := fun i =>
  if b i=0 then none else some (decide (0<b i))

theorem signatureOf_mask (b : Four) : mask (signatureOf b)=active b := by
  ext i
  by_cases h : b i=0 <;> simp [active,mem_mask,signatureOf,h]

theorem kkt_on_branch {t : Four} {lam : ℝ} {b : Four} (h0 : 0≤lam)
    (hk : GramKKT t lam b) :
    b=branch (signatureOf b) t lam ∧ Feasible (signatureOf b) t lam := by
  let p := signatureOf b
  have he (i : Fin 4) : p i =
      if b i=0 then none else some (decide (0<b i)) := rfl
  have hs : PrincipalSystem (mask p) (t-lam•signs p) b := by
    constructor
    · intro i hi
      have hn : b i≠0 := by simpa [p,signatureOf_mask,active] using hi
      change gramMul b i=t i-lam*signs p i
      by_cases hp : 0<b i
      · have h := (hk i).1 hp
        rw [show signs p i=1 by simp [signs,he,hn,hp]]
        linarith only [h]
      · have hm : b i<0 := lt_of_le_of_ne (le_of_not_gt hp) hn
        have h := (hk i).2.1 hm
        rw [show signs p i= -1 by simp [signs,he,hn,hp]]
        linarith only [h]
    · intro i hi
      by_contra h
      apply hi
      simp [p,signatureOf_mask,active,h]
  have hb : b=branch p t lam := principal_unique hs (principal_solves _ _)
  refine ⟨hb, (branch_signed p t lam).mpr ⟨h0,?_⟩⟩
  intro i
  rw [← hb,he]
  by_cases hz : b i=0
  · simpa [hz] using (hk i).2.2 hz
  · by_cases hp : 0<b i
    · simpa [hz,hp] using hp.le
    · simpa [hz,hp] using (le_of_not_gt hp)

#print axioms feasible_kkt
#print axioms kkt_on_branch
#print axioms feasible_closed

end
end LastLasso
