import NT.Optimization.InfiniteReflections.Denominator

namespace GaoHan

open Finset Real
open scoped BigOperators RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ Slot

def v₁ : E := WithLp.toLp 2 ![1,0,0]
def v₂ : E := WithLp.toLp 2 ![1/2,Real.sqrt 3 / 2,0]
def v₃ : E := WithLp.toLp 2 ![1/2,Real.sqrt 3 / 6,Real.sqrt (2/3)]

def vertices : Slot→E := ![v₁,v₂,v₃]

def Regular (p : Slot→E) : Prop :=
  ∀ i j, inner ℝ (p i) (p j) = (if i=j then 1 else 1/2)

theorem initial_regular : Regular vertices := by
  intro i j
  have h₁ : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have h₂ : (Real.sqrt (2/3))^2=2/3 := Real.sq_sqrt (by norm_num)
  have h₂' : (Real.sqrt 2/Real.sqrt 3)^2=2/3 := by
    rw [←Real.sqrt_div (by norm_num),h₂]
  have hscalar (x y : ℝ) : inner ℝ x y = y*x := rfl
  change (∑ k : Slot, inner ℝ ((vertices i) k) ((vertices j) k)) = _
  fin_cases i <;> fin_cases j <;>
    simp [vertices,v₁,v₂,v₃,Fin.sum_univ_succ,hscalar] <;>
    nlinarith [h₁,h₂,h₂']

def coordMap : (Slot→ℝ) →ₗ[ℝ] E where
  toFun x := ∑ i, x i • vertices i
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul,mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem coordMap_apply (x : Slot→ℝ) : coordMap x=∑ i,x i • vertices i := rfl

theorem coordMap_injective : Function.Injective coordMap := by
  intro x y h
  have h₂ := congrArg (fun v : E => v 2) h
  have h₁ := congrArg (fun v : E => v 1) h
  have h₀ := congrArg (fun v : E => v 0) h
  simp [coordMap_apply,vertices,v₁,v₂,v₃,Fin.sum_univ_succ,PiLp.add_apply,PiLp.smul_apply] at h₂ h₁ h₀
  have hp₂ : Real.sqrt (2/3)>0 := Real.sqrt_pos.2 (by norm_num)
  have hp₁ : Real.sqrt (3:ℝ)>0 := Real.sqrt_pos.2 (by norm_num)
  have e₂ : x 2=y 2 := h₂
  have e₁ : x 1=y 1 := by
    rw [e₂] at h₁
    have hh := add_right_cancel h₁
    exact mul_right_cancel₀ (div_ne_zero hp₁.ne' (by norm_num)) hh
  have e₀ : x 0=y 0 := by
    rw [e₂,e₁] at h₀
    linarith
  funext i; fin_cases i <;> assumption

def realCoeff (w : Word) (n : ℕ) (i : Slot) : Slot → ℝ := fun j => coeff w n i j

def tetra (w : Word) (n : ℕ) (i : Slot) : E := coordMap (realCoeff w n i)

def newVertex (w : Word) (n : ℕ) : E := tetra w (n+1) (w n)

/-- The anchored simplex has three nondiscarded vertices, including the
origin. The centroid contributes only the two nonzero positions. -/
def reflectVertex (p : Slot→E) (i : Slot) : E :=
  -(p i) + (2/3:ℝ) • (∑ j∈otherSlots i,p j)

theorem zero_tetra (w : Word) : tetra w 0=vertices := by
  funext i
  simp [tetra,realCoeff,coordMap_apply,coeff_zero,apply_ite]

theorem tetra_retained (w : Word) (n : ℕ) {i : Slot} (hi : i≠w n) :
    tetra w (n+1) i=tetra w n i := by
  unfold tetra realCoeff
  rw [coeff_retained w n hi]

theorem tetra_move (w : Word) (n : ℕ) :
    newVertex w n=reflectVertex (tetra w n) (w n) := by
  have he : realCoeff w (n+1) (w n) =
      -(realCoeff w n (w n)) + (2/3:ℝ) • (∑ i∈otherSlots (w n),realCoeff w n i) := by
    funext j
    have hh := congrArg (fun z : ℚ => (z:ℝ)) (coeff_reflection w n j)
    simpa [realCoeff,introduced,Finset.sum_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply] using hh
  unfold newVertex tetra
  rw [he]
  simp [reflectVertex,map_sum]

/-- A finite explicit check of the Gram identities for any regular
anchored simplex, not just the initially chosen orientation. -/
theorem regular_after_update {p : Slot→E} (hp : Regular p) (i : Slot) :
    Regular (Function.update p i (reflectVertex p i)) := by
  let S := ∑ j∈otherSlots i,p j
  have hcard : (otherSlots i).card=2 := by
    simp [otherSlots,card_erase_of_mem (Finset.mem_univ i)]
  have hpp : inner ℝ (p i) (p i)=1 := by rw [hp,if_pos rfl]
  have hSi : inner ℝ S (p i)=1 := by
    change inner ℝ (∑ j∈otherSlots i,p j) (p i)=1
    rw [sum_inner]
    calc
      _ = ∑ _j∈otherSlots i, (1/2:ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hp,if_neg (Finset.mem_erase.mp hj).1]
      _ = _ := by simp [hcard]
  have hiS : inner ℝ (p i) S=1 := (real_inner_comm _ _).trans hSi
  have hSj (j : Slot) (hj : j≠i) : inner ℝ S (p j)=3/2 := by
    change inner ℝ (∑ r∈otherSlots i,p r) (p j)=3/2
    rw [sum_inner]
    have hj' : j∈otherSlots i := by simp [otherSlots,hj]
    calc
      _ = ∑ k∈otherSlots i, ((1/2:ℝ)+(if k=j then 1/2 else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hp]
        by_cases hk : k=j <;> simp [hk] <;> norm_num
      _ = _ := by simp [sum_add_distrib,hcard,hj']; norm_num
  have hSS : inner ℝ S S=3 := by
    rw [show inner ℝ S S=inner ℝ (∑ j∈otherSlots i,p j) S from rfl,sum_inner]
    calc
      _ = ∑ _j∈otherSlots i, (3/2:ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (real_inner_comm _ _).trans (hSj j (Finset.mem_erase.mp hj).1)
      _ = _ := by norm_num [hcard]
  have hrj (j : Slot) (hj : j≠i) :
      inner ℝ (reflectVertex p i) (p j)=1/2 := by
    change inner ℝ (-(p i)+(2/3:ℝ) • S) (p j)=1/2
    rw [inner_add_left,inner_neg_left,real_inner_smul_left,hp,if_neg hj.symm,hSj j hj]
    norm_num
  have hrr : inner ℝ (reflectVertex p i) (reflectVertex p i)=1 := by
    change inner ℝ (-(p i)+(2/3:ℝ) • S) (-(p i)+(2/3:ℝ) • S)=1
    simp only [inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,
      real_inner_smul_left,real_inner_smul_right,hpp,hSi,hiS,hSS]
    norm_num
  intro a b
  by_cases ha : a=i <;> by_cases hb : b=i
  · subst a; subst b; simpa only [Function.update_self,if_pos rfl] using hrr
  · subst a
    simpa only [Function.update_self,Function.update_of_ne hb,if_neg (Ne.symm hb)] using hrj b hb
  · subst b
    simpa only [Function.update_self,Function.update_of_ne ha,if_neg ha] using
      (real_inner_comm (p a) (reflectVertex p i)).symm.trans (hrj a ha)
  · simp only [Function.update_of_ne ha,Function.update_of_ne hb]
    exact hp a b

theorem tetra_regular (w : Word) (n : ℕ) : Regular (tetra w n) := by
  induction n with
  | zero => rw [zero_tetra]; exact initial_regular
  | succ n ih =>
    have he : tetra w (n+1)=Function.update (tetra w n) (w n) (reflectVertex (tetra w n) (w n)) := by
      funext i
      by_cases hi : i=w n
      · subst i; simpa [newVertex] using tetra_move w n
      · simpa [Function.update_apply,hi] using tetra_retained w n hi
    rw [he]
    exact regular_after_update ih _

theorem tetra_unit (w : Word) (n : ℕ) (i : Slot) : ‖tetra w n i‖=1 := by
  have h := tetra_regular w n i i
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at h
  nlinarith [norm_nonneg (tetra w n i)]

theorem tetra_dist (w : Word) (n : ℕ) {i j : Slot} (hij : i≠j) :
    dist (tetra w n i) (tetra w n j)=1 := by
  have hi := tetra_unit w n i
  have hj := tetra_unit w n j
  have hg := tetra_regular w n i j
  rw [if_neg hij] at hg
  rw [dist_eq_norm]
  have hh := norm_sub_sq_real (tetra w n i) (tetra w n j)
  rw [hi,hj,hg] at hh
  nlinarith [norm_nonneg (tetra w n i-tetra w n j)]

theorem tetra_injective (w : Word) (n : ℕ) : Function.Injective (tetra w n) := by
  intro i j he
  by_contra h
  have hd := tetra_dist w n h
  rw [he,dist_self] at hd
  norm_num at hd

theorem newVertex_ne_earlier {w : Word} (hw : nonbacktracking w)
    (n m : ℕ) (hm : m≤n) (i : Slot) :
    newVertex w n ≠ tetra w m i := by
  intro he
  have hh := coordMap_injective he
  apply introduced_ne_earlier_coeff hw n m hm i
  funext j
  have he' := congrFun hh j
  change (introduced w n j:ℝ)=(coeff w m i j:ℝ) at he'
  exact_mod_cast he'

#print axioms tetra_regular
#print axioms tetra_dist
#print axioms newVertex_ne_earlier

end
end GaoHan
