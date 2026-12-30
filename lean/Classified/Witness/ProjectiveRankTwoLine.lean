module

public import Witness.ProjectiveRankTwoMatrices
public import Witness.ProjectiveAction

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K]

abbrev Line (K : Type*) [Field K] := ℙ K (Fin 2 → K)

private theorem infinityVec_ne_zero : (![1,0] : Fin 2 → K) ≠ 0 := by
  intro h
  have hh := congrFun h (0 : Fin 2)
  simp at hh

private theorem affineVec_ne_zero (t : K) : (![t,1] : Fin 2 → K) ≠ 0 := by
  intro h
  have hh := congrFun h (1 : Fin 2)
  simp at hh

def infinity (K : Type*) [Field K] : Line K :=
  Projectivization.mk K ![1,0] infinityVec_ne_zero

def affine (t : K) : Line K := Projectivization.mk K ![t,1] (affineVec_ne_zero t)

def act (g : SL(2,K)) (p : Line K) : Line K := specialLinearProjective g p

theorem act_one (p : Line K) : act (1 : SL(2,K)) p = p := by
  simp [act]

theorem act_mul (g h : SL(2,K)) (p : Line K) : act (g*h) p = act g (act h p) := by
  simp [act]

private theorem act_mk (g : SL(2,K)) (v : Fin 2 → K) (hv : v ≠ 0) :
    act g (Projectivization.mk K v hv) =
      Projectivization.mk K (SpecialLinearGroup.toLin' g v)
        ((SpecialLinearGroup.toLin' g).map_ne_zero_iff.mpr hv) :=
  projectivePerm_mk _ _ _

private theorem act_infinity_vec (g : SL(2,K)) :
    SpecialLinearGroup.toLin' g ![1,0] = ![g.val 0 0,g.val 1 0] := by
  rw [SpecialLinearGroup.toLin'_apply,Matrix.toLin'_apply]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem affine_ne_infinity (t : K) : affine t ≠ infinity K := by
  intro h
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
  have he := congrFun ha (1 : Fin 2)
  simp at he

theorem affine_injective : Function.Injective (@affine K _) := by
  intro x y h
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
  have h1 := congrFun ha (1 : Fin 2)
  have h0 := congrFun ha (0 : Fin 2)
  simp at h1
  simpa [h1] using h0.symm

theorem line_cases (p : Line K) : p = infinity K ∨ ∃ t, p = affine t := by
  induction p using Projectivization.ind with
  | h v hv =>
    by_cases h : v 1 = 0
    · left
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      refine ⟨v 0,?_⟩
      funext i
      fin_cases i <;> simp [h]
    · right
      refine ⟨v 0 / v 1,?_⟩
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      refine ⟨v 1,?_⟩
      funext i
      fin_cases i <;> simp [h, mul_div_cancel₀, mul_comm]

theorem act_upper_infinity (s : K) : act (upper s) (infinity K) = infinity K := by
  unfold infinity
  rw [act_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  exact ⟨1,by rw [one_smul,act_infinity_vec]; rfl⟩

theorem act_upper_affine (s t : K) : act (upper s) (affine t) = affine (s+t) := by
  unfold affine
  rw [act_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨1,?_⟩
  rw [one_smul,SpecialLinearGroup.toLin'_apply,Matrix.toLin'_apply]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,upper,add_comm]

theorem act_swap_infinity : act (swapLines (-1 : Kˣ)) (infinity K) = affine (0 : K) := by
  unfold infinity affine
  rw [act_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨1,?_⟩
  rw [one_smul,act_infinity_vec]
  funext i
  fin_cases i <;> simp [swapLines]

/-- A matrix fixing the base line is upper triangular in the actual
determinant-one representation. -/
theorem lower_entry_eq_zero_of_fix (g : SL(2,K))
    (h : act g (infinity K) = infinity K) : g 1 0 = 0 := by
  unfold infinity at h
  rw [act_mk] at h
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
  rw [act_infinity_vec] at ha
  have h1 := congrFun ha (1 : Fin 2)
  simpa using h1.symm

theorem act_diagonal_infinity (a : Kˣ) :
    act (diagonal a) (infinity K) = infinity K := by
  unfold infinity
  rw [act_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨(a:K),?_⟩
  rw [act_infinity_vec]
  funext i
  fin_cases i <;> simp [diagonal]

theorem act_diagonal_affine (a : Kˣ) (x : K) :
    act (diagonal a) (affine x) = affine ((a:K)^2*x) := by
  unfold affine
  rw [act_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨((a⁻¹:Kˣ):K),?_⟩
  rw [SpecialLinearGroup.toLin'_apply,Matrix.toLin'_apply]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,diagonal]
  calc
    (↑a)⁻¹ * (↑a ^ 2 * x) = ((↑a)⁻¹ * (↑a:K)) * ((↑a:K)*x) := by ring
    _ = _ := by simp

theorem act_any_swap_infinity (a : Kˣ) :
    act (swapLines a) (infinity K) = affine (0:K) := by
  unfold infinity affine
  rw [act_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨-((a⁻¹:Kˣ):K),?_⟩
  rw [act_infinity_vec]
  funext i
  fin_cases i <;> simp [swapLines]

/-- Simultaneous stabilization of the two coordinate lines is precisely
diagonality for a determinant-one matrix. -/
theorem exists_diagonal_of_fix (g : SL(2,K))
    (hI : act g (infinity K) = infinity K) (h0 : act g (affine 0) = affine 0) :
    ∃ a : Kˣ, g = diagonal a := by
  obtain ⟨b,c,hb,rfl⟩ :=
    SpecialLinearGroup.fin_two_exists_eq_mk_of_apply_zero_one_eq_zero g (lower_entry_eq_zero_of_fix g hI)
  unfold affine at h0
  rw [act_mk] at h0
  obtain ⟨u,hu⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h0
  rw [SpecialLinearGroup.toLin'_apply,Matrix.toLin'_apply] at hu
  have hc := congrFun hu (0 : Fin 2)
  have hc0 : c = 0 := by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hc.symm
  subst c
  exact ⟨Units.mk0 b hb,rfl⟩

theorem exists_move_infinity (p : Line K) : ∃ g : SL(2,K), act g (infinity K) = p := by
  rcases line_cases p with rfl | ⟨t,rfl⟩
  · exact ⟨1,act_one _⟩
  · refine ⟨upper t * swapLines (-1),?_⟩
    rw [act_mul,act_swap_infinity,act_upper_affine,add_zero]

private theorem exists_move_base_pair {p q : Line K} (hpq : p ≠ q) :
    ∃ g : SL(2,K), act g (infinity K) = p ∧ act g (affine (0:K)) = q := by
  obtain ⟨g,hg⟩ := exists_move_infinity p
  have hcancel : act g (act g⁻¹ q) = q := by rw [← act_mul,mul_inv_cancel,act_one]
  have hn : act g⁻¹ q ≠ infinity K := by
    intro he
    rw [he,hg] at hcancel
    exact hpq hcancel
  obtain ⟨t,ht⟩ := (line_cases (act g⁻¹ q)).resolve_left hn
  refine ⟨g * upper t,?_,?_⟩
  · rw [act_mul,act_upper_infinity,hg]
  · rw [act_mul,act_upper_affine,add_zero,← ht,hcancel]

/-- The actual determinant-one action is doubly transitive on lines.
This uses translations on the affine chart and an explicit line exchange. -/
theorem exists_move_pair {p q x y : Line K} (hpq : p ≠ q) (hxy : x ≠ y) :
    ∃ g : SL(2,K), act g p = x ∧ act g q = y := by
  obtain ⟨g,hgp,hgq⟩ := exists_move_base_pair hpq
  obtain ⟨f,hfx,hfy⟩ := exists_move_base_pair hxy
  refine ⟨f * g⁻¹,?_,?_⟩
  · rw [act_mul,← hgp,← act_mul g⁻¹ g,inv_mul_cancel,act_one,hfx]
  · rw [act_mul,← hgq,← act_mul g⁻¹ g,inv_mul_cancel,act_one,hfy]

#print axioms exists_move_pair

end HS.AlmostSimple.RankTwo
