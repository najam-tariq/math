import NT.MathematicalPhysics.Aklt.FiniteCubeState
import NT.MathematicalPhysics.Aklt.SeparatedSpinBlock

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder

namespace AKLT.LocalAlgebra

open FiniteTensor

variable {X : Type*} [DecidableEq X]

/-- A uniform bound, depending only on the local spin size, for the
expectation of a single Cartesian spin squared. -/
noncomputable def spinSquareBound (z : ℕ) : ℝ :=
  ∑ a : Fin 3, ∑ i : Fin (z+1), ∑ j : Fin (z+1),
    ‖(cartesianSpin z a * cartesianSpin z a) i j‖

theorem spinSquareBound_nonneg (z : ℕ) : 0 ≤ spinSquareBound z := by
  unfold spinSquareBound
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _)))

private def singletonConfig (z : ℕ) (x : X) : Config (Fin (z+1)) ({x} : Finset X) ≃ Fin (z+1) where
  toFun f := f ⟨x,mem_singleton_self _⟩
  invFun i := fun _ => i
  left_inv f := by
    funext t
    have he : (⟨x,mem_singleton_self _⟩ : ↥({x} : Finset X))=t :=
      Subtype.ext (mem_singleton.mp t.property).symm
    exact congrArg f he
  right_inv _ := rfl

omit [DecidableEq X] in
private theorem singleton_cartesian_eq (z : ℕ) (x : X) (a : Fin 3) :
    occupationCartesianOperator (V:=({x} : Finset X)) (z:=z) (fun _ => some a) =
      (cartesianSpin z a).submatrix (singletonConfig z x) (singletonConfig z x) := by
  letI : Unique (↥({x} : Finset X)) :=
    ⟨⟨⟨x,mem_singleton_self _⟩⟩,fun t => Subtype.ext (mem_singleton.mp t.property)⟩
  ext i j
  simp only [occupationCartesianOperator,Fintype.prod_unique,cartesianInsertion,submatrix_apply]
  rfl

private theorem singleton_spinSquare_bound (z : ℕ) (x : X) (a : Fin 3)
    (φ : MatrixState (Config (Fin (z+1)) ({x} : Finset X))) :
    let A := occupationCartesianOperator (V:=({x} : Finset X)) (z:=z) (fun _ => some a)
    ‖φ.eval (A*A)‖ ≤ spinSquareBound z := by
  dsimp only
  rw [singleton_cartesian_eq,submatrix_mul_equiv]
  letI : Nonempty (Config (Fin (z+1)) ({x} : Finset X)) := ⟨fun _ => 0⟩
  refine (φ.norm_eval_le_sum_entries _).trans ?_
  let f (i j : Fin (z+1)) := ‖(cartesianSpin z a * cartesianSpin z a) i j‖
  change (∑ i : Config (Fin (z+1)) ({x} : Finset X), ∑ j, f ((singletonConfig z x) i)
    ((singletonConfig z x) j)) ≤ _
  simp_rw [(singletonConfig z x).sum_comp]
  have he : (∑ i : Config (Fin (z+1)) ({x} : Finset X), ∑ j : Fin (z+1),
      f ((singletonConfig z x) i) j) = ∑ i : Fin (z+1), ∑ j : Fin (z+1), f i j :=
    (singletonConfig z x).sum_comp (fun i => ∑ j : Fin (z+1), f i j)
  rw [he]
  unfold spinSquareBound
  exact single_le_sum (f:=fun b : Fin 3 =>
    ∑ i : Fin (z+1), ∑ j : Fin (z+1), ‖(cartesianSpin z b * cartesianSpin z b) i j‖)
    (fun b _ => sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
      norm_nonneg ((cartesianSpin z b * cartesianSpin z b) i j)))) (mem_univ a)

theorem finite_cartesian_square_bound (T : Finset X) (z : ℕ) (x : T) (a : Fin 3)
    (φ : MatrixState (Config (Fin (z+1)) T)) :
    let A := occupationCartesianOperator (z:=z) (cartesianAt x a)
    |(φ.eval (A*A)).re| ≤ spinSquareBound z := by
  let S : Finset X := {x.val}
  let h : S⊆T := singleton_subset_iff.mpr x.property
  let A := occupationCartesianOperator (z:=z) (cartesianAt x a)
  let B := occupationCartesianOperator (V:=↥S) (z:=z) (fun _ => some a)
  have he : lift h B=A := by
    rw [occupationCartesianOperator_lift]
    apply congrArg (fun op : T → Option (Fin 3) => occupationCartesianOperator (z:=z) op)
    funext v
    by_cases hv : v=x
    · subst v; simp [S,extendCartesian,cartesianAt]
    · have hh : v.val∉S := by simpa [S] using (fun eq => hv (Subtype.ext eq))
      simp [extendCartesian,cartesianAt,hv,hh]
  let φ' := φ.restrictLocal h
  have hn : ‖φ'.eval (B*B)‖ ≤ spinSquareBound z := singleton_spinSquare_bound z x.val a φ'
  have hφ : φ'.eval (B*B)=φ.eval (A*A) := by
    change φ.eval (lift h (B*B))=_
    rw [lift_mul,he]
  dsimp only
  exact (Complex.abs_re_le_norm _).trans (hφ ▸ hn)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- An equally weighted finite block with bounded diagonal contributions
and small off-diagonal correlations has small squared expectation. -/
theorem average_matrix_square_bound (φ : MatrixState I) (A : J → Matrix I I ℂ)
    (D β : ℝ) (hcard : 0<Fintype.card J) (_hD : 0 ≤ D) (hβ : 0 ≤ β)
    (hdiag : ∀ j, (φ.eval (A j*A j)).re ≤ D)
    (hoff : ∀ i j, i≠j → (φ.eval (A i*A j)).re ≤ β) :
    let M := ((Fintype.card J:ℂ)⁻¹) • ∑ j, A j
    (φ.eval (M*M)).re ≤ D/(Fintype.card J:ℝ)+β := by
  classical
  let B : ℝ := Fintype.card J
  have hB : 0<B := by
    change (0:ℝ)<(Fintype.card J:ℝ)
    exact_mod_cast hcard
  have hsum : (∑ i, ∑ j, (φ.eval (A i*A j)).re) ≤ B*(D+B*β) := by
    calc
      _ ≤ ∑ i : J, ∑ j : J, ((if i=j then D else 0)+β) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        by_cases h : i=j
        · subst j
          simpa only [if_pos rfl] using (hdiag i).trans (le_add_of_nonneg_right hβ)
        · simpa only [if_neg h,zero_add] using hoff i j h
      _ = _ := by
        simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,B]
        ring
  dsimp only
  rw [smul_mul_smul,Matrix.sum_mul]
  simp_rw [Matrix.mul_sum,map_smul,smul_eq_mul]
  have hcast : (Fintype.card J:ℂ)⁻¹*(Fintype.card J:ℂ)⁻¹=Complex.ofReal (B⁻¹*B⁻¹) := by
    simp [B]
  rw [hcast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [map_sum,Complex.re_sum]
  calc
    _ ≤ (B⁻¹*B⁻¹)*(B*(D+B*β)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      change (B⁻¹*B⁻¹)*(B*(D+B*β))=D/B+β
      field_simp

#print axioms finite_cartesian_square_bound
#print axioms average_matrix_square_bound

end AKLT.LocalAlgebra
