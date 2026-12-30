import NT.RepresentationTheory.SymplecticSaturation.Arithmetic

namespace KTSymplectic
open Matrix
open scoped BigOperators
noncomputable section

abbrev Idx := Fin 4
abbrev Index := Idx ⊕ Idx
abbrev Sp := Matrix.symplecticGroup Idx ℂ

def eigen (t : Idx → ℂˣ) : Index → ℂˣ
  | .inl i => t i
  | .inr i => (t i)⁻¹

def torusMat (t : Idx → ℂˣ) : Matrix Index Index ℂ :=
  Matrix.diagonal (fun i => (eigen t i : ℂ))

theorem torus_symplectic (t : Idx → ℂˣ) : torusMat t ∈ Matrix.symplecticGroup Idx ℂ := by
  rw [SymplecticGroup.mem_iff]
  unfold torusMat
  simp only [diagonal_transpose]
  ext i j
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [Matrix.J,Matrix.fromBlocks]
    | inr j =>
      by_cases e : i=j
      · subst j; simp [Matrix.J,Matrix.fromBlocks,eigen,-Units.val_inv_eq_inv_val]
      · simp [Matrix.J,Matrix.fromBlocks,e]
  | inr i =>
    cases j with
    | inl j =>
      by_cases e : i=j
      · subst j; simp [Matrix.J,Matrix.fromBlocks,eigen,-Units.val_inv_eq_inv_val]
      · simp [Matrix.J,Matrix.fromBlocks,e]
    | inr j => simp [Matrix.J,Matrix.fromBlocks]

def torus (t : Idx → ℂˣ) : Sp := ⟨torusMat t,torus_symplectic t⟩

/-- The finite-center implication of semisimplicity suffices: if an
eigenvalue is not its inverse then this center has infinitely many
distinct symplectic matrices. -/
def centralizerCenter (t : Idx → ℂˣ) : Set Sp :=
  { z | Commute z (torus t) ∧ ∀ m : Sp, Commute m (torus t) → Commute z m }

def reweight (a c v : ℂˣ) : ℂˣ := if v=a then c else if v=a⁻¹ then c⁻¹ else 1

theorem reweight_reciprocal {a : ℂˣ} (ha : a≠a⁻¹) (c v : ℂˣ) :
    reweight a c v⁻¹ = (reweight a c v)⁻¹ := by
  by_cases h : v=a
  · subst v
    simp [reweight,Ne.symm ha]
  · by_cases h' : v=a⁻¹
    · subst v
      simp [reweight,Ne.symm ha]
    · have h0 : v⁻¹≠a := by
        intro e
        exact h' (by simpa using congrArg Inv.inv e)
      have h1 : v⁻¹≠a⁻¹ := by
        intro e
        exact h (by simpa using congrArg Inv.inv e)
      simp [reweight,h,h',h0,h1]

def centralScale (t : Idx → ℂˣ) (i : Idx) (c : ℂˣ) : Sp :=
  torus (fun j => reweight (t i) c (t j))

theorem centralScale_mat (t : Idx → ℂˣ) {i : Idx} (hi : t i≠(t i)⁻¹) (c : ℂˣ) :
    (centralScale t i c : Matrix Index Index ℂ) =
      Matrix.diagonal (fun j => (reweight (t i) c (eigen t j) : ℂ)) := by
  change torusMat (fun j => reweight (t i) c (t j))=_
  unfold torusMat
  congr 1
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    exact congrArg Units.val (reweight_reciprocal hi c (t j)).symm

theorem centralScale_commute (t : Idx → ℂˣ) {i : Idx} (hi : t i≠(t i)⁻¹)
    (c : ℂˣ) (m : Sp) (hm : Commute m (torus t)) : Commute (centralScale t i c) m := by
  apply Subtype.ext
  change (centralScale t i c : Matrix Index Index ℂ) * (m : Matrix Index Index ℂ) =
    (m : Matrix Index Index ℂ) * (centralScale t i c : Matrix Index Index ℂ)
  rw [centralScale_mat t hi c]
  ext a b
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases he : eigen t a=eigen t b
  · rw [he,mul_comm]
  · have h := congrArg (fun z : Sp => (z : Matrix Index Index ℂ) a b) hm.eq
    change ((m : Matrix Index Index ℂ) * torusMat t) a b =
      (torusMat t * (m : Matrix Index Index ℂ)) a b at h
    simp only [torusMat,Matrix.mul_diagonal,Matrix.diagonal_mul] at h
    have hne : (eigen t b : ℂ)-(eigen t a : ℂ)≠0 := by
      intro hn
      exact he (Units.ext (sub_eq_zero.mp hn).symm)
    have hzero : (m : Matrix Index Index ℂ) a b=0 := by
      have he0 : (m : Matrix Index Index ℂ) a b*((eigen t b : ℂ)-(eigen t a : ℂ))=0 := by
        rw [mul_sub,h,mul_comm (eigen t a : ℂ),sub_self]
      exact (mul_eq_zero.mp he0).resolve_right hne
    rw [hzero,mul_zero,zero_mul]

def scaleInCenter (t : Idx → ℂˣ) (i : Idx) (hi : t i≠(t i)⁻¹) (c : ℂˣ) :
    centralizerCenter t :=
  ⟨centralScale t i c,centralScale_commute t hi c _ (Commute.refl _),
    fun m hm => centralScale_commute t hi c m hm⟩

theorem scaleInCenter_injective (t : Idx → ℂˣ) (i : Idx) (hi : t i≠(t i)⁻¹) :
    Function.Injective (scaleInCenter t i hi) := by
  intro c d e
  have h := congrArg (fun z : centralizerCenter t => ((z.val : Sp) : Matrix Index Index ℂ)
      (Sum.inl i) (Sum.inl i)) e
  change ((centralScale t i c : Matrix Index Index ℂ) (Sum.inl i) (Sum.inl i)) =
    ((centralScale t i d : Matrix Index Index ℂ) (Sum.inl i) (Sum.inl i)) at h
  rw [centralScale_mat t hi c,centralScale_mat t hi d] at h
  apply Units.ext
  simpa [eigen,reweight] using h

theorem finite_center_fixed_inverse (t : Idx → ℂˣ) (h : (centralizerCenter t).Finite) (i : Idx) :
    t i=(t i)⁻¹ := by
  classical
  by_contra hn
  let f (n : ℕ) : ℂˣ := Units.mk0 (↑(n+1:ℕ)) (by norm_cast)
  have hf : Function.Injective f := by
    intro n m h
    have e := congrArg Units.val h
    change ((n+1:ℕ):ℂ)=((m+1:ℕ):ℂ) at e
    have e' : n+1=m+1 := by exact_mod_cast e
    omega
  letI : Finite (centralizerCenter t) := h.to_subtype
  haveI : Finite ℕ := Finite.of_injective _ ((scaleInCenter_injective t i hn).comp hf)
  exact not_finite ℕ

def torusCharacter (wt : Weight) (w : Idx → ℂˣ) : ℂˣ :=
  ∏ i : Idx, (w i)^(wt.get i)

def witnessCharacter (w : Idx → ℂˣ) : ℂˣ :=
  ∏ i : Idx, (w i)^((lambda+mu+nu).get i).toNat

theorem witness_annihilates (t : Idx → ℂˣ) (h : (centralizerCenter t).Finite) :
    witnessCharacter t=1 := by
  unfold witnessCharacter
  apply Finset.prod_eq_one
  intro i _
  have e : (t i)^2=1 := by
    rw [pow_two]
    nth_rw 2 [finite_center_fixed_inverse t h i]
    simp
  have hEven : Even ((lambda+mu+nu).get i).toNat := by
    fin_cases i <;> decide
  obtain ⟨k,hk⟩ := hEven
  rw [hk,←two_mul,pow_mul,e,one_pow]

theorem sum_character_eq (t : Idx → ℂˣ) :
    torusCharacter (lambda+mu+nu) t=witnessCharacter t := by
  unfold torusCharacter witnessCharacter
  apply Finset.prod_congr rfl
  intro i _
  have h : 0 ≤ (lambda+mu+nu).get i := by fin_cases i <;> decide
  conv_lhs => rw [←Int.toNat_of_nonneg h]
  rw [zpow_natCast]

#print axioms witness_annihilates
end
end KTSymplectic
