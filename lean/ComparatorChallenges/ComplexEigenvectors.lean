/- Frozen reference for family 007. Keep separate from the candidate import graph. -/
import NT.MultilinearAlgebra.ComplexEigenvectors.Pencil

namespace Qi.ComplexCubic

theorem i_ne_neg_i : Complex.I ≠ -Complex.I := by
  intro h
  have he := congrArg Complex.im h
  norm_num at he

theorem pencil_axes (X Y Z l : ℂ) (hn : lin X Y Z ≠ 0)
    (h : ∀ i, (Complex.I-l)*cGrad X Y Z i+(-Complex.I-l)*dGrad X Y Z i=0) :
    (l=Complex.I ∧ X≠0 ∧ Y=0 ∧ Z=0) ∨
    (l= -Complex.I ∧ Z≠0 ∧ X=0 ∧ Y=0) := by
  by_cases hi : l=Complex.I
  · subst l
    have hd (i : Fin 3) : dGrad X Y Z i=0 := by
      have hn : -Complex.I-Complex.I ≠ 0 := sub_ne_zero.mpr i_ne_neg_i.symm
      have he := h i
      simp only [sub_self,zero_mul,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left hn
    have hz : Z=0 := by
      have he : (1-wb)*Z^2=0 := hd 0
      exact pow_eq_zero ((mul_eq_zero.mp he).resolve_left gammab_ne)
    have hy : Y=0 := by
      have he : Y^2+2*(1-wb)*X*Z=0 := hd 2
      rw [hz,mul_zero,add_zero] at he
      exact pow_eq_zero he
    have hx : X≠0 := by
      intro he
      apply hn
      rw [he,hy,hz]
      funext i
      fin_cases i <;> simp [lin]
    exact Or.inl ⟨rfl,hx,hy,hz⟩
  by_cases hj : l= -Complex.I
  · subst l
    have hc (i : Fin 3) : cGrad X Y Z i=0 := by
      have hn : Complex.I-(-Complex.I) ≠ 0 := sub_ne_zero.mpr i_ne_neg_i
      have he := h i
      simp only [sub_self,zero_mul,add_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hn
    have hx : X=0 := by
      have he : (1-w)*X^2=0 := hc 2
      exact pow_eq_zero ((mul_eq_zero.mp he).resolve_left gamma_ne)
    have hy : Y=0 := by
      have he : Y^2+2*(1-w)*X*Z=0 := hc 0
      rw [hx,mul_zero,zero_mul,add_zero] at he
      exact pow_eq_zero he
    have hz : Z≠0 := by
      intro he
      apply hn
      rw [hx,hy,he]
      funext i
      fin_cases i <;> simp [lin]
    exact Or.inr ⟨rfl,hz,hx,hy⟩
  · obtain ⟨hx,hy,hz⟩ := pencil_nonzero _ _ _ _ _ (sub_ne_zero.mpr (fun e => hi e.symm)) (sub_ne_zero.mpr (fun e => hj e.symm)) h
    exfalso
    apply hn
    rw [hx,hy,hz]
    funext i
    fin_cases i <;> simp [lin]

noncomputable def plusLine : V := ![1,1,-(r:ℂ)*w]
noncomputable def minusLine : V := ![1,1,-(r:ℂ)*wb]

theorem lin_plus (t : ℂ) : lin t 0 0 = t • plusLine := by
  funext i
  fin_cases i <;> simp [lin,plusLine,Pi.smul_apply] <;> ring

theorem lin_minus (t : ℂ) : lin 0 0 t = t • minusLine := by
  funext i
  fin_cases i <;> simp [lin,minusLine,Pi.smul_apply] <;> ring

theorem plus_eigenEq (t : ℂ) : EigenEq ℂ tensor (lin t 0 0) Complex.I := by
  apply (eigen_pencil_iff t 0 0 _).mpr
  intro i
  fin_cases i <;> simp [cGrad,dGrad]

theorem minus_eigenEq (t : ℂ) : EigenEq ℂ tensor (lin 0 0 t) (-Complex.I) := by
  apply (eigen_pencil_iff 0 0 t _).mpr
  intro i
  fin_cases i <;> simp [cGrad,dGrad]

/-- The full eigenset including eigenvalues, with no division by the
Fermat denominator and no normalization of the nonzero vectors. -/
theorem all_eigenpairs (x : V) (l : ℂ) :
    (x≠0 ∧ EigenEq ℂ tensor x l) ↔
      (l=Complex.I ∧ ∃ t : ℂ, t≠0 ∧ x=t • plusLine) ∨
      (l= -Complex.I ∧ ∃ t : ℂ, t≠0 ∧ x=t • minusLine) := by
  constructor
  · intro ⟨hn,h⟩
    obtain ⟨X,Y,Z,rfl⟩ := lin_exists x
    rcases pencil_axes X Y Z l hn ((eigen_pencil_iff _ _ _ _).mp h) with
        ⟨hl,hX,rfl,rfl⟩ | ⟨hl,hZ,rfl,rfl⟩
    · exact Or.inl ⟨hl,X,hX,lin_plus X⟩
    · exact Or.inr ⟨hl,Z,hZ,lin_minus Z⟩
  · rintro (⟨rfl,t,ht,rfl⟩ | ⟨rfl,t,ht,rfl⟩)
    · rw [← lin_plus]
      exact ⟨fun h => ht (lin_zero h).1,plus_eigenEq t⟩
    · rw [← lin_minus]
      exact ⟨fun h => ht (lin_zero h).2.2,minus_eigenEq t⟩

/-- These directions lie on the Fermat cubic; equation (2) does not
exclude them or require division by that cubic. -/
theorem fermat_zero_on_witness_lines :
    (∑ i : Fin 3, (plusLine i)^3)=0 ∧ (∑ i : Fin 3, (minusLine i)^3)=0 := by
  have hw : w^3=1 := by
    unfold w
    linear_combination ((eta-3)/8)*eta_sq
  have hb : wb^3=1 := by
    unfold wb
    linear_combination ((-eta-3)/8)*eta_sq
  have hr : (-(r:ℂ))^3= -2 := by linear_combination -r_cubeC
  constructor
  · rw [Fin.sum_univ_three]
    change (1:ℂ)^3+1^3+(-(r:ℂ)*w)^3=0
    rw [mul_pow,hr,hw]
    norm_num
  · rw [Fin.sum_univ_three]
    change (1:ℂ)^3+1^3+(-(r:ℂ)*wb)^3=0
    rw [mul_pow,hr,hb]
    norm_num

def planeMap : V →ₗ[ℂ] ℂ where
  toFun x := x 0-x 1
  map_add' x y := by simp; ring
  map_smul' a x := by simp [Pi.smul_apply,mul_sub]

theorem all_in_plane {x : V} (h : Eigenvector ℂ tensor x) :
    x ∈ LinearMap.ker planeMap := by
  obtain ⟨hn,l,he⟩ := h
  rcases (all_eigenpairs x l).mp ⟨hn,he⟩ with ⟨_,t,_,rfl⟩ | ⟨_,t,_,rfl⟩ <;>
    simp [planeMap,plusLine,minusLine,Pi.smul_apply]

theorem plane_span_full :
    Submodule.span ℂ {x : V | Eigenvector ℂ tensor x} = LinearMap.ker planeMap := by
  apply le_antisymm (Submodule.span_le.mpr fun _ h => all_in_plane h)
  intro x hx
  obtain ⟨X,Y,Z,rfl⟩ := lin_exists x
  have he : (X+Z+Y)-(X+Z-Y)=0 := hx
  have hy : Y=0 := by linear_combination he/2
  subst Y
  have hcombo : lin X 0 Z = lin X 0 0 + lin 0 0 Z := by
    funext i
    fin_cases i <;> simp [lin] <;> ring
  rw [hcombo,lin_plus,lin_minus]
  have hp : plusLine ∈ Submodule.span ℂ {x : V | Eigenvector ℂ tensor x} := by
    apply Submodule.subset_span
    have h := (all_eigenpairs plusLine Complex.I).mpr (Or.inl ⟨rfl,1,by norm_num,by simp⟩)
    exact ⟨h.1,Complex.I,h.2⟩
  have hm : minusLine ∈ Submodule.span ℂ {x : V | Eigenvector ℂ tensor x} := by
    apply Submodule.subset_span
    have h := (all_eigenpairs minusLine (-Complex.I)).mpr (Or.inr ⟨rfl,1,by norm_num,by simp⟩)
    exact ⟨h.1,-Complex.I,h.2⟩
  exact add_mem ((Submodule.span ℂ _).smul_mem _ hp) ((Submodule.span ℂ _).smul_mem _ hm)

theorem two_lines_independent : LinearIndependent ℂ ![plusLine,minusLine] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h₀ : a+b=0 := by
    have h' := congrFun h 0
    simpa [plusLine,minusLine,Pi.smul_apply] using h'
  have h₂ : a*(-(r:ℂ)*w)+b*(-(r:ℂ)*wb)=0 := by
    have h' := congrFun h 2
    simpa [plusLine,minusLine,Pi.smul_apply] using h'
  have he : ((r:ℂ)*(w-wb))*a=0 := by linear_combination -h₂-((r:ℂ)*wb)*h₀
  have ha := (mul_eq_zero.mp he).resolve_left (mul_ne_zero r_ne (sub_ne_zero.mpr w_ne_wb))
  exact ⟨ha,by linear_combination h₀-ha⟩

theorem conjecture4_false : ¬ Conjecture4 := by
  intro h
  obtain ⟨x,hli,he⟩ := h 2 3 (by decide) (by decide) tensor tensor_symmetric
  have htop : Submodule.span ℂ (Set.range x) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [V,Module.finrank_pi])
  have hle : Submodule.span ℂ (Set.range x) ≤ LinearMap.ker planeMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact all_in_plane (he i))
  rw [htop] at hle
  have hr : (![1,0,0] : V) ∈ LinearMap.ker planeMap := hle (by simp)
  have he := LinearMap.mem_ker.mp hr
  change (1 : ℂ)-0=0 at he
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using he)

#print axioms all_eigenpairs
#print axioms plane_span_full
#print axioms two_lines_independent
#print axioms conjecture4_false

end Qi.ComplexCubic
