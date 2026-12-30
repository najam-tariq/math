module

public import Bridge.Unitary
public import Bridge.OrthogonalForms
public import Witness.PolarCoordinates
public import Witness.QuadAssembly
public import CFSG.Milestones.FAM_classical_model_membership

/-! Conversion of CFSG's six matrix models to the families in the
original cover argument, including their rank and field restrictions. -/

public section
namespace HS.Classified
open CFSG.Open Matrix HS.AlmostSimple
open scoped MatrixGroups

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive ClassicalModel (S : Type) [Group S] : Prop
  | linear (K : Type) [Field K] [Finite K] (n : ℕ)
      (hn : 3 ≤ n ∨ (n=2 ∧ 3 < Nat.card K)) (e : S ≃* PSL(n,K))
  | symplectic (K : Type) [Field K] [Finite K] (d : ℕ)
      (hd : 2 ≤ d) (hx : d=2 → Nat.card K≠2) (e : S ≃* Polar.Projective K d)
  | unitary (K : Type) [Field K] [Finite K] [StarRing K] (q n : ℕ)
      (h : Hermitian.FieldSize K q) (hn : 3 ≤ n) (e : S ≃* Hermitian.PSU K n)
  | orthogonal (K E : Type) [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
      (Q : QuadraticForm K E) (h : Q.Anisotropic) (hs : Module.finrank K E ≤ 2)
      (odd : Module.finrank K E = 1 → (2:K) ≠ 0)
      (d : ℕ) (hd : 3 ≤ d) (e : S ≃* Quadratic.POmega Q d)

variable {S : Type} [Group S] [IsSimpleGroup S]

theorem identify_classical (hn : ∃ a b : S, ¬ Commute a b)
    (hm : CFSG.Milestones.ClassicalRep S) : ClassicalModel S := by
  obtain ⟨t,n,p,f,h⟩ := hm
  have hpf : 2 ≤ p^f := h.1.1.two_le.trans (Nat.le_self_pow (Nat.ne_of_gt h.1.2.1) p)
  rcases CFSG.Milestones.statedClassicalModel_tag_mem S t n p f h with rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨K,hK,hF,hk,⟨e⟩⟩ := h.2
    obtain ⟨hn2,hneq,hneq'⟩ := h.1.2.2
    obtain ⟨u⟩ := sl e
    refine .linear K n ?_ u
    rw [hk]
    by_cases he : n=2
    · have h2 : p^f ≠ 2 := fun u => hneq (Prod.ext he u)
      have h3 : p^f ≠ 3 := fun u => hneq' (Prod.ext he u)
      exact Or.inr ⟨he,by omega⟩
    · exact Or.inl (by omega)
  · obtain ⟨K,hK,hF,hk,⟨e⟩⟩ := h.2
    letI := Hermitian.quadraticStar hk
    obtain ⟨u⟩ := su hn hk e
    exact .unitary K (p^f) n ⟨hpf,hk,fun _ => rfl⟩ h.1.2.2.1 u
  · obtain ⟨K,hK,hF,hk,⟨e⟩⟩ := h.2
    obtain ⟨u⟩ := sp hn e
    exact .symplectic K n h.1.2.2.1 (fun he hx => h.1.2.2.2
      (Prod.ext he (hk.symm.trans hx))) u
  · obtain ⟨K,hK,hF,hk,⟨e⟩⟩ := h.2
    obtain ⟨u⟩ := orth_link _ _ _ (form_odd K n) hn e
    exact .orthogonal K (Unit → K) (tailOne K) (one_aniso K) (by simp)
      (fun _ => Quadratic.two_ne_zero_of_card_eq_odd_pow h.1.1 hk h.1.2.1 h.1.2.2.2)
      n h.1.2.2.1 u
  · obtain ⟨K,hK,hF,hk,⟨e⟩⟩ := h.2
    obtain ⟨u⟩ := orth_link _ _ _ (form_plus K n) hn e
    have hn4 : 4 ≤ n := h.1.2.2
    exact .orthogonal K (Fin 0 → K) 0 (fun _ _ => Subsingleton.elim _ _)
      (by simp) (by simp) n (by omega) u
  · obtain ⟨K,hK,hF,hk,b,c,hroot,⟨e⟩⟩ := h.2
    obtain ⟨u⟩ := orth_link _ _ _ (form_minus K n b c) hn e
    have hn4 : 4 ≤ n := h.1.2.2
    exact .orthogonal K (Fin 2 → K) (tailTwo K b c) (two_aniso K b c hroot)
      (by simp) (by simp) (n-1) (by omega) u

#print axioms identify_classical
end HS.Classified
