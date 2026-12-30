import NT.GeometryAndTopology.ClosedBasis.Pinching

open Finset Filter Topology Set
open scoped Classical

namespace FGBasis

noncomputable section

variable {C T V : Type*} [DecidableEq C] [TopologicalSpace T] [CommRing V] [Algebra ℂ V]
variable (D : ClosedGeometry C T V)

def ClosedGeometry.term (P : Finset C) : V :=
  ∏ a ∈ P, ((D.trace a)^2-4)

def ClosedGeometry.N : V →ₗ[ℂ] V := by
  classical
  exact D.mono.constr ℂ (fun i => if FourPants i then D.term i.val.support else 0)

theorem ClosedGeometry.N_mono (i : Label D.compatible) :
    D.N (D.mono i) = if FourPants i then D.term i.val.support else 0 := by
  classical
  simp [ClosedGeometry.N]

theorem ClosedGeometry.term_expansion (P : Finset C) (hp : (P : Set C).Pairwise D.compatible) :
    D.term P = ∑ Q ∈ P.powerset.attach,
      (-4 : ℂ)^((P \ Q.val).card) •
        D.mono (uniformLabel Q.val (hp.mono (Finset.mem_powerset.mp Q.property)) 2) := by
  unfold ClosedGeometry.term
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_add, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro Q _
  rw [D.mono_trace,traceMonomial_uniform _ _ _ (by decide : (2:ℕ) ≠ 0)]
  simp only [Finset.prod_const, Algebra.smul_def, map_pow, map_neg, map_ofNat, mul_comm]

theorem ClosedGeometry.N_term (P : Finset C) (hp : (P : Set C).Pairwise D.compatible) :
    D.N (D.term P) = 0 := by
  classical
  rw [D.term_expansion P hp,map_sum]
  apply sum_eq_zero
  intro Q _
  rw [map_smul,D.N_mono,if_neg (uniformTwo_not_four _),smul_zero]

theorem ClosedGeometry.N_nilpotent : D.N.comp D.N = 0 := by
  classical
  apply D.mono.ext
  intro i
  change D.N (D.N (D.mono i)) = 0
  rw [D.N_mono]
  split_ifs with h
  · exact D.N_term _ i.property
  · exact map_zero _

theorem ClosedGeometry.N_twice (x : V) : D.N (D.N x) = 0 :=
  LinearMap.congr_fun D.N_nilpotent x

theorem ClosedGeometry.term_nonzero (P : Finset C) (hp : (P : Set C).Pairwise D.compatible) :
    D.term P ≠ 0 := by
  classical
  let z := uniformLabel P hp 2
  let j : {Q // Q ∈ P.powerset} := ⟨P,Finset.mem_powerset.mpr subset_rfl⟩
  have hc : D.mono.repr (D.term P) z = 1 := by
    rw [D.term_expansion P hp,map_sum,Finsupp.finset_sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [j,z]
    · intro Q _ hne
      have hlabel : uniformLabel Q.val (hp.mono (Finset.mem_powerset.mp Q.property)) 2 ≠ z := by
        intro he
        have hsup := congrArg (fun i : Label D.compatible => i.val.support) he
        simp only [z,uniformLabel_support _ _ (by decide : (2:ℕ) ≠ 0)] at hsup
        exact hne (Subtype.ext hsup)
      simp [hlabel]
    · simp [j]
  intro e
  rw [e,map_zero,Finsupp.zero_apply] at hc
  exact zero_ne_one hc

theorem ClosedGeometry.N_nonzero : D.N ≠ 0 := by
  classical
  obtain ⟨P,hP⟩ := D.pants_exists
  let i := uniformLabel P hP.2.1 4
  intro h
  have he : D.N (D.mono i) = D.term P := by
    rw [D.N_mono,if_pos (uniformFour hP),uniformLabel_support _ _ (by decide : (4:ℕ) ≠ 0)]
  rw [h,LinearMap.zero_apply] at he
  exact D.term_nonzero P hP.2.1 he.symm

def ClosedGeometry.shift (c : ℂ) : V ≃ₗ[ℂ] V where
  __ := LinearMap.id + c • D.N
  invFun := fun x => x-c • D.N x
  left_inv := fun x => by
    change (x+c • D.N x)-c • D.N (x+c • D.N x) = x
    rw [map_add,map_smul,D.N_twice,smul_zero,add_zero,add_sub_cancel_right]
  right_inv := fun x => by
    change (x-c • D.N x)+c • D.N (x-c • D.N x) = x
    rw [map_sub,map_smul,D.N_twice,smul_zero,sub_zero,sub_add_cancel]

theorem ClosedGeometry.shift_apply (c : ℂ) (x : V) : D.shift c x = x+c • D.N x := rfl

theorem ClosedGeometry.shift_symm_apply (c : ℂ) (x : V) : (D.shift c).symm x = x-c • D.N x := rfl

theorem ClosedGeometry.shift_one_not_id : D.shift 1 ≠ LinearEquiv.refl ℂ V := by
  intro e
  apply D.N_nonzero
  ext x
  have h : x+D.N x=x := by
    have he := LinearEquiv.congr_fun e x
    simpa [D.shift_apply] using he
  have hh : x+D.N x=x+0 := by simpa using h
  exact add_left_cancel hh

theorem ClosedGeometry.pinched_away (l : Pinch D.compatible) {a : C} (ha : a ∈ l.val) :
    ∀ c∈l.val, D.compatible c a := by
  intro c hc
  by_cases he : c=a
  · subst c; exact D.compatible_refl _
  · exact l.property.2 hc ha he

def ClosedGeometry.traceIn (l : Pinch D.compatible) (a : C)
    (h : ∀ c∈l.val, D.compatible c a) : D.O l :=
  ⟨D.trace a,D.trace_finite l a h⟩

/-- The fixed restriction to the unipotent cut character algebra. The
pinched trace has square four independently of the sign of the lift. -/
structure CutModel (l : Pinch D.compatible) where
  Target : Type
  [targetRing : CommRing Target]
  [targetAlgebra : Algebra ℂ Target]
  restrict : D.O l →ₐ[ℂ] Target
  pinched_square : ∀ a (h : a∈l.val),
    (restrict (D.traceIn l a (D.pinched_away l h)))^2 = 4

attribute [instance] CutModel.targetRing CutModel.targetAlgebra

theorem ClosedGeometry.term_killed (l : Pinch D.compatible) (R : CutModel D l)
    (P : Finset C) (hp : Pants D.compatible P)
    (h : ∀ a∈l.val, ∀ b∈P, D.compatible a b) :
    ∃ v : D.O l, v.val = D.term P ∧ R.restrict v = 0 := by
  let f (p : {x // x∈P}) : D.O l :=
    (D.traceIn l p.val (fun a ha => h a ha p.val p.property))^2 - 4
  let v := ∏ p ∈ P.attach, f p
  refine ⟨v,?_ ,?_⟩
  · change ((∏ p ∈ P.attach, f p : D.O l).val) = _
    change (D.O l).val (∏ p ∈ P.attach, f p) = D.term P
    rw [map_prod]
    calc
      (∏ p ∈ P.attach, (D.O l).val (f p)) =
          ∏ p ∈ P.attach, (fun a : C => D.trace a ^ 2 - 4) p.val := by
        apply Finset.prod_congr rfl
        intro p _
        dsimp only [f]
        rw [map_sub, map_pow, map_ofNat]
        rfl
      _ = D.term P := Finset.prod_attach P (fun a : C => D.trace a ^ 2 - 4)
  · obtain ⟨a,ha⟩ := l.property.1
    have haP : a ∈ P := hp.2.2 a (h a ha)
    change R.restrict (∏ p ∈ P.attach, f p) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_attach P ⟨a,haP⟩)
    change R.restrict ((D.traceIn l a _)^2-4) = 0
    rw [map_sub,map_pow,map_ofNat,R.pinched_square a ha,sub_self]

/-- The linear perturbation sends every finite-limit subspace into
the kernel of the given boundary map on that subspace. -/
theorem ClosedGeometry.N_killed (l : Pinch D.compatible) (R : CutModel D l)
    (f : V) (hf : f ∈ D.O l) :
    ∃ v : D.O l, v.val = D.N f ∧ R.restrict v = 0 := by
  classical
  let K := (LinearMap.ker R.restrict.toLinearMap).map (D.O l).toSubmodule.subtype
  have hf' : f ∈ (D.O l).toSubmodule := hf
  rw [← D.limit_span l] at hf'
  have hK : Submodule.span ℂ (D.mono '' {i | Away l i}) ≤ K.comap D.N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change D.N (D.mono i) ∈ K
    rw [D.N_mono]
    split_ifs with hi4
    · obtain ⟨u,hu,h0⟩ := D.term_killed l R _ hi4.1 hi
      exact ⟨u,h0,hu⟩
    · exact K.zero_mem
  obtain ⟨u,h0,hu⟩ := hK hf'
  exact ⟨u,hu,h0⟩

theorem ClosedGeometry.shift_mem_iff (l : Pinch D.compatible) (R : CutModel D l)
    (c : ℂ) (f : V) : D.shift c f ∈ D.O l ↔ f ∈ D.O l := by
  constructor
  · intro hf
    obtain ⟨u,hu,hu0⟩ := D.N_killed l R _ hf
    have h := (D.O l).toSubmodule.sub_mem hf
      ((D.O l).toSubmodule.smul_mem c (show D.N (D.shift c f) ∈ D.O l from hu ▸ u.property))
    rwa [show D.shift c f - c • D.N (D.shift c f) = f from (D.shift c).symm_apply_apply f] at h
  · intro hf
    obtain ⟨u,hu,hu0⟩ := D.N_killed l R _ hf
    rw [D.shift_apply]
    exact (D.O l).toSubmodule.add_mem hf
      ((D.O l).toSubmodule.smul_mem c (show D.N f ∈ D.O l from hu ▸ u.property))

theorem ClosedGeometry.shift_restriction (l : Pinch D.compatible) (R : CutModel D l)
    (c : ℂ) (f : D.O l) :
    R.restrict ⟨D.shift c f.val,(D.shift_mem_iff l R c f.val).2 f.property⟩ =
      R.restrict f := by
  obtain ⟨u,hu,h0⟩ := D.N_killed l R f.val f.property
  have he : (⟨D.shift c f.val,(D.shift_mem_iff l R c f.val).2 f.property⟩ : D.O l) =
      f + c • u := by
    apply Subtype.ext
    change D.shift c f.val = f.val+c • u.val
    rw [D.shift_apply,hu]
  rw [he,map_add,AlgHom.map_smul_of_tower,h0,smul_zero,add_zero]

#print axioms ClosedGeometry.N_nonzero
#print axioms ClosedGeometry.shift_restriction

end
end FGBasis
