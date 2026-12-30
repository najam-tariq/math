import NT.GeometryAndTopology.ClosedBasis.Labels
import NT.GeometryAndTopology.ClosedBasis.LaurentGrowth

open Finset Filter Topology Set
open scoped Topology

namespace FGBasis

noncomputable section

variable {T : Type*} [TopologicalSpace T]
variable {V : Type*} [CommRing V] [Algebra ℂ V]
variable {C : Type*} [DecidableEq C]
variable {compatible : C → C → Prop}

/-- Countable open neighborhoods on the interior form the filter of
approach to a given pinching point. They come from the unpinched
Fenchel–Nielsen parameters and the vanishing pinched lengths. -/
structure EndApproach (T : Type*) [TopologicalSpace T] where
  End : Type
  inhabited : Nonempty End
  toward : End → Filter T
  near : End → ℕ → Set T
  basis : ∀ b, (toward b).HasBasis (fun _ : ℕ => True) (near b)
  openNear : ∀ b n, IsOpen (near b n)
  nonemptyNear : ∀ b n, (near b n).Nonempty
  nested : ∀ b, Antitone (near b)

def FiniteAtAll (A : EndApproach T) (eval : T → V →ₐ[ℂ] ℂ) (f : V) : Prop :=
  ∀ b : A.End, ∃ q : ℂ, Tendsto (fun x => eval x f) (A.toward b) (𝓝 q)

def limitAlgebra (A : EndApproach T) (eval : T → V →ₐ[ℂ] ℂ) : Subalgebra ℂ V where
  carrier := {f | FiniteAtAll A eval f}
  mul_mem' := by
    intro a b ha hb i
    obtain ⟨u,hu⟩ := ha i
    obtain ⟨v,hv⟩ := hb i
    exact ⟨u*v,by simpa only [map_mul] using hu.mul hv⟩
  add_mem' := by
    intro a b ha hb i
    obtain ⟨u,hu⟩ := ha i
    obtain ⟨v,hv⟩ := hb i
    exact ⟨u+v,by simpa only [map_add] using hu.add hv⟩
  algebraMap_mem' := by
    intro a b
    exact ⟨a,by simpa only [AlgHom.commutes] using
      (tendsto_const_nhds : Tendsto (fun _ : T => a) (A.toward b) (𝓝 a))⟩

def permAction {I : Type*} (b : Module.Basis I ℂ V) (p : Equiv.Perm I) : V ≃ₗ[ℂ] V :=
  b.repr.trans ((Finsupp.domLCongr p).trans b.repr.symm)

theorem permAction_repr {I : Type*} (b : Module.Basis I ℂ V) (p : Equiv.Perm I)
    (v : V) (i : I) : b.repr (permAction b p v) (p i) = b.repr v i := by
  change b.repr (b.repr.symm (Finsupp.domLCongr p (b.repr v))) (p i) = _
  rw [LinearEquiv.apply_symm_apply,Finsupp.domLCongr_apply,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]

/-- The squared Dehn twist acts on labels, and in a real eigenbasis
a twist orbit evaluates a trace function as a finite Laurent series
in powers of the expanding eigenvalue. -/
structure TwistData (A : EndApproach T) (eval : T → V →ₐ[ℂ] ℂ)
    (b : Module.Basis (Label compatible) ℂ V) (a : C) where
  perm : Equiv.Perm (Label compatible)
  orbit : ℤ → T → T
  orbit_zero : ∀ x, orbit 0 x = x
  orbit_one : ∀ x f, eval (orbit 1 x) f = eval x (permAction b perm f)
  in_near : ∀ i j {x}, x ∈ A.near i j → ∀ n, orbit n x ∈ A.near i j
  laurent : ∀ x f, ∃ (base : ℝ) (p : ℤ →₀ ℂ), 1 < base ∧
    ∀ n : ℤ, eval (orbit n x) f = powEval p base n
  infinite_labels : ∀ i : Label compatible,
    (∃ v∈i.val.support, ¬ compatible a v) →
      Function.Injective (fun n : ℕ => (perm^n) i)

omit [DecidableEq C] in
theorem finite_invariant (A : EndApproach T) (eval : T → V →ₐ[ℂ] ℂ)
    (dense : ∀ f : V, f≠0 → ∀ U : Set T, IsOpen U → U.Nonempty → ∃ x∈U, eval x f≠0)
    (b : Module.Basis (Label compatible) ℂ V) (a : C)
    (D : TwistData A eval b a) {f : V} (hf : FiniteAtAll A eval f) :
    permAction b D.perm f = f := by
  by_contra hn
  let i : A.End := Classical.choice A.inhabited
  have horb (j : ℕ) : ∃ y ∈ A.near i j, (j : ℝ)<‖eval y f‖ := by
    obtain ⟨x,hx,he⟩ :=
      dense (permAction b D.perm f-f) (sub_ne_zero.mpr hn) _ (A.openNear i j) (A.nonemptyNear i j)
    obtain ⟨a,p,ha,hp⟩ := D.laurent x f
    have hv : powEval p a 0 ≠ powEval p a 1 := by
      rw [← hp 0,← hp 1,D.orbit_zero,D.orbit_one]
      intro e
      exact he (by rw [map_sub,← e,sub_self])
    obtain ⟨n,hn⟩ := bilateral_Laurent_unbounded p ha hv (j:ℝ)
    exact ⟨D.orbit n x,D.in_near _ _ hx n,by rw [hp]; exact hn⟩
  choose y hy hn using horb
  have ht : Tendsto y atTop (A.toward i) := (A.basis i).tendsto_right_iff.mpr (by
    intro n _
    filter_upwards [eventually_ge_atTop n] with j hj
    exact A.nested i hj (hy j))
  obtain ⟨L,hL⟩ := hf i
  have hc : Tendsto (fun n => ‖eval (y n) f‖) atTop (𝓝 ‖L‖) :=
    (hL.comp ht).norm
  have hb := hc.eventually_le_const (show ‖L‖ < ‖L‖+1 by linarith)
  obtain ⟨n,hnL⟩ := exists_nat_gt (‖L‖+1)
  have hnn := (hb.and (eventually_ge_atTop n)).exists
  obtain ⟨j,h1,h2⟩ := hnn
  have h3 : (n:ℝ) ≤ j := by exact_mod_cast h2
  linarith [hn j]

omit [DecidableEq C] in
theorem no_crossing_support (b : Module.Basis (Label compatible) ℂ V)
    {p : Equiv.Perm (Label compatible)} {f : V} (hf : permAction b p f = f)
    (i : Label compatible) (hi : Function.Injective (fun n : ℕ => (p^n) i)) :
    i ∉ (b.repr f).support := by
  intro hn
  have hstep (j : Label compatible) : b.repr f (p j) = b.repr f j := by
    have h := permAction_repr b p f j
    rwa [hf] at h
  have hval (n : ℕ) : b.repr f ((p^n) i) = b.repr f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,hstep,ih]
  let idx (n : ℕ) : (b.repr f).support :=
    ⟨(p^n) i,Finsupp.mem_support_iff.mpr (hval n ▸ Finsupp.mem_support_iff.mp hn)⟩
  have hIdx : Function.Injective idx := fun _ _ e => hi (congrArg Subtype.val e)
  haveI : Infinite ((b.repr f).support : Type _) := Infinite.of_injective idx hIdx
  exact not_finite ((b.repr f).support : Type _)

/-- The geometric inputs for the closed marked character algebra.
The algebraic basis is the product-of-traces multicurve basis;
the near sets, Laurent evaluations and orbit growth describe the
actual even twists on the positive real locus. -/
structure ClosedGeometry (C T V : Type*) [DecidableEq C] [TopologicalSpace T]
    [CommRing V] [Algebra ℂ V] where
  compatible : C → C → Prop
  compatible_symm : Symmetric compatible
  compatible_refl : Reflexive compatible
  trace : C → V
  mono : Module.Basis (Label compatible) ℂ V
  mono_trace : ∀ i, mono i = traceMonomial trace i
  eval : T → V →ₐ[ℂ] ℂ
  dense : ∀ f : V, f≠0 → ∀ U : Set T, IsOpen U → U.Nonempty → ∃ x∈U, eval x f≠0
  approach : Pinch compatible → EndApproach T
  trace_finite : ∀ l c, (∀ a∈l.val, compatible a c) →
    FiniteAtAll (approach l) eval (trace c)
  twist : ∀ (l : Pinch compatible) (a : C), a ∈ l.val →
    TwistData (approach l) eval mono a
  pants_exists : ∃ P : Finset C, Pants compatible P

variable (D : ClosedGeometry C T V)

abbrev ClosedGeometry.O (l : Pinch D.compatible) := limitAlgebra (D.approach l) D.eval

theorem ClosedGeometry.away_mono_mem (l : Pinch D.compatible) (i : Label D.compatible)
    (h : Away l i) : D.mono i ∈ D.O l := by
  rw [D.mono_trace]
  apply Subalgebra.prod_mem
  intro c hc
  exact Subalgebra.pow_mem _ (D.trace_finite l c (fun a ha => h a ha c hc)) _

theorem ClosedGeometry.support_away (l : Pinch D.compatible) (f : V)
    (hf : f ∈ D.O l) {i : Label D.compatible} (hi : i ∈ (D.mono.repr f).support) :
    Away l i := by
  intro a ha v hv
  by_contra hc
  let P := D.twist l a ha
  have Hin : permAction D.mono P.perm f = f :=
    finite_invariant _ _ D.dense _ _ P hf
  exact no_crossing_support _ Hin _ (P.infinite_labels i ⟨v,hv,hc⟩) hi

theorem ClosedGeometry.limit_span (l : Pinch D.compatible) :
    Submodule.span ℂ (D.mono '' {i | Away l i}) = (D.O l).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact D.away_mono_mem l i hi
  · intro f hf
    rw [← D.mono.linearCombination_repr f,Finsupp.linearCombination_apply]
    unfold Finsupp.sum
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,D.support_away l f hf hi,rfl⟩)

#print axioms finite_invariant
#print axioms ClosedGeometry.limit_span

end
end FGBasis
