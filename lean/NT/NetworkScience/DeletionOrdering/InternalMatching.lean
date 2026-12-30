import NT.NetworkScience.DeletionOrdering.MatchingConcrete

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Match

/-- A uniform one-type configuration model on a labeled stub set
is the uniform law on these fixed-point-free involutions. -/
structure BareValid {A : Type*} (p : Equiv.Perm A) : Prop where
  involutive : Function.Involutive p
  noFixed : ∀ a, p a≠a

def Bare (A : Type*) := {p : Equiv.Perm A // BareValid p}

instance (A : Type*) [Finite A] : Fintype (Bare A) := Fintype.ofFinite (Subtype _)

variable {A I : Type*} [Fintype A] [DecidableEq I]
  {color : A→I} {M : I→I→ℕ}

def internal (p : Full color M) (i : I) : Finset A := incidence color p.1 i i

lemma mem_internal (p : Full color M) (i : I) (a : A) :
    a∈internal p i ↔ color a=i ∧ color (p.1 a)=i := by simp [internal,incidence]

lemma internal_card (p : Full color M) (i : I) : (internal p i).card=M i i :=
  p.2.counts i i

lemma internal_image_iff (p : Full color M) (i : I) (a : A) :
    p.1 a∈internal p i ↔ a∈internal p i := by
  simp only [mem_internal,p.2.involutive a,and_comm]

def GivenInternal (color : A→I) (M : I→I→ℕ) (i : I) (S : Finset A) :=
  {p : Full color M // internal p i=S}

instance (i : I) (S : Finset A) : Fintype (GivenInternal color M i S) :=
  Fintype.ofFinite (Subtype _)

namespace GivenInternal

variable {i : I} {S : Finset A} (p : GivenInternal color M i S)

lemma color_of_mem (p : GivenInternal color M i S) {a : A} (ha : a∈S) : color a=i :=
  ((mem_internal p.1 i a).mp (p.2.symm ▸ ha)).1

lemma image_iff (a : A) : p.1.1 a∈S ↔ a∈S := by
  simpa only [p.2] using internal_image_iff p.1 i a

def restrictPerm : Equiv.Perm (↥S) where
  toFun a := ⟨p.1.1 a,(p.image_iff a).mpr a.2⟩
  invFun a := ⟨p.1.1 a,(p.image_iff a).mpr a.2⟩
  left_inv a := Subtype.ext (p.1.2.involutive a.1)
  right_inv a := Subtype.ext (p.1.2.involutive a.1)

def localMatching : Bare (↥S) :=
  ⟨p.restrictPerm,⟨fun a => Subtype.ext (p.1.2.involutive a.1),fun a h =>
    p.1.2.noFixed _ (congrArg Subtype.val h)⟩⟩

def replaceFun (σ : Bare (↥S)) (a : A) : A :=
  if h : a∈S then (σ.1 ⟨a,h⟩).1 else p.1.1 a

lemma replaceFun_in (σ : Bare (↥S)) {a : A} (ha : a∈S) :
    p.replaceFun σ a=(σ.1 ⟨a,ha⟩).1 := dif_pos ha

lemma replaceFun_out (σ : Bare (↥S)) {a : A} (ha : a∉S) :
    p.replaceFun σ a=p.1.1 a := dif_neg ha

lemma replaceFun_involutive (σ : Bare (↥S)) : Function.Involutive (p.replaceFun σ) := by
  intro a
  by_cases ha : a∈S
  · rw [p.replaceFun_in σ ha,p.replaceFun_in σ (σ.1 ⟨a,ha⟩).2]
    exact congrArg Subtype.val (σ.2.involutive ⟨a,ha⟩)
  · rw [p.replaceFun_out σ ha,p.replaceFun_out σ (fun h => ha ((p.image_iff a).mp h))]
    exact p.1.2.involutive a

lemma replaceFun_ne (σ : Bare (↥S)) (a : A) : p.replaceFun σ a≠a := by
  by_cases ha : a∈S
  · rw [p.replaceFun_in σ ha]
    exact fun h => σ.2.noFixed ⟨a,ha⟩ (Subtype.ext h)
  · rw [p.replaceFun_out σ ha]
    exact p.1.2.noFixed a

lemma replaceFun_color (σ : Bare (↥S)) (a : A) :
    color (p.replaceFun σ a)=color (p.1.1 a) := by
  by_cases ha : a∈S
  · rw [p.replaceFun_in σ ha]
    exact (p.color_of_mem (σ.1 ⟨a,ha⟩).2).trans (p.color_of_mem ((p.image_iff a).mpr ha)).symm
  · rw [p.replaceFun_out σ ha]

def replacePerm (σ : Bare (↥S)) : Equiv.Perm A :=
  ⟨p.replaceFun σ,p.replaceFun σ,p.replaceFun_involutive σ,p.replaceFun_involutive σ⟩

def replaceFull (σ : Bare (↥S)) : Full color M :=
  ⟨p.replacePerm σ, p.replaceFun_involutive σ,p.replaceFun_ne σ,fun i' j' => by
    rw [← p.1.2.counts i' j']
    congr 1
    ext a
    simp [incidence,replacePerm,p.replaceFun_color σ a]⟩

def replace (σ : Bare (↥S)) : GivenInternal color M i S :=
  ⟨p.replaceFull σ, by
    apply Eq.trans _ p.2
    ext a
    simp only [mem_internal,replaceFull,replacePerm,Equiv.coe_fn_mk,p.replaceFun_color σ a]⟩

lemma restrict_replace (σ : Bare (↥S)) : (p.replace σ).localMatching=σ := by
  apply Subtype.ext
  ext a
  exact congrArg (fun a : A => a) (p.replaceFun_in σ a.2)

lemma replace_twice (σ τ : Bare (↥S)) : (p.replace σ).replace τ=p.replace τ := by
  apply Subtype.ext
  apply Subtype.ext
  ext a
  by_cases ha : a∈S
  · exact ((p.replace σ).replaceFun_in τ ha).trans (p.replaceFun_in τ ha).symm
  · exact ((p.replace σ).replaceFun_out τ ha).trans
      ((p.replaceFun_out σ ha).trans (p.replaceFun_out τ ha).symm)

lemma replace_own : p.replace p.localMatching=p := by
  apply Subtype.ext
  apply Subtype.ext
  ext a
  by_cases ha : a∈S
  · exact p.replaceFun_in p.localMatching ha
  · exact p.replaceFun_out p.localMatching ha

def localFiberEquiv (σ τ : Bare (↥S)) :
    {p : GivenInternal color M i S // p.localMatching=σ} ≃
      {p : GivenInternal color M i S // p.localMatching=τ} where
  toFun p := ⟨p.1.replace τ,p.1.restrict_replace τ⟩
  invFun p := ⟨p.1.replace σ,p.1.restrict_replace σ⟩
  left_inv p := Subtype.ext (by
    change (p.1.replace τ).replace σ=p.1
    rw [replace_twice]
    exact (congrArg p.1.replace p.2.symm).trans p.1.replace_own)
  right_inv p := Subtype.ext (by
    change (p.1.replace σ).replace τ=p.1
    rw [replace_twice]
    exact (congrArg p.1.replace p.2.symm).trans p.1.replace_own)

/-- Given the exact internal set, every one-type matching on that set
has the same number of completions to the colored matching. -/
theorem local_uniform_count (σ : Bare (↥S)) :
    Fintype.card {p : GivenInternal color M i S // p.localMatching=σ} *
      Fintype.card (Bare (↥S)) = Fintype.card (GivenInternal color M i S) := by
  have hc (τ : Bare (↥S)) :
      Fintype.card {p : GivenInternal color M i S // p.localMatching=τ} =
      Fintype.card {p : GivenInternal color M i S // p.localMatching=σ} :=
    Fintype.card_congr (localFiberEquiv τ σ)
  have he := Fintype.card_congr
    (Equiv.sigmaFiberEquiv (fun p : GivenInternal color M i S => p.localMatching))
  rw [Fintype.card_sigma] at he
  rw [← he]
  simp only [hc,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,mul_comm]

theorem local_uniform_probability (σ : Bare (↥S)) [Nonempty (GivenInternal color M i S)] :
    (Fintype.card {p : GivenInternal color M i S // p.localMatching=σ}:ℝ) /
        Fintype.card (GivenInternal color M i S) =
      (1:ℝ)/Fintype.card (Bare (↥S)) := by
  have hb : 0<(Fintype.card (Bare (↥S)):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨σ⟩)
  have hc : 0<(Fintype.card (GivenInternal color M i S):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_eq_div_iff hc.ne' hb.ne').2
  rw [one_mul]
  exact_mod_cast local_uniform_count σ

#print axioms local_uniform_probability

end GivenInternal

end Match
end
end Newman
