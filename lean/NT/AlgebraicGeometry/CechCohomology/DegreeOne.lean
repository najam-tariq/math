import NT.AlgebraicGeometry.CechCohomology.CechCochains

open Set Topology ContinuousMap

namespace SerreFAC.Cech
noncomputable section
open scoped Classical BigOperators

variable {J X E : Type*} [LinearOrder J] [TopologicalSpace X]

def single (j : J) : Tuple J 0 :=
  ⟨fun _ => j,fun i k h => (ne_of_lt h ((Fin.eq_zero i).trans (Fin.eq_zero k).symm)).elim⟩

theorem single_eq (t : Tuple J 0) : single (t.val 0)=t := by
  apply Subtype.ext
  funext i
  rw [Fin.eq_zero i]
  rfl

omit [TopologicalSpace X] in
@[simp] theorem domain_single (U : J → Set X) (j : J) : domain U (single j)=U j := by
  ext x
  exact ⟨fun h => h 0,fun h _ => h⟩

theorem delta_sub {U : J → Set X} {A : Set X} {n : ℕ} (a b : cochains U A n) :
    δ (a-b) = δ a-δ b := by
  apply cochain_ext
  intro t x
  simp only [δ_value,Pi.sub_apply,LocallyConstant.sub_apply,mul_sub,Finset.sum_sub_distrib]

def const0 {U : J → Set X} {A : Set X} (v : ℤ) : cochains U A 0 :=
  fun _ => LocallyConstant.const _ v

theorem delta_const0 {U : J → Set X} {A : Set X} (v : ℤ) : δ (const0 (U := U) (A := A) v)=0 := by
  apply cochain_ext
  intro t x
  simp [δ_value,Fin.sum_univ_two,const0]

theorem normalize_one_coordinate {U : J → Set X} {A : Set X} (k : J)
    (hconn : IsPreconnected (U k ∩ A)) (u : cochains U A 0) :
    ∃ v : cochains U A 0, δ v=δ u ∧ ∀ x, v (single k) x=0 := by
  let S := domain U (single k) ∩ A
  have hS : IsPreconnected S := by simpa [S] using hconn
  by_cases h : Nonempty ↥S
  · let x₀ : ↥S := Classical.choice h
    let m := u (single k) x₀
    refine ⟨u-const0 m,by simp [delta_sub,delta_const0],?_⟩
    intro x
    haveI : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.mp hS
    have h' := (u (single k)).isLocallyConstant.apply_eq_of_isPreconnected
      (s := (univ : Set ↥S)) isPreconnected_univ (mem_univ x) (mem_univ x₀)
    change u (single k) x-m=0
    exact sub_eq_zero.mpr h'
  · exact ⟨u,rfl,fun x => (h ⟨x⟩).elim⟩

/-- A restricted cover containing just one member through the
exceptional point can be glued in degree one. Subtract a constant
on each whole piece, making the primitive zero on that member's
part inside every block. Its remaining global value is zero. -/
theorem exact_one_by_blocks {P : E → Set X} (H : Pieces P) {U : J → Set X} {A : Set X}
    (k : J)
    (cover_other : ∀ j≠k, ∀ x∈U j∩A, ∃ e, x∈P e)
    (cover_pair : ∀ t : Tuple J 1, ∀ x∈domain U t∩A, ∃ e, x∈P e)
    (hconn : ∀ e, IsPreconnected (U k ∩ (A∩P e)))
    (localExact : ∀ e, AllExact U (A∩P e) 0) :
    AllExact U A 0 := by
  classical
  intro c hc
  have localPrim (e : E) : ∃ u : cochains U (A∩P e) 0,
      δ u=restrict inter_subset_left c ∧ ∀ x, u (single k) x=0 := by
    obtain ⟨u,hu⟩ := localExact e (restrict inter_subset_left c) (by
      rw [← restrict_δ,hc]; rfl)
    obtain ⟨v,hv,hzero⟩ := normalize_one_coordinate k (hconn e) u
    exact ⟨v,hv.trans hu,hzero⟩
  choose u hu hzero using localPrim
  have cov (t : Tuple J 0) (ht : t≠single k) (x : X) (hx : x∈domain U t∩A) :
      ∃ e, x∈P e := by
    obtain h := single_eq t
    have hneq : t.val 0≠k := fun he => ht (by rw [← h,he])
    exact cover_other (t.val 0) hneq x ⟨hx.1 0,hx.2⟩
  let v : cochains U A 0 := fun t =>
    if ht : t=single k then 0 else
    paste H (cov t ht) (fun e => pull (show (domain U t∩A)∩P e ⊆ domain U t∩(A∩P e)
      from fun _ h => ⟨h.1.1,h.1.2,h.2⟩) (u e t))
  have hV (e : E) : restrict (inter_subset_left : A∩P e ⊆ A) v = u e := by
    apply cochain_ext
    intro t x
    rw [restrict_value]
    by_cases ht : t=single k
    · subst t
      simpa [v] using (hzero e x).symm
    · simp only [v,dif_neg ht]
      rw [paste_value H (cov t ht) _ x.property.2.2,pull_apply]
  exact ⟨v,restrict_jointly_inj cover_pair fun e => by rw [restrict_δ,hV e,hu e]⟩

#print axioms exact_one_by_blocks

end
end SerreFAC.Cech
