import Mathlib

namespace BasinCrisis

open Set Function Filter
open scoped Topology

variable {S : Type*}

def forwardImage (F : S→S) (B : Set S) (n : ℕ) : Set S := (F^[n]) '' B

def trapCore (F : S→S) (B : Set S) : Set S := ⋂ n, forwardImage F B n

theorem mem_trapCore {F : S→S} {B : Set S} {x : S} :
    x∈trapCore F B ↔ ∀ n, x∈forwardImage F B n := mem_iInter

@[simp] theorem forwardImage_zero (F : S→S) (B : Set S) : forwardImage F B 0=B := by
  simp [forwardImage]

theorem forwardImage_succ (F : S→S) (B : Set S) (n : ℕ) :
    forwardImage F B (n+1)=F '' forwardImage F B n := by
  simp only [forwardImage,iterate_succ',image_comp]

theorem forwardImage_step {F : S→S} {B : Set S} (h : MapsTo F B B) (n : ℕ) :
    forwardImage F B (n+1) ⊆ forwardImage F B n := by
  rw [forwardImage,forwardImage,iterate_succ,image_comp]
  exact image_mono h.image_subset

theorem forwardImage_compact [TopologicalSpace S] {F : S→S} {B : Set S} (hc : Continuous F)
    (hB : IsCompact B) (n : ℕ) : IsCompact (forwardImage F B n) :=
  hB.image (hc.iterate n)

theorem trapCore_subset (F : S→S) (B : Set S) : trapCore F B ⊆ B := by
  simpa only [forwardImage_zero] using (iInter_subset (forwardImage F B) 0)

variable [TopologicalSpace S] [T2Space S]

theorem trapCore_compact {F : S→S} {B : Set S} (hc : Continuous F) (hB : IsCompact B) :
    IsCompact (trapCore F B) :=
  hB.of_isClosed_subset (isClosed_iInter fun n => (forwardImage_compact hc hB n).isClosed)
    (trapCore_subset F B)

theorem trapCore_nonempty {F : S→S} {B : Set S} (hc : Continuous F) (hB : IsCompact B)
    (hn : B.Nonempty) (h : MapsTo F B B) : (trapCore F B).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (forwardImage F B)
    (forwardImage_step h) (fun _ => hn.image _) (forwardImage_compact hc hB 0)
    (fun n => (forwardImage_compact hc hB n).isClosed)

/-- The full forward-image intersection of a compact trap is invariant
onto, including when the map is not globally invertible. -/
theorem trapCore_image_eq {F : S→S} {B : Set S} (hc : Continuous F)
    (hB : IsCompact B) (h : MapsTo F B B) : F '' trapCore F B = trapCore F B := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply mem_trapCore.mpr
    intro n
    cases n with
    | zero =>
      simpa only [forwardImage_zero] using h (trapCore_subset F B hx)
    | succ n =>
      rw [forwardImage_succ]
      exact ⟨x,mem_trapCore.mp hx n,rfl⟩
  · intro hy
    let Q := fun n => forwardImage F B n ∩ F ⁻¹' ({y} : Set S)
    have hQ n : (Q n).Nonempty := by
      have hn := mem_trapCore.mp hy (n+1)
      rw [forwardImage_succ] at hn
      obtain ⟨x,hx,he⟩ := hn
      exact ⟨x,hx,he⟩
    have hcQ n : IsCompact (Q n) := (forwardImage_compact hc hB n).inter_right
      (isClosed_singleton.preimage hc)
    have hsQ n : Q (n+1) ⊆ Q n :=
      inter_subset_inter_left _ (forwardImage_step h n)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      Q hsQ hQ (hcQ 0) (fun n => (hcQ n).isClosed)
    exact ⟨x,mem_trapCore.mpr fun n => (mem_iInter.mp hx n).1,(mem_iInter.mp hx 0).2⟩

/-- All initial points in the trap eventually map into any open
neighborhood of the whole core, uniformly in the starting point. -/
theorem trap_uniform_attraction {F : S→S} {B U : Set S} (hc : Continuous F)
    (hB : IsCompact B) (h : MapsTo F B B) (hU : IsOpen U)
    (hcore : trapCore F B ⊆ U) : ∃ n, ∀ m≥n, forwardImage F B m ⊆ U := by
  classical
  have hanti : Antitone (forwardImage F B) := antitone_nat_of_succ_le (forwardImage_step h)
  suffices hs : ∃ n, forwardImage F B n ⊆ U by
    obtain ⟨n,hn⟩ := hs
    exact ⟨n,fun m hm => (hanti hm).trans hn⟩
  by_contra! hs
  let Q := fun n => forwardImage F B n ∩ Uᶜ
  have hQ n : (Q n).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (hs n)
    exact ⟨x,hx,hx'⟩
  have hcQ n : IsCompact (Q n) := (forwardImage_compact hc hB n).inter_right hU.isClosed_compl
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    Q (fun n => inter_subset_inter_left _ (forwardImage_step h n)) hQ (hcQ 0)
      (fun n => (hcQ n).isClosed)
  exact (mem_iInter.mp hx 0).2 (hcore (mem_trapCore.mpr fun n => (mem_iInter.mp hx n).1))

/-- If the only way the next height can vanish in the upper trap
is on C, and C maps onto itself, the entire contact of the core
with height zero is exactly C. -/
theorem exact_core_contact {F : S→S} {B C : Set S} {height : S→ℝ}
    (hc : Continuous F) (hB : IsCompact B) (htrap : MapsTo F B B)
    (hC₁ : C ⊆ B) (hC₀ : ∀ x∈C, height x=0) (hC : F '' C=C)
    (hzero : ∀ x∈B, height (F x)=0 → x∈C) :
    trapCore F B ∩ {x | height x=0}=C := by
  have hCi (n : ℕ) : forwardImage F C n=C := by
    induction n with
    | zero => simp
    | succ n ih => rw [forwardImage_succ,ih,hC]
  ext y
  constructor
  · rintro ⟨hy,hy0⟩
    obtain ⟨x,hx,rfl⟩ := (trapCore_image_eq hc hB htrap).symm ▸ hy
    exact hC ▸ ⟨x,hzero x (trapCore_subset F B hx) hy0,rfl⟩
  · intro hy
    refine ⟨mem_trapCore.mpr (fun n => ?_),hC₀ y hy⟩
    have hi : y∈forwardImage F C n := by rwa [hCi n]
    exact image_mono hC₁ hi

#print axioms exact_core_contact
#print axioms trapCore_image_eq

end BasinCrisis
