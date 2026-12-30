import NT.DynamicalSystems.AutonomousAttractor.ResponseProductForwardLimit

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)

local notation "ψ" => responseGraph (baseReturn p) (responseChoiceRho i) (responseChoiceOn i Prod.fst Prod.snd)

theorem sectionGraph_mem_iff (q : SectionState) :
    q∈sectionGraph p i ↔ q.2.2=ψ (q.1.1,q.2.1) := by
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    refine ⟨((q.1.1,q.2.1),q.1.2),?_⟩
    exact Prod.ext rfl (Prod.ext rfl h.symm)

theorem sectionReturn_mem_sectionGraph (q : SectionState) :
    sectionReturn p β i q∈sectionGraph p i ↔ q∈sectionGraph p i := by
  rw [sectionGraph_mem_iff,sectionGraph_mem_iff]
  change responseChoiceRho i*q.2.2+responseChoiceOn i Prod.fst Prod.snd (q.1.1,q.2.1)=
    ψ (baseReturn p (q.1.1,q.2.1)) ↔ _
  rw [responseGraph_equation (baseReturn p) (responseChoiceRho_pos i).le
    (responseChoiceRho_lt_one i) _ (responseChoiceOn_bound i Prod.fst Prod.snd)]
  simp only [add_left_inj]
  exact mul_left_cancel_iff_of_pos (responseChoiceRho_pos i)

variable {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p β i hQ c hB hR
local notation "M" => RoofClock.RoofSpace (C)
local notation "K" => sectionGraph p i
local notation "S" => RoofClock.suspendedSet C K

theorem productRoof_iterate_mem_sectionGraph (n : ℤ) (q : SectionState) :
    (C).iterate n q∈K ↔ q∈K := by
  have hone (x : SectionState) : (C).iterate 1 x∈K ↔ x∈K :=
    sectionReturn_mem_sectionGraph p β i x
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [RoofClock.iterate_add]
    exact (hone _).trans ih
  | pred k ih =>
    have h := hone ((C).iterate (-(k:ℤ)-1) q)
    rw [← RoofClock.iterate_add,sub_add_cancel] at h
    exact h.symm.trans ih

/-- The signed-height preimage is the same response graph at every
height; passage through any number of seams does not change membership. -/
theorem productRoof_normalize_mem_suspendedGraph (q : SectionState×ℝ) :
    (C).normalize q∈S ↔ q.1∈K := by
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨n,hn⟩ := ((C).normalize_eq_iff_branch a q).mp he
    have hbase := congrArg Prod.fst hn
    change (C).iterate n a.1=q.1 at hbase
    rw [← hbase,productRoof_iterate_mem_sectionGraph]
    exact ha.1
  · intro hq
    let n := (C).indexAt q.1 (q.2+0)
    let a := (C).move 0 q
    have ha : InRoof (C).roof a := (C).move_inRoof 0 q
    have hb : a.1∈K := (productRoof_iterate_mem_sectionGraph p β i hQ c hB hR n q.1).2 hq
    refine ⟨a,⟨hb,ha.1,ha.2.le⟩,?_⟩
    exact RoofClock.RoofSpace.ext ((C).move_zero a ha)

/-- In the signed covering coordinates, the actual product attractor
is exactly the graph of the archived response in the response coordinate. -/
theorem productAttractor_mem_signed_coordinates (q : VT) :
    roofToProduct p β i hQ c hB hPulse hR
      (signedProjection p β i hQ c (fun x => roof_mem_of_close hB (hR x)) q)
      ∈productAttractor p β i hQ c hB hPulse hR ↔
      q.1.2.2=ψ ((q.1.1.1:UnitAddCircle),(q.1.2.1:UnitAddCircle)) := by
  let E := responseProductHomeomorph p β i hQ c hB hPulse hR
  change E ((C).normalize (reduceClock q))∈E '' S ↔ _
  rw [E.injective.mem_set_image,productRoof_normalize_mem_suspendedGraph,sectionGraph_mem_iff]
  rfl

theorem productAttractor_empty_interior :
    interior (productAttractor p β i hQ c hB hPulse hR)=∅ := by
  let E := responseProductHomeomorph p β i hQ c hB hPulse hR
  let K' := productAttractor p β i hQ c hB hPulse hR
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨q,hq⟩ := (C).normalize_surjective (E.symm y)
  let vertical (u : ℝ) : SectionState×ℝ := ((q.1.1,(q.1.2.1,u)),q.2)
  let f := E ∘ (C).normalize ∘ vertical
  have hV : Continuous vertical :=
    ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  have hf : Continuous f := E.continuous.comp ((C).normalize_continuous.comp hV)
  have hEval : f q.1.2.2=y := by
    have hq' : vertical q.1.2.2=q := rfl
    simp only [f,comp_apply,hq',hq,E.apply_symm_apply]
  have hN : f ⁻¹' K'∈𝓝 q.1.2.2 := hf.continuousAt (by
    rw [hEval]
    exact mem_interior_iff_mem_nhds.mp hy)
  have hSub : f ⁻¹' K'⊆{ψ (q.1.1.1,q.1.2.1)} := by
    intro u hu
    change E ((C).normalize (vertical u))∈E '' S at hu
    obtain ⟨a,ha,he⟩ := hu
    have h := (productRoof_normalize_mem_suspendedGraph p β i hQ c hB hR (vertical u)).1
      (E.injective he ▸ ha)
    exact (sectionGraph_mem_iff p i (vertical u).1).1 h
  have hBad := mem_interior_iff_mem_nhds.mpr (mem_of_superset hN hSub)
  simp only [interior_singleton,mem_empty_iff_false] at hBad

#print axioms productRoof_normalize_mem_suspendedGraph
#print axioms productAttractor_mem_signed_coordinates
#print axioms productAttractor_empty_interior

end
end AutonomousStrange.BaseProjective
