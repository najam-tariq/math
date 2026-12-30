import NT.NetworkScience.IsolatedCenter.Aggregate
import Mathlib.Logic.Relation

namespace Flock

open Set Filter Finset
open scoped Topology

noncomputable section

/-- The proximity graph from the strict indicator cutoff of §II.C. -/
def Adjacent (q : Config) (i j : Agent) : Prop :=
  i≠j ∧ ‖q j-q i‖<cutoff

def Connected (q : Config) : Prop := ∀ i j, Relation.ReflTransGen (Adjacent q) i j

def TwoComponents (q : Config) : Prop :=
  (∀ i : Pt, ¬ Adjacent q none (some i)) ∧
  (∀ i j : Pt, Relation.ReflTransGen (Adjacent q) (some i) (some j)) ∧ ¬ Connected q

theorem Adjacent.symm {q : Config} {i j : Agent} (h : Adjacent q i j) : Adjacent q j i :=
  ⟨h.1.symm,by rw [norm_sub_rev]; exact h.2⟩

theorem board_no_center_edge {q : Config} (hq : Board q) (i : Pt) :
    ¬ Adjacent q none (some i) := by
  intro h
  have hg := board_center_gap hq.1 hq.2.1 hq.2.2 i
  have he : shapeOf q i+outerMean q=q (some i) := congrFun (assemble_split q) (some i)
  rw [he] at hg
  exact (not_lt_of_ge hg.le) h.2

theorem board_mesh_edge {q : Config} (hq : Board q) {e : Edge} {i j : Pt}
    (he : SameEdge (edges e) i j) : Adjacent q (some i) (some j) := by
  have hlen := same_edge_unit he
  have hn : i≠j := by
    intro heq
    subst j
    simp at hlen
  have hq₁ : qdiff i j=1 := by
    have h := ref_gap_sq i j
    rw [norm_sub_rev,hlen,one_pow] at h
    exact_mod_cast h.symm
  refine ⟨fun h=>hn (Option.some.inj h),?_⟩
  have heq : q (some j)-q (some i)=side (shapeOf q) i j := by
    unfold side shapeOf centered outer
    ring
  rw [heq]
  exact (cutoff_gaps hq.1).2.2 i j hq₁

theorem board_distinct {q : Config} (hq : Board q) : Function.Injective q := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · rename_i j
    exfalso
    apply board_no_center_edge hq j
    refine ⟨by simp,?_⟩
    rw [hab,sub_self,norm_zero]
    norm_num [cutoff]
  · rename_i i
    exfalso
    apply board_no_center_edge hq i
    refine ⟨by simp,?_⟩
    rw [hab,sub_self,norm_zero]
    norm_num [cutoff]
  · rename_i i j
    by_contra hn
    have hn' : i≠j := fun h=>hn (congrArg some h)
    have heq : q (some j)-q (some i)=side (shapeOf q) i j := by
      unfold side shapeOf centered outer
      ring
    have hzero : ‖side (shapeOf q) i j‖=0 := by rw [←heq,hab,sub_self,norm_zero]
    by_cases hx : qdiff i j=1
    · have ht := (abs_le.mp (active_len_bounds hq.1 hx)).1
      norm_num [hzero,delta] at ht
    · have ht := (cutoff_gaps hq.1).2.1 i j hn' hx
      norm_num [hzero,cutoff] at ht

theorem board_twoComponents {q : Config} (hq : Board q) : TwoComponents q := by
  let edge := Adjacent q
  have hw (i : Pt) : Relation.ReflTransGen edge (some (walk 0)) (some (walk i)) := by
    induction i using Fin.strong_induction_on with
    | h i ih =>
      by_cases hi : i=0
      · subst i
        exact .refl
      · obtain ⟨hlt,he⟩ := walk_growth i hi
        exact (ih _ hlt).tail (board_mesh_edge hq he)
  have hwalk (i : Pt) : Relation.ReflTransGen edge (some (walk 0)) (some i) := by
    simpa only [walk_onto] using hw (walkIndex i)
  have hnone (i : Agent) (h : Relation.ReflTransGen edge none i) : i=none := by
    induction h with
    | refl => rfl
    | @tail a b _ hab ih =>
      cases b with
      | none => rfl
      | some j =>
        subst a
        exact (board_no_center_edge hq j hab).elim
  refine ⟨board_no_center_edge hq,fun i j=>?_ ,fun hc=>?_⟩
  · exact ((hwalk i).swap.mono (fun _ _ h=>Adjacent.symm h)).trans (hwalk j)
  · exact (by decide : (some (0:Pt):Agent)≠none) (hnone _ (hc none (some 0)))

def CentersAtOrigin (q : Config) : Prop := (∑ i, q i)=0

def PositionalWitness (lam : ℝ) (q : Config) : Prop :=
  CentersAtOrigin q ∧ IsLocalMin (publishedU lam) q ∧ TwoComponents q

theorem ref_minimum_on_board {lam : ℝ} (hpos : 0 < lam) (hupper : lam ≤ feedback) :
    ∃ q : Config, PositionalWitness lam q ∧ BoardInner q ∧
      (∀ x, Board x → publishedU lam q ≤ publishedU lam x) ∧
      publishedU lam q < baseline+barrier/2 := by
  obtain ⟨y,hy,hyi,hyref,hymin⟩ := interior_minimum hpos.le hupper
  let q := assemble y 0 0
  have hqc : CentersAtOrigin q := by
    unfold CentersAtOrigin q
    rw [Fintype.sum_option]
    simp only [assemble,add_zero,zero_add]
    exact hy.1
  have hqi : BoardInner q := by
    refine ⟨?_,?_,?_⟩
    · rw [show shapeOf q=y from shape_assemble hy.1 _ _]
      exact hyi
    · rw [show outerMean q=0 from mean_assemble hy.1 _ _,norm_zero]
      exact neighborhoodRadius_pos
    · simpa only [q,assemble,norm_zero] using neighborhoodRadius_pos
  have hUq : publishedU lam q=baseline+shapeEnergy lam y := by
    have h := U_assemble lam hy (m:=0) (z:=0) (by simpa using neighborhoodRadius_pos.le)
      (by simpa using neighborhoodRadius_pos.le)
    simpa [q] using h
  have hmin (x : Config) (hx : Board x) : publishedU lam q≤publishedU lam x := by
    rw [hUq,U_board lam hx]
    have h₁ := hymin (shapeOf x) hx.1
    have h₂ : 0 ≤ (lam/2)*(30*‖outerMean x‖^2+‖x none‖^2) := by positivity
    linarith
  have hlocal : IsLocalMin (publishedU lam) q := by
    exact Filter.mem_of_superset (boardInner_open.mem_nhds hqi)
      (fun x hx=>hmin x (boardInner_board hx))
  refine ⟨q,⟨hqc,hlocal,board_twoComponents (boardInner_board hqi)⟩,hqi,hmin,?_⟩
  rw [hUq]
  linarith only [hyref.trans_lt (ref_energy_lt hupper)]

/-- Published Conjecture 1 at the permitted parameters a=b=epsilon=d=1,
r=11/10 and h=99/100, even restricted to centered planar configurations. -/
def ConnectivityClaim : Prop :=
  ∀ (lam : ℝ) (q : Config), 0 < lam → CentersAtOrigin q →
    IsLocalMin (publishedU lam) q → Connected q

theorem published_connectivity_false : ¬ ConnectivityClaim := by
  intro h
  obtain ⟨q,hq,_,_,_⟩ := ref_minimum_on_board feedback_pos le_rfl
  exact hq.2.2.2.2 (h feedback q feedback_pos hq.1 hq.2.1)

theorem positive_boundary_separation {lam : ℝ} (hpos : 0 < lam)
    {q : Config} (hqEnergy : publishedU lam q < baseline+barrier/2)
    (hqMin : ∀ x, Board x → publishedU lam q ≤ publishedU lam x) :
    ∃ gain : ℝ, 0 < gain ∧ ∀ x, Board x → ¬ BoardInner x →
      publishedU lam q+gain ≤ publishedU lam x := by
  let gain := min (baseline+barrier/2-publishedU lam q) ((lam/2)*neighborhoodRadius^2)
  have hgain : 0 < gain := lt_min (sub_pos.mpr hqEnergy) (by positivity [neighborhoodRadius_pos])
  refine ⟨gain,hgain,?_⟩
  intro x hx hn
  rw [U_board lam hx]
  have hpos₀ : 0 ≤ (lam/2)*(30*‖outerMean x‖^2+‖x none‖^2) := by positivity
  by_cases hxin : Inner (shapeOf x)
  · have ht : neighborhoodRadius ≤ ‖outerMean x‖ ∨ neighborhoodRadius ≤ ‖x none‖ := by
      by_contra! hh
      exact hn ⟨hxin,hh.1,hh.2⟩
    have hm : neighborhoodRadius^2 ≤ 30*‖outerMean x‖^2+‖x none‖^2 := by
      rcases ht with hm|hm
      · have hsq := (sq_le_sq₀ neighborhoodRadius_pos.le (norm_nonneg _)).mpr hm
        linarith [sq_nonneg ‖outerMean x‖,sq_nonneg ‖x none‖]
      · have hsq := (sq_le_sq₀ neighborhoodRadius_pos.le (norm_nonneg _)).mpr hm
        linarith [sq_nonneg ‖outerMean x‖]
    have hR : gain ≤ (lam/2)*(30*‖outerMean x‖^2+‖x none‖^2) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hm (by positivity))
    let x' := assemble (shapeOf x) 0 0
    have hX : Board x' := by
      refine ⟨?_,?_,?_⟩
      · simpa only [x',shape_assemble hx.1.1] using hx.1
      · simpa only [x',mean_assemble hx.1.1,norm_zero] using neighborhoodRadius_pos.le
      · simpa only [x',assemble,norm_zero] using neighborhoodRadius_pos.le
    have hJ := hqMin x' hX
    have hY : publishedU lam x'= baseline+shapeEnergy lam (shapeOf x) := by
      simpa [x'] using U_assemble lam hx.1 (m:=0) (z:=0)
        (by simpa using neighborhoodRadius_pos.le) (by simpa using neighborhoodRadius_pos.le)
    rw [hY] at hJ
    linarith
  · have ht := shape_boundary hpos.le hx.1 hxin
    have hg : gain ≤ baseline+barrier/2-publishedU lam q := min_le_left _ _
    linarith

#print axioms published_connectivity_false
#print axioms positive_boundary_separation
end
end Flock
