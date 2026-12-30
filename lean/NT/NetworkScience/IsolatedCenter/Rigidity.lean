import NT.NetworkScience.IsolatedCenter.Triangle

namespace Flock

open ComplexConjugate Finset

noncomputable section

def side (y : Shape) (i j : Pt) : ℂ := y j-y i

def unitDeviation (y : Shape) (r : ℂ) (i j : Pt) : ℝ :=
  ‖unit (side y i j)-r*side ref i j‖

theorem side_rev (y : Shape) (i j : Pt) : side y j i = -side y i j := by
  unfold side; ring

theorem unitDeviation_symm (y : Shape) (r : ℂ) (i j : Pt) :
    unitDeviation y r j i = unitDeviation y r i j := by
  unfold unitDeviation
  rw [side_rev y i j,side_rev ref i j,unit_neg,mul_neg,neg_sub_neg,norm_sub_rev]

theorem sameEdge_value (y : Shape) (r : ℂ) {e : Edge} {i j : Pt}
    (h : SameEdge (edges e) i j) :
    unitDeviation y r (edges e).1 (edges e).2 = unitDeviation y r i j := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,unitDeviation_symm]

theorem side_close_reference {y : Shape} {r : ℂ}
    (hy : ∀ i, ‖y i-r*ref i‖≤delta) (i j : Pt) :
    ‖side y i j-r*side ref i j‖≤2*delta := by
  unfold side
  rw [mul_sub]
  exact (norm_sub_sub_bound _ _ _ _).trans (by linarith [hy i,hy j])

theorem triangle_close_all {y : Shape}
    (hy : ∀ i j, ‖side ref i j‖=1 → |‖side y i j‖-1|≤eta)
    {r₀ : ℂ} (hr₀ : ‖r₀‖=1) (hrδ : ∀ i, ‖y i-r₀*ref i‖≤delta)
    {r : ℂ} (hr : ‖r‖=1)
    {i j k : Pt} (ha : ‖side ref i j‖=1) (hb : ‖side ref i k‖=1)
    (hc : ‖side ref j k‖=1) :
    unitDeviation y r i k ≤ unitDeviation y r i j + 10*eta := by
  have hdiff (z : Shape) : side z i j-side z i k= -side z j k := by unfold side; ring
  refine triangle_transfer hr₀ ha hb ?_ (hy _ _ ha) (hy _ _ hb) ?_
    (side_close_reference hrδ _ _) (side_close_reference hrδ _ _) hr
  · rw [hdiff,norm_neg,hc]
  · rw [hdiff,norm_neg]
    exact hy _ _ hc

theorem all_direction_errors {y : Shape} {r₀ : ℂ} (h₀ : ‖r₀‖=1)
    (hδ : ∀ i, ‖y i-r₀*ref i‖≤delta)
    (he : ∀ i j, ‖side ref i j‖=1 → |‖side y i j‖-1|≤eta) :
    ∃ r : ℂ, ‖r‖=1 ∧
      ∀ e : Edge, unitDeviation y r (edges e).1 (edges e).2 ≤ (e.val:ℝ)*10*eta := by
  let i := (edges 0).1
  let j := (edges 0).2
  let a := side ref i j
  let x := side y i j
  have ha : ‖a‖=1 := ref_unit (edge_unit_lattice 0)
  have hx : 0 < ‖x‖ := by
    have h := (abs_le.mp (he i j ha)).1
    change -eta ≤ ‖x‖-1 at h
    norm_num [eta,delta] at h
    linarith
  let r := unit x*conj a
  have hr : ‖r‖=1 := by rw [show r=unit x*conj a from rfl,norm_mul,unit_norm hx,Complex.norm_conj,ha,one_mul]
  have hRa : r*a=unit x := by
    dsimp [r]
    rw [mul_assoc,mul_comm (conj a) a,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha,
      one_pow,Complex.ofReal_one,mul_one]
  refine ⟨r,hr,?_⟩
  intro e
  induction e using Fin.strong_induction_on with
  | h e ih =>
    by_cases hZ : e=0
    · subst e
      change ‖unit x-r*a‖ ≤ (((0:Edge).val):ℝ)*10*eta
      simp [hRa]
    · obtain ⟨hlt,hP,hQ,hM⟩ := edge_growth e hZ
      have hdir := triangle_close_all he h₀ hδ hr (same_edge_unit hP) (same_edge_unit hQ) (ref_unit hM)
      rw [←sameEdge_value _ r hP,←sameEdge_value _ r hQ] at hdir
      have hI := ih (edgeParent e) hlt
      have hn : ((edgeParent e).val:ℝ)+1 ≤ e.val := by
        exact_mod_cast (Nat.succ_le_iff.mpr hlt : (edgeParent e).val+1 ≤ e.val)
      exact hdir.trans ((add_le_add hI le_rfl).trans (by
        have hR := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by norm_num : (0:ℝ)≤10)) eta_pos.le
        linarith))

theorem displacement_bound {y : Shape} {r : ℂ}
    (he : ∀ i j, ‖side ref i j‖=1 → |‖side y i j‖-1|≤eta)
    (hd : ∀ e : Edge, unitDeviation y r (edges e).1 (edges e).2 ≤ (e.val:ℝ)*10*eta)
    {e : Edge} {i j : Pt} (hij : SameEdge (edges e) i j) :
    ‖side y i j-r*side ref i j‖ ≤ 601*eta := by
  have hne : 0 < ‖side y i j‖ := by
    have h := (abs_le.mp (he _ _ (same_edge_unit hij))).1
    norm_num [eta,delta] at h
    linarith
  have h₁ : ‖side y i j-unit (side y i j)‖ ≤ eta := by
    rw [norm_sub_rev,unit_error hne]
    exact he _ _ (same_edge_unit hij)
  have h₂ := hd e
  rw [sameEdge_value _ _ hij] at h₂
  have h₃ : (e.val:ℝ) ≤ 60 := by exact_mod_cast e.isLt.le
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (by norm_num : (0:ℝ)≤10)) eta_pos.le
  exact (norm_sub_tri _ (unit (side y i j)) _).trans (by unfold unitDeviation at h₂; linarith)

theorem centered_rigidity {y : Shape} (hc : ∑ i : Pt, y i=0)
    {r₀ : ℂ} (h₀ : ‖r₀‖=1) (hδ : ∀ i, ‖y i-r₀*ref i‖≤delta)
    (he : ∀ i j, ‖side ref i j‖=1 → |‖side y i j‖-1|≤eta) :
    ∃ r : ℂ, ‖r‖=1 ∧ ∀ i, ‖y i-r*ref i‖ < delta := by
  obtain ⟨r,hr,hR⟩ := all_direction_errors h₀ hδ he
  let T := y (walk 0)-r*ref (walk 0)
  let err (i : Pt) : ℂ := y i-r*ref i-T
  have hpos (i : Pt) : ‖err (walk i)‖ ≤ (i.val:ℝ)*601*eta := by
    induction i using Fin.strong_induction_on with
    | h i ih =>
      by_cases hz : i=0
      · subst i
        change ‖T-T‖≤((0:ℕ):ℝ)*601*eta
        simp
      · obtain ⟨hlt,hg⟩ := walk_growth i hz
        have hstep := displacement_bound he hR hg
        have heq : err (walk i)=err (walk (walkParent i))+
            (side y (walk (walkParent i)) (walk i)-r*side ref (walk (walkParent i)) (walk i)) := by
          unfold err side
          ring
        rw [heq]
        refine (norm_add_le _ _).trans ((add_le_add (ih (walkParent i) hlt) hstep).trans ?_)
        have hh : ((walkParent i).val:ℝ)+1 ≤ i.val := by
          exact_mod_cast (Nat.succ_le_iff.mpr hlt : (walkParent i).val+1 ≤ i.val)
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ)≤601)) eta_pos.le
        linarith
  let B := (30:ℝ)*601*eta
  have hB (i : Pt) : ‖err i‖≤B := by
    have h' := hpos (walkIndex i)
    rw [walk_onto] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show ((walkIndex i).val:ℝ)≤30 by exact_mod_cast (walkIndex i).isLt.le)
        (by norm_num)) eta_pos.le)
  have hsum : ∑ i : Pt, err i = -(30:ℂ)*T := by
    simp [err,sum_sub_distrib,←mul_sum,hc,ref_center]
  have hT : ‖T‖≤B := by
    have hs := norm_sum_le (Finset.univ : Finset Pt) err
    have hh := sum_le_sum (fun i (_ : i∈(Finset.univ : Finset Pt))=>hB i)
    rw [hsum,norm_mul,norm_neg] at hs
    norm_num at hs hh
    linarith
  refine ⟨r,hr,fun i=>?_⟩
  have heq : y i-r*ref i = err i+T := by dsimp [err]; ring
  rw [heq]
  have hx := (norm_add_le (err i) T).trans (add_le_add (hB i) hT)
  norm_num [B,eta,delta] at hx ⊢
  linarith

#print axioms all_direction_errors
#print axioms centered_rigidity
end
end Flock
