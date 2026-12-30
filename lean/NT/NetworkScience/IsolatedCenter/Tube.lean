import NT.NetworkScience.IsolatedCenter.Rigidity
import Mathlib.Topology.Order.Compact

namespace Flock

open Set Metric Finset

noncomputable section

def Rot (r : ℂ) (i : Pt) : ℂ := r*ref i

def ClosedTube (y : Shape) : Prop :=
  (∑ i, y i)=0 ∧ ∃ r : ℂ, ‖r‖=1 ∧ ∀ i, ‖y i-Rot r i‖≤delta

def Inner (y : Shape) : Prop :=
  ∃ r : ℂ, ‖r‖=1 ∧ ∀ i, ‖y i-Rot r i‖<delta

theorem closedTube_compact : IsCompact {y : Shape | ClosedTube y} := by
  let s := sphere (0:ℂ) 1 ×ˢ closedBall (0:Shape) delta
  let f : ℂ×Shape → Shape := fun x i=>Rot x.1 i+x.2 i
  have hc : IsCompact s := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have hf : Continuous f := continuous_pi (fun i=>by
    unfold f Rot
    fun_prop)
  have hs : IsClosed {y : Shape | ∑ i : Pt, y i=0} :=
    isClosed_eq (continuous_finset_sum _ (fun i _=>continuous_apply i)) continuous_const
  have he : {y : Shape | ClosedTube y} = (f '' s) ∩ {y : Shape | ∑ i : Pt, y i=0} := by
    ext y
    constructor
    · rintro ⟨hy,r,hr,hclose⟩
      refine ⟨⟨(r,y-Rot r),⟨by simpa [mem_sphere,dist_zero_right] using hr,?_⟩,?_⟩,hy⟩
      · rw [mem_closedBall,dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg delta_pos.le).mpr hclose
      · funext i
        change Rot r i+(y i-Rot r i)=y i
        ring
    · rintro ⟨⟨⟨r,e⟩,⟨hr,he⟩,rfl⟩,hs'⟩
      refine ⟨hs',r,by simpa [mem_sphere,dist_zero_right] using hr,?_⟩
      have hb : ‖e‖≤delta := by simpa [mem_closedBall,dist_zero_right] using he
      intro i
      change ‖Rot r i+e i-Rot r i‖≤delta
      ring_nf
      exact (pi_norm_le_iff_of_nonneg delta_pos.le).mp hb i
  rw [he]
  exact (hc.image hf).inter_right hs

theorem ref_closedTube : ClosedTube ref := by
  exact ⟨ref_center,1,by norm_num, fun i=>by simpa [Rot] using delta_pos.le⟩

theorem inner_open : IsOpen {y : Shape | Inner y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨r,hr,hy⟩ := (show Inner y from hy)
  have h : y∈ball (Rot r) delta := by
    rw [mem_ball,dist_eq_norm]
    exact (pi_norm_lt_iff delta_pos).mpr hy
  apply Filter.mem_of_superset (isOpen_ball.mem_nhds h)
  intro z hz
  have hb : ‖z-Rot r‖<delta := by simpa [mem_ball,dist_eq_norm] using hz
  exact ⟨r,hr,(pi_norm_lt_iff delta_pos).mp hb⟩

def J {ι : Type*} [Fintype ι] (q : ι→ℂ) : ℝ :=
  (∑ i, ‖q i‖^2)/2

theorem J_cont {ι : Type*} [Fintype ι] : Continuous (fun q : ι→ℂ => J q) := by
  unfold J
  fun_prop

theorem J_nonneg {ι : Type*} [Fintype ι] (q : ι→ℂ) : 0≤J q :=
  div_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) (by norm_num)

theorem J_ref : J ref ≤ 135 := by
  unfold J
  have h : (∑ i : Pt, ‖ref i‖^2) ≤ ∑ _ : Pt, (9:ℝ) := by
    gcongr with i
    have hb := (sq_le_sq₀ (norm_nonneg _) (show (0:ℝ)≤3 by norm_num)).mpr (ref_radius i).2
    norm_num at hb
    exact hb
  norm_num at h
  linarith

def activeTerm (y : Shape) (i j : Pt) : ℝ :=
  if qdiff i j=1 then pair ‖side y i j‖ else 0

def W (y : Shape) : ℝ := (∑ i, ∑ j, activeTerm y i j)/2

def shapeEnergy (lam : ℝ) (y : Shape) : ℝ := W y+lam*J y

theorem activeTerm_nonneg (y : Shape) (i j : Pt) : 0 ≤ activeTerm y i j := by
  unfold activeTerm
  split
  · exact pair_nonneg _
  · exact le_rfl

theorem shapeEnergy_cont (lam : ℝ) : Continuous (shapeEnergy lam) := by
  unfold shapeEnergy
  refine Continuous.add ?_ (continuous_const.mul J_cont)
  unfold W
  refine Continuous.div_const (continuous_finset_sum _ (fun i _=> continuous_finset_sum _
    (fun j _=>?_))) _
  unfold activeTerm
  split
  · apply pair_cont.comp
    unfold side
    fun_prop
  · exact continuous_const

theorem ref_W : W ref = 0 := by
  have h (i j : Pt) : activeTerm ref i j=0 := by
    unfold activeTerm
    split
    · rw [show ‖side ref i j‖=1 from ref_unit ‹_›,pair_one]
    · rfl
  simp [W,h]

theorem active_len_bounds {y : Shape} (hy : ClosedTube y) {i j : Pt}
    (h : qdiff i j=1) : |‖side y i j‖-1| ≤ 2*delta := by
  obtain ⟨_,r,hr,hclose⟩ := hy
  have ha := side_close_reference hclose i j
  have hh : ‖r*side ref i j‖=1 := by rw [norm_mul,hr,one_mul,show ‖side ref i j‖=1 from ref_unit h]
  have hB := abs_norm_sub_norm_le (side y i j) (r*side ref i j)
  rw [hh] at hB
  exact hB.trans ha

theorem cutoff_gaps {y : Shape} (hy : ClosedTube y) :
    (∀ i, cutoff + 1/10 < ‖y i‖) ∧
    (∀ i j, i ≠ j → qdiff i j ≠ 1 → cutoff < ‖side y i j‖) ∧
    ∀ i j, qdiff i j=1 → ‖side y i j‖ < cutoff := by
  obtain ⟨hc,r,hr,hclose⟩ := hy
  have hrad : (3:ℝ)/2 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨?_,?_,?_⟩
  · intro i
    have hI := (abs_norm_sub_norm_le (y i) (r*ref i)).trans (hclose i)
    rw [norm_mul,hr,one_mul] at hI
    have h := (abs_le.mp hI).1
    have hR := (ref_radius i).1
    norm_num [cutoff,delta] at h ⊢
    linarith
  · intro i j hij hq
    have h' := (ref_separation hij).resolve_left (fun he=>hq (by
      have hs := ref_gap_sq i j
      rw [norm_sub_rev,he,one_pow] at hs
      exact_mod_cast hs.symm))
    have hB := (abs_norm_sub_norm_le (side y i j) (r*side ref i j)).trans
      (side_close_reference hclose i j)
    rw [norm_mul,hr,one_mul] at hB
    have hd := (abs_le.mp hB).1
    change Real.sqrt 3 ≤ ‖side ref i j‖ at h'
    norm_num [delta,cutoff] at hd ⊢
    linarith
  · intro i j hij
    have h := (abs_le.mp (active_len_bounds ⟨hc,r,hr,hclose⟩ hij)).2
    norm_num [delta,cutoff] at h ⊢
    linarith

theorem boundary_W {y : Shape} (hy : ClosedTube y) (hnot : ¬ Inner y) :
    barrier/2 < W y := by
  classical
  obtain ⟨i,j,hq,herr⟩ : ∃ i j : Pt, qdiff i j=1 ∧ eta < |‖side y i j‖-1| := by
    by_contra! hn
    obtain ⟨hc,r,hr,hcl⟩ := hy
    refine hnot (centered_rigidity hc hr hcl (fun i j hij=>hn i j ?_))
    have hs := ref_gap_sq i j
    rw [norm_sub_rev] at hs
    change ‖ref j-ref i‖=1 at hij
    rw [hij,one_pow] at hs
    exact_mod_cast hs.symm
  have hl := abs_le.mp (active_len_bounds hy hq)
  have hlo : 1-2*delta ≤ ‖side y i j‖ := by linarith [hl.1]
  have hup : ‖side y i j‖ ≤ 1+2*delta := by linarith [hl.2]
  have hpair := pair_close_lower hlo hup
  have hsq := (sq_lt_sq₀ eta_pos.le (abs_nonneg _)).mpr herr
  rw [sq_abs] at hsq
  have hsum₁ : activeTerm y i j ≤ ∑ k : Pt, activeTerm y i k :=
    single_le_sum (f:=fun k=>activeTerm y i k) (fun k _=>activeTerm_nonneg y i k) (mem_univ _)
  have hsum₂ : (∑ k : Pt, activeTerm y i k) ≤ ∑ a : Pt, ∑ k : Pt, activeTerm y a k :=
    single_le_sum (f:=fun a=>∑ k : Pt, activeTerm y a k)
      (fun a _=>sum_nonneg (fun k _=>activeTerm_nonneg y a k)) (mem_univ _)
  unfold W barrier
  rw [show activeTerm y i j = pair ‖side y i j‖ from if_pos hq] at hsum₁
  exact (show eta^2/12/2 < (∑ a : Pt, ∑ k : Pt, activeTerm y a k)/2 by
    linarith only [hsq,hpair,hsum₁,hsum₂])

theorem shape_boundary {lam : ℝ} (hlam : 0 ≤ lam) {y : Shape} (hy : ClosedTube y) (hb : ¬ Inner y) :
    barrier/2 < shapeEnergy lam y := by
  have h := boundary_W hy hb
  unfold shapeEnergy
  linarith [mul_nonneg hlam (J_nonneg y)]

theorem ref_energy_lt {lam : ℝ} (hlam : lam ≤ feedback) :
    shapeEnergy lam ref < barrier/2 := by
  unfold shapeEnergy
  rw [ref_W,zero_add]
  have h := mul_le_mul_of_nonneg_right hlam (J_nonneg ref)
  have h' := mul_le_mul_of_nonneg_left J_ref feedback_pos.le
  unfold feedback at h h'
  linarith [barrier_pos]

theorem interior_minimum {lam : ℝ} (hlam : 0 ≤ lam) (hlam' : lam ≤ feedback) :
    ∃ y, ClosedTube y ∧ Inner y ∧ shapeEnergy lam y ≤ shapeEnergy lam ref ∧
      ∀ q, ClosedTube q → shapeEnergy lam y ≤ shapeEnergy lam q := by
  obtain ⟨y,hY,hmin⟩ := closedTube_compact.exists_isMinOn ⟨ref,ref_closedTube⟩
    (shapeEnergy_cont lam).continuousOn
  have hr := hmin ref_closedTube
  refine ⟨y,hY,?_,hr,fun q hq=>hmin hq⟩
  by_contra hn
  exact (not_lt_of_ge hr) ((ref_energy_lt hlam').trans (shape_boundary hlam hY hn))

#print axioms cutoff_gaps
#print axioms boundary_W
#print axioms interior_minimum
end
end Flock
