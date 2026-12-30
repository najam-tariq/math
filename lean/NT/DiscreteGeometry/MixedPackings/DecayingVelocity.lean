import NT.DiscreteGeometry.MixedPackings.HalfSpaceRelaxation

open Set Filter Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology
namespace TSStack
noncomputable section

/-- A monotone axial displacement with zero limit in both directions of
a complete contact line is zero everywhere on that line. -/
theorem monotone_zero_of_cofinite {f : ℤ → ℝ}
    (hf : Monotone f) (h0 : Tendsto f cofinite (𝓝 0)) (i : ℤ) : f i=0 := by
  apply le_antisymm
  · exact ge_of_tendsto (h0.mono_left atTop_le_cofinite)
      ((eventually_ge_atTop i).mono fun _ hj => hf hj)
  · exact le_of_tendsto (h0.mono_left atBot_le_cofinite)
      ((eventually_le_atBot i).mono fun _ hj => hf hj)

namespace Stacking

theorem cofinite_velocity_horizontal_test (S : Stacking) (v : Index→Point)
    (hv : Tendsto v cofinite (𝓝 0)) (hF : S.ContactFeasible v)
    (p : Index) {w : Z3} (hw : w∈horizontalRoots) :
    dot3 (asReal w) (v p).1=0 := by
  let P := lineSite p.1 p.2 w (horizontalRoots_D3 hw)
  let f (k : ℤ) := dot3 (asReal w) (v (P k)).1
  have hm : Monotone f := by
    apply monotone_int_of_le_succ
    intro k
    have hh := hF _ _ (S.root_line_contact p.1 p.2 hw k)
    rw [S.root_line_displacement] at hh
    change 0≤dot3 (asReal w) ((v (P (k+1))).1-(v (P k)).1) + 0 * _ at hh
    rw [zero_mul,add_zero,dot3_sub_right] at hh
    exact sub_nonneg.mp hh
  have hn : w≠0 := by
    have h := (horizontalRoots_exact w).mp hw
    intro hz
    rw [hz] at h
    norm_num [sqz] at h
  have hP : Tendsto P cofinite cofinite :=
    (lineSite_injective p.1 p.2 w (horizontalRoots_D3 hw) hn).tendsto_cofinite
  have hc : Continuous (fun x : Point => dot3 (asReal w) x.1) := by
    unfold dot3
    exact continuous_finset_sum _ (fun j _ => continuous_const.mul
      ((continuous_apply j).comp continuous_fst))
  have ht := hc.continuousAt.tendsto.comp (hv.comp hP)
  rw [show dot3 (asReal w) (0:Point).1=0 from dot3_zero_right _] at ht
  have hzero := monotone_zero_of_cofinite hm ht 0
  have hline : P 0=p := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change p.2.1+0 • w=p.2.1
    simp
  exact hline ▸ hzero

theorem cofinite_velocity_horizontal (S : Stacking) (v : Index→Point)
    (hv : Tendsto v cofinite (𝓝 0)) (hF : S.ContactFeasible v) (p : Index) :
    (v p).1=0 := by
  have h₁ := S.cofinite_velocity_horizontal_test v hv hF p
    (w := ![1,1,0]) (by simp [horizontalRoots])
  have h₂ := S.cofinite_velocity_horizontal_test v hv hF p
    (w := ![1,0,1]) (by simp [horizontalRoots])
  have h₃ := S.cofinite_velocity_horizontal_test v hv hF p
    (w := ![0,1,1]) (by simp [horizontalRoots])
  simp only [dot3_vec,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,zero_add] at h₁ h₂ h₃
  funext i
  fin_cases i
  · change (v p).1 0=0; linarith only [h₁,h₂,h₃]
  · change (v p).1 1=0; linarith only [h₁,h₂,h₃]
  · change (v p).1 2=0; linarith only [h₁,h₂,h₃]

/-- All decaying internal velocities satisfying the actual infinitesimal
contact inequalities vanish, without a finite support premise. -/
theorem cofinite_velocity_rigid (S : Stacking) (v : Index→Point)
    (hv : Tendsto v cofinite (𝓝 0)) (hF : S.ContactFeasible v) : v=0 := by
  funext p
  apply Prod.ext (S.cofinite_velocity_horizontal v hv hF p) _
  let f (i : ℤ) := (v (i,p.2)).2
  have hm : Monotone f := by
    apply monotone_int_of_le_succ
    intro i
    have h := hF _ _ (S.same_label_contact i p.2)
    change 0≤dot3 _ ((v (i+1,p.2)).1-(v (i,p.2)).1) +
      (S.vertical (i+1)-S.vertical i)*(f (i+1)-f i) at h
    rw [S.cofinite_velocity_horizontal v hv hF (i+1,p.2),
      S.cofinite_velocity_horizontal v hv hF (i,p.2),
      sub_self,dot3_zero_right,zero_add,S.vertical_succ,add_sub_cancel_left] at h
    have hg : 0<(S.mark i).height := zero_lt_one.trans_le (S.mark i).height_bounds.1
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hg).mp h)
  have hi : Function.Injective (fun i : ℤ => (i,p.2)) := fun _ _ h => congrArg Prod.fst h
  have ht := continuous_snd.continuousAt.tendsto.comp (hv.comp hi.tendsto_cofinite)
  exact monotone_zero_of_cofinite hm ht p.1

/-- A genuinely nonlinear finite-amplitude result for vertical-only
relaxation: smallness prevents reversal on each same-site vertical
contact chain, so its vertical displacement is nondecreasing. -/
theorem pure_vertical_rigid_of_cofinite (S : Stacking) (f : LayerIndex→ℝ)
    (hf : Tendsto f cofinite (𝓝 0)) (hs : ∀ p, |f p|≤1/2)
    (hF : S.affinePackingFeasible 1 (fun p => (0,f p))) : f=0 := by
  funext p
  let V (i : ℤ) : LayerIndex := (p.1,i)
  let a (i : ℤ) := f (V i)
  have hI : Function.Injective V := fun _ _ h => congrArg Prod.snd h
  have hm : Monotone a := by
    apply monotone_int_of_le_succ
    intro i
    have hi : V i≠V (i+1) := fun h => by have h' := hI h; omega
    have hcontact : distSq (S.basisCenter (V i)) (S.basisCenter (V (i+1)))=2 :=
      S.same_label_contact i (siteBasisEquiv p.1)
    have hheight : S.vertical (i+1)-S.vertical i=(S.mark i).height := by
      rw [S.vertical_succ,add_sub_cancel_left]
    have h := hF _ _ hi
    rw [← hcontact] at h
    simp only [affineCenter,linear4_one,distSq,Prod.fst_add,Prod.snd_add,add_zero] at h
    change _+(S.vertical (i+1)-S.vertical i)^2 ≤
      _+((S.vertical (i+1)+a (i+1))-(S.vertical i+a i))^2 at h
    rw [show S.vertical (i+1)+a (i+1)-(S.vertical i+a i)=
      (S.vertical (i+1)-S.vertical i)+(a (i+1)-a i) by ring,hheight] at h
    have hs₀ := (abs_le.mp (hs (V i))).2
    have hs₁ := (abs_le.mp (hs (V (i+1)))).1
    have hh := (S.mark i).height_bounds.1
    have hb : 0≤(S.mark i).height+(a (i+1)-a i) := by linarith only [hs₀,hs₁,hh]
    have hz : (S.mark i).height^2 ≤ ((S.mark i).height+(a (i+1)-a i))^2 := by
      linarith only [h]
    have hlin := (pow_le_pow_iff_left₀ (by linarith : 0≤(S.mark i).height) hb
      (by decide : 2≠0)).mp hz
    linarith only [hlin]
  exact monotone_zero_of_cofinite hm (hf.comp hI.tendsto_cofinite) p.2

/-- A nearby affine strain with co-moving vertical, spatially decaying
relaxation has no such relaxation. The affine part is a single isometry. -/
theorem affine_pure_vertical_rigid_of_cofinite (S : Stacking) {k : ℤ}
    (hk : S.mark k=Gap.ortho) :
    ∃ η>0, ∀ (F : Mat4) (f : LayerIndex→ℝ), ‖F-1‖<η → |F.det|≤1 →
      Tendsto f cofinite (𝓝 0) → (∀ p, |f p|≤1/2) →
      S.affinePackingFeasible F (fun p => linear4 F (0,f p)) → Fᵀ*F=1 ∧ f=0 := by
  obtain ⟨η,hη,hiso⟩ := S.affine_isometry_of_vanishing hk
  refine ⟨η,hη,?_⟩
  intro F f hF hd hf hs hpack
  have hc : Continuous (fun a : ℝ => linear4 F (0,a)) :=
    linear4_joint_continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hu := hc.continuousAt.tendsto.comp hf
  change Tendsto _ _ (𝓝 (linear4 F (0:Point))) at hu
  rw [linear4_zero_point] at hu
  have horth := hiso F _ hF hd hu hpack
  refine ⟨horth,S.pure_vertical_rigid_of_cofinite f hf hs ?_⟩
  have hdist (a b : Point) : distSq (linear4 F a) (linear4 F b)=distSq a b := by
    rw [distSq_as_difference,← linear4_sub_point,distSq_zero_linear4_orthogonal horth,
      ← distSq_as_difference]
  have he (p : LayerIndex) : S.affineCenter F (fun q => linear4 F (0,f q)) p =
      linear4 F (S.affineCenter 1 (fun q => (0,f q)) p) := by
    simp [affineCenter,linear4_one,linear4_add_point]
  intro p q hpq
  simpa only [he,hdist] using hpack p q hpq

end Stacking

#print axioms Stacking.cofinite_velocity_rigid
#print axioms Stacking.pure_vertical_rigid_of_cofinite
#print axioms Stacking.affine_pure_vertical_rigid_of_cofinite

end
end TSStack
