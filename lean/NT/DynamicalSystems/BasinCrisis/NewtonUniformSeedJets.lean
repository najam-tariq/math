import NT.DynamicalSystems.BasinCrisis.NewtonHessianOperatorBounds

namespace BasinCrisis

open Set Metric Function
open scoped Topology
noncomputable section

/-- Compactness in both phase and the offset parameter gives a
single bound. Here periodicity is only needed on the wider strip. -/
theorem periodic_parameter_substrip_norm_bound {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] {W a : ℝ} (ha : a < W) {D : Set P} (hD : IsCompact D)
    {f : ℂ × P → E} (hf : ContinuousOn f (fourierStrip W ×ˢ D))
    (hp : ∀ z ∈ fourierStrip W, ∀ p ∈ D, f (z+1,p) = f (z,p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |z.im| ≤ a → ∀ p ∈ D, ‖f (z,p)‖ ≤ C := by
  classical
  let Q : Set ℂ := closedBall 0 (1+a) ∩ {z | |z.im| ≤ a}
  have hQ : IsCompact Q :=
    (isCompact_closedBall (0:ℂ) (1+a)).inter_right (isClosed_le Complex.continuous_im.abs continuous_const)
  have hQW : Q ⊆ fourierStrip W := fun _ hz => hz.2.trans_lt ha
  obtain ⟨C,hC⟩ := (hQ.prod hD).exists_bound_of_continuousOn
    (hf.mono (fun _ hz => ⟨hQW hz.1,hz.2⟩))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz p hpd
  let g := fun w : ℂ => if w ∈ fourierStrip W then f (w,p) else 0
  have hper : Periodic g 1 := by
    intro w
    by_cases hw : w ∈ fourierStrip W
    · have hw' : w+1 ∈ fourierStrip W := by simpa using strip_real_add_mem hw 1
      simp only [g,if_pos hw,if_pos hw']
      exact hp w hw p hpd
    · have hw' : w+1 ∉ fourierStrip W := by simpa [fourierStrip] using hw
      simp only [g,if_neg hw,if_neg hw']
  let j : ℤ := ⌊z.re⌋
  let w := z-(j:ℂ)
  have hwim : w.im = z.im := by simp [w]
  have hwre : w.re = z.re-(j:ℝ) := by simp [w]
  have hw : w ∈ Q := by
    constructor
    · have h₁ : 0 ≤ w.re := by rw [hwre]; exact sub_nonneg.mpr (Int.floor_le _)
      have h₂ : w.re ≤ 1 := by
        rw [hwre]
        exact (sub_le_iff_le_add).2 (by simpa only [add_comm] using (Int.lt_floor_add_one z.re).le)
      rw [mem_closedBall,dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im w).trans
        (add_le_add (by rw [abs_of_nonneg h₁]; exact h₂) (by rwa [hwim]))
    · change |w.im| ≤ a
      rwa [hwim]
  have he := hper.sub_zsmul_eq (x:=z) j
  have he' : g w = g z := by simpa only [zsmul_one] using he
  have hzW : z ∈ fourierStrip W := hz.trans_lt ha
  have hEq : f (w,p) = f (z,p) := by simpa only [g,if_pos (hQW hw),if_pos hzW] using he'
  rw [← hEq]
  exact (hC (w,p) ⟨hw,hpd⟩).trans (le_max_left _ _)

private theorem newtonSeedInput_deck (α : ℝ) (z : ℂ) :
    newtonSeedInput α (z+1) = newtonSeedInput α z+newtonAmbientDeck := by
  simp [newtonSeedInput,newtonReferenceCircle,newtonAmbientDeck,newtonTangentUnit,Prod.mk_add_mk]

/-- Uniform First, second and third component jet bounds on a
family of fixed seed balls, on a strictly interior strip. -/
structure NewtonUniformSeedJets (A : NewtonDeckAmbient) (a α r C : ℝ) : Prop where
  radius : 0 ≤ r
  bound_nonneg : 0 ≤ C
  tube : ∀ z, |z.im| ≤ a → closedBall (newtonSeedInput α z) r ⊆ A.tube
  first : ∀ z, |z.im| ≤ a → ∀ p ∈ closedBall (newtonSeedInput α z) r, ‖A.first p‖ ≤ C
  second : ∀ z, |z.im| ≤ a → ∀ p ∈ closedBall (newtonSeedInput α z) r, ‖A.second p‖ ≤ C
  entries : ∀ z, |z.im| ≤ a → ∀ p ∈ closedBall (newtonSeedInput α z) r, ∀ i j,
    ‖fderiv ℂ (A.hessianEntry (newtonAmbientBasis i) (newtonAmbientBasis j)) p‖ ≤ C

private theorem uniform_seed_field {E : Type*} [NormedAddCommGroup E]
    (A : NewtonDeckAmbient) {W a α r : ℝ} (ha : a < W)
    (hBall : ∀ z ∈ fourierStrip W, closedBall (newtonSeedInput α z) r ⊆ A.tube)
    {f : NewtonParameterizedState → E} (hcont : ContinuousOn f A.tube)
    (hdeck : ∀ p ∈ A.tube, f (p+newtonAmbientDeck) = f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |z.im| ≤ a → ∀ p ∈ closedBall (newtonSeedInput α z) r, ‖f p‖ ≤ C := by
  let a₀ (p : ℂ×NewtonParameterizedState) := newtonSeedInput α p.1+p.2
  have hmap : MapsTo a₀ (fourierStrip W ×ˢ closedBall 0 r) A.tube := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    apply hBall z hz
    change dist (newtonSeedInput α z+w) (newtonSeedInput α z) ≤ r
    rw [dist_eq_norm,add_sub_cancel_left]
    simpa only [mem_closedBall,dist_zero_right] using hw
  have hca : Continuous a₀ := by
    unfold a₀ newtonSeedInput newtonReferenceCircle
    fun_prop
  obtain ⟨C,hC,hB⟩ := periodic_parameter_substrip_norm_bound ha (isCompact_closedBall (0:NewtonParameterizedState) r)
    (hcont.comp hca.continuousOn hmap) (fun z hz w hw => by
      change f (newtonSeedInput α (z+1)+w) = f (newtonSeedInput α z+w)
      rw [newtonSeedInput_deck,add_right_comm]
      exact hdeck _ (hmap (show (z,w) ∈ fourierStrip W ×ˢ closedBall (0:NewtonParameterizedState) r from ⟨hz,hw⟩)))
  refine ⟨C,hC,?_⟩
  intro z hz p hp
  have hw : p-newtonSeedInput α z ∈ closedBall (0:NewtonParameterizedState) r := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact hp
  have h := hB z hz _ hw
  change ‖f (newtonSeedInput α z+(p-newtonSeedInput α z))‖ ≤ C at h
  simpa only [add_sub_cancel] using h

/-- All active strips below the chosen inner width share a single
jet bound. Compactness is used on a phase rectangle times the closed
offset ball, while deck periodicity removes the rectangle constraint. -/
theorem NewtonDeckAmbient.uniform_seed_jets (A : NewtonDeckAmbient) {W a α r : ℝ}
    (ha : a < W) (hr : 0 ≤ r)
    (hBall : ∀ z ∈ fourierStrip W, closedBall (newtonSeedInput α z) r ⊆ A.tube) :
    ∃ C : ℝ, NewtonUniformSeedJets A a α r C := by
  let f (p : NewtonParameterizedState) (ij : Fin 5 × Fin 5) :=
    fderiv ℂ (A.hessianEntry (newtonAmbientBasis ij.1) (newtonAmbientBasis ij.2)) p
  have hf : ContinuousOn f A.tube := continuousOn_pi.2 fun ij =>
    ((A.hessianEntry_analytic _ _).fderiv).continuousOn
  have hfd (p : NewtonParameterizedState) (hp : p ∈ A.tube) : f (p+newtonAmbientDeck) = f p := by
    funext ij
    exact A.hessianEntry_fderiv_deck _ _ hp
  obtain ⟨C₁,h₁,hD⟩ := uniform_seed_field A ha hBall A.first_analytic.continuousOn
    (fun _ hp => A.first_deck hp)
  obtain ⟨C₂,h₂,hJ⟩ := uniform_seed_field A ha hBall A.second_analytic.continuousOn
    (fun _ hp => A.second_deck hp)
  obtain ⟨C₃,h₃,hF⟩ := uniform_seed_field A ha hBall hf hfd
  let C := max C₁ (max C₂ C₃)
  exact ⟨C,hr,h₁.trans (le_max_left _ _),
    fun z hz => hBall z (hz.trans_lt ha),
    fun z hz p hp => (hD z hz p hp).trans (le_max_left _ _),
    fun z hz p hp => (hJ z hz p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun z hz p hp i j => (norm_le_pi_norm (f p) (i,j)).trans
      ((hF z hz p hp).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

namespace NewtonUniformSeedJets

variable {A : NewtonDeckAmbient} {a α r C d : ℝ}

theorem moving_ball_subset_seed {z : ℂ} {x : NewtonParameterizedState}
    (hx : dist x (newtonSeedInput α z) ≤ d) :
    closedBall x (r-d) ⊆ closedBall (newtonSeedInput α z) r :=
  closedBall_subset_closedBall' (by linarith)

theorem moving_hessian_lipschitz (B : NewtonUniformSeedJets A a α r C) {z : ℂ}
    (hz : |z.im| ≤ a) {x y : NewtonParameterizedState} (hx : dist x (newtonSeedInput α z) ≤ d)
    (hd : d ≤ r) (hy : y ∈ closedBall x (r-d)) :
    ‖A.second y-A.second x‖ ≤ (25*C)*‖y-x‖ :=
  A.hessian_variation_on_ball (B.tube z hz) B.bound_nonneg (B.entries z hz) (hx.trans hd)
    (moving_ball_subset_seed hx hy)

end NewtonUniformSeedJets

#print axioms periodic_parameter_substrip_norm_bound
#print axioms NewtonDeckAmbient.uniform_seed_jets
#print axioms NewtonUniformSeedJets.moving_hessian_lipschitz

end
end BasinCrisis
