import NT.DynamicalSystems.BasinCrisis.StableSecantIntersection

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

theorem length_le_inverse_lipschitz_image (t : Set ℝ) (f : ℝ→ℝ) {c : ℝ} (hc : 0≤c)
    (h : ∀ x∈t, ∀ y∈t, dist x y≤c*dist (f x) (f y)) :
    (volume : Measure ℝ) t≤ENNReal.ofReal c*volume (f '' t) := by
  have hIn : InjOn f t := by
    intro x hx y hy he
    have hh := h x hx y hy
    rw [he,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  let g := invFunOn f t
  have hg : LeftInvOn g f t := hIn.leftInvOn_invFunOn
  have hImage : g '' (f '' t)=t := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rw [hg hy]; exact hy
    · intro hx
      exact ⟨f x,mem_image_of_mem f hx,hg hx⟩
  have hLip : LipschitzOnWith (Real.toNNReal c) g (f '' t) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg hx,hg hy,Real.coe_toNNReal _ hc]
    exact h x hx y hy
  have hMeasure := hLip.hausdorffMeasure_image_le (d:=1) zero_le_one
  simpa only [hausdorffMeasure_real,hImage,ENNReal.rpow_one,ENNReal.ofReal_eq_coe_nnreal] using hMeasure

private theorem measurableSet_cone_graph_hit
    {l u : ℝ} (v : ℝ→CenterVector) (hv : ContinuousOn v (Icc l u))
    {E : Set LiftState} (hE : MeasurableSet E) :
    MeasurableSet {x∈Icc l u | (x,v x)∈E} := by
  let S := Icc l u
  let f (x : S) : LiftState := (x.val,v x.val)
  have hf : Continuous f :=
    continuous_subtype_val.prodMk (continuousOn_iff_continuous_restrict.mp hv)
  have h := (MeasurableEmbedding.subtype_coe (measurableSet_Icc (a:=l) (b:=u))).measurableSet_image'
    (hE.preimage hf.measurable)
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx,hE⟩
    exact ⟨⟨x,hx⟩,hE,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩

set_option maxHeartbeats 1300000 in
/-- Given a compact stable plaque piece with a tracking tube, every
sufficiently close cone plaque has a uniform lower length of basin
points. The comparison constant does not depend on the target graph. -/
theorem tracked_stable_piece_transports_to_cone
    {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L) {S : Set LiftState} (hS : Convex ℝ S)
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L S Λ A B H)
    (hRoom : 2*(A+B)≤Λ) (hExpand : 1<Λ-A)
    {M : ℝ} (hM : 1≤M) (hDer : ∀ q∈S, ‖fderiv ℝ L q‖≤M)
    {W kappa R b a : ℝ} (hW : 0<W) (hκ : 0<kappa) (hb : 1≤b) (ha : 0<a)
    (hRad : b*(2*a)≤R) (hWidthRoom : 16*b*a≤W)
    (t : Set ℝ) (v : ℝ→CenterVector) (E : Set LiftState) (hE : MeasurableSet E)
    (hSlope : ∀ x∈t, ∀ y∈t, x<y → ‖v y-v x‖≤y-x)
    (hWidth : ∀ x∈t, ∀ y∈t, x<y → y-x≤W)
    (hStable : ∀ x∈t, HasLiftedStableGraphAt L (x,v x) kappa R b E)
    (hTube : ∀ x∈t, ∀ n y, ‖y-(L^[n]) (x,v x)‖≤4*b*a → y∈S) :
    ∃ c : ℝ, 1≤c ∧ ∀ (l u : ℝ) (z : ℝ→CenterVector),
      LipschitzOnWith 1 z (Icc l u) →
      (∀ x∈t, Icc (x-a) (x+a)⊆Icc l u) →
      (∀ x∈t, ‖z x-v x‖≤a/2) →
      ∃ U : Set ℝ, MeasurableSet U ∧ U⊆Icc l u ∧
        (∀ x∈U, (x,z x)∈E) ∧
        (volume : Measure ℝ) t≤ENNReal.ofReal c*volume U := by
  let C := 4*b*a
  let theta := exp (-kappa)
  have hC : 0≤C := by dsimp [C]; positivity
  have hCW : 4*C≤W := by dsimp [C]; linarith only [hWidthRoom]
  have hθ : 0≤theta := (exp_pos _).le
  have hθ' : theta<1 := exp_lt_one_iff.mpr (neg_neg_of_pos hκ)
  obtain ⟨c,hc,hSec⟩ := tracked_cone_secant_length hL hS D hRoom hM hDer hW hC hCW hθ hθ'
  refine ⟨c,hc,fun l u z hZ hCrop hNear => ?_⟩
  let U : Set ℝ := {x∈Icc l u | (x,z x)∈E}
  have hU : MeasurableSet U := measurableSet_cone_graph_hit z hZ.continuousOn hE
  have hMatch (x : ℝ) (hx : x∈t) :
      ∃ y∈U, ∀ n, ‖(L^[n]) (y,z y)-(L^[n]) (x,v x)‖≤C*theta^n := by
    obtain ⟨y,hy,hE',hT⟩ := (hStable x hx).intersects_nearby_cone hL hS D hRoom hExpand hκ hb ha hRad
      (hTube x hx) z (hZ.mono (hCrop x hx)) (hNear x hx)
    refine ⟨y,⟨hCrop x hx (Ioo_subset_Icc_self hy),hE'⟩,fun n => ?_⟩
    have he : exp (-kappa*(n:ℝ))=theta^n := by dsimp [theta]; rw [←exp_nat_mul,mul_comm]
    rw [←he]
    exact hT n
  classical
  let f (x : ℝ) : ℝ := if hx : x∈t then Classical.choose (hMatch x hx) else 0
  have hf (x : ℝ) (hx : x∈t) :
      f x∈U ∧ ∀ n, ‖(L^[n]) (f x,z (f x))-(L^[n]) (x,v x)‖≤C*theta^n := by
    simpa only [f,dif_pos hx] using Classical.choose_spec (hMatch x hx)
  have hBase (x : ℝ) (hx : x∈t) (n : ℕ) : (L^[n]) (x,v x)∈S :=
    hTube x hx n _ (by simpa only [sub_self,norm_zero] using hC)
  have hMoved (x : ℝ) (hx : x∈t) (n : ℕ) : (L^[n]) (f x,z (f x))∈S :=
    hTube x hx n _ (((hf x hx).2 n).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hθ hθ'.le) hC))
  have hOrd (x : ℝ) (hx : x∈t) (y : ℝ) (hy : y∈t) (hxy : x<y) :
      dist x y≤c*dist (f x) (f y) := by
    have hSlo := hZ.dist_le_mul (f y) (hf y hy).1.1 (f x) (hf x hx).1.1
    rw [dist_eq_norm,Real.dist_eq,NNReal.coe_one,one_mul] at hSlo
    obtain ⟨hPos,hLow,_⟩ := hSec (x,v x) (y,v y) (f x,z (f x)) (f y,z (f y))
      (hBase x hx) (hBase y hy) (hMoved x hx) (hMoved y hy) (sub_pos.mpr hxy)
      (hWidth x hx y hy hxy) (hSlope x hx y hy hxy) hSlo
      (fun n => by rw [norm_sub_rev]; exact (hf x hx).2 n)
      (fun n => by rw [norm_sub_rev]; exact (hf y hy).2 n)
    rw [dist_comm x y,dist_comm (f x) (f y),Real.dist_eq,Real.dist_eq,
      abs_of_pos (sub_pos.mpr hxy),abs_of_pos hPos]
    exact hLow
  have hLip (x : ℝ) (hx : x∈t) (y : ℝ) (hy : y∈t) : dist x y≤c*dist (f x) (f y) := by
    rcases lt_trichotomy x y with h|rfl|h
    · exact hOrd x hx y hy h
    · simp
    · rw [dist_comm x y,dist_comm (f x) (f y)]
      exact hOrd y hy x hx h
  refine ⟨U,hU,fun _ hx => hx.1,fun _ hx => hx.2,?_⟩
  have hIncl : f '' t⊆U := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hf x hx).1
  exact (length_le_inverse_lipschitz_image t f (zero_le_one.trans hc) hLip).trans
    (mul_le_mul_right (measure_mono hIncl) _)

#print axioms length_le_inverse_lipschitz_image
#print axioms tracked_stable_piece_transports_to_cone

end
end BasinCrisis
