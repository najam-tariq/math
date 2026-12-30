import NT.DynamicalSystems.BasinCrisis.QuarterConeCrop
import NT.DynamicalSystems.BasinCrisis.UnstableArcProvenance

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology NNReal BasinCrisis

noncomputable section

theorem forwardLiftGraphPoint_center_secant
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F) {lo hi : ℝ}
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {p : LiftState} {r ρ : ℝ} (g : LocalLiftGraphSpace p r ρ)
    (hg : ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi) (n : ℕ) :
    ∀ x y : LocalGraphBase r,
      ‖(forwardLiftGraphPoint L p n (g,x)).2-(forwardLiftGraphPoint L p n (g,y)).2‖ ≤
        |(forwardLiftGraphPoint L p n (g,x)).1-(forwardLiftGraphPoint L p n (g,y)).1| := by
  let P (x : LocalGraphBase r) := liftGraphPoint p g x
  let V (x : LocalGraphBase r) := forwardLiftGraphPoint L p n (g,x)
  have hOrb (x : LocalGraphBase r) (k : ℕ) :
      (L^[k]) (P x)∈liftProjection ⁻¹' physicalWindow lo hi := by
    change liftProjection ((L^[k]) (P x))∈physicalWindow lo hi
    rw [hLift.iterate_right]
    exact (hIn.iterate k) (hg x)
  have hMono : StrictMono (fun x => (V x).1) :=
    forwardLiftGraphPoint_horizontal_strictMono hL hLift hIn D g hg n
  have hOrdered (x y : LocalGraphBase r) (hxy : x<y) : ‖(V y).2-(V x).2‖≤(V y).1-(V x).1 := by
    have hΔ : 0<y.val-x.val := sub_pos.mpr (show x.val<y.val from hxy)
    have hC := g.property.2 y x
    rw [dist_eq_norm,one_mul,show dist y x=|y.val-x.val| by rfl,abs_of_pos hΔ] at hC
    have hK : Convex ℝ (liftProjection ⁻¹' physicalWindow lo hi) := liftHeightBand_convex lo hi
    have hS := positive_orbit_secants hL hK D (P x) (P y) (hOrb x) (hOrb y)
      (by simpa only [P,liftGraphPoint,add_sub_add_left_eq_sub] using hΔ)
      (by simpa only [P,liftGraphPoint,add_sub_add_left_eq_sub] using hC) n
    exact hS.2
  intro x y
  rcases lt_trichotomy x y with h|rfl|h
  · change ‖(V x).2-(V y).2‖≤|(V x).1-(V y).1|
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hMono h).le),norm_sub_rev]
    exact hOrdered x y h
  · simp
  · change ‖(V x).2-(V y).2‖≤|(V x).1-(V y).1|
    rw [abs_of_nonneg (sub_nonneg.mpr (hMono h).le)]
    exact hOrdered y x h

set_option maxHeartbeats 1300000 in
/-- At a fixed forward age, a close local graph covers the interior of the
reference complete arc. Comparing at an exact horizontal coordinate costs
at most twice the lifted error; no derivatives of inverse charts are used. -/
theorem finite_forward_arc_continues_on_collar
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F) {lo hi : ℝ}
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {p : LiftState} {r ρ : ℝ} {g f : LocalLiftGraphSpace p r ρ}
    (hg : ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi)
    (hf : ∀ x, liftProjection (liftGraphPoint p f x)∈physicalWindow lo hi)
    (n : ℕ) (j : ℤ) (a : C(PlaqueInterval,LocalGraphBase r))
    (hArc : ∀ t : PlaqueInterval, (forwardLiftGraphPoint L p n (g,a t)).1=(j:ℝ)+t.val)
    {d ε : ℝ} (hd : 0<d) (hd' : d≤1-d) (hε : ε≤d)
    (hClose : ∀ t : LocalGraphBase r, dist (forwardLiftGraphPoint L p n (f,t))
      (forwardLiftGraphPoint L p n (g,t))≤ε) :
    ∃ z : ℝ→CenterVector, LipschitzOnWith 1 z (Icc d (1-d)) ∧
      (∀ x∈Icc d (1-d), ∃ y : LocalGraphBase r,
        forwardLiftGraphPoint L p n (f,y)=((j:ℝ)+x,z x)) ∧
      ∀ x : PlaqueInterval, x.val∈Icc d (1-d) →
        ‖z x.val-(forwardLiftGraphPoint L p n (g,a x)).2‖≤2*ε := by
  let I := LocalGraphBase r
  let f₀ (x : I) := forwardLiftGraphPoint L p n (f,x)
  let g₀ (x : I) := forwardLiftGraphPoint L p n (g,x)
  let h (x : I) := (f₀ x).1
  have hh : Continuous h := ((forwardLiftGraphPoint_continuous hL.continuous p n).comp
    (continuous_const.prodMk continuous_id)).fst
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let t₀ : PlaqueInterval := ⟨0,by norm_num⟩
  let t₁ : PlaqueInterval := ⟨1,by norm_num⟩
  have hX (x : I) : |(f₀ x).1-(g₀ x).1|≤ε := (norm_fst_le (f₀ x-g₀ x)).trans
    (by simpa only [dist_eq_norm] using hClose x)
  have hZ (x : I) : ‖(f₀ x).2-(g₀ x).2‖≤ε := (norm_snd_le (f₀ x-g₀ x)).trans
    (by simpa only [dist_eq_norm] using hClose x)
  have hLeft : h (a t₀)≤(j:ℝ)+d := by
    have hBound := (abs_le.mp (hX (a t₀))).2
    have he : (g₀ (a t₀)).1=(j:ℝ)+0 := hArc t₀
    change (f₀ (a t₀)).1≤(j:ℝ)+d
    linarith only [hBound,he,hε]
  have hRight : (j:ℝ)+(1-d)≤h (a t₁) := by
    have hBound := (abs_le.mp (hX (a t₁))).1
    have he : (g₀ (a t₁)).1=(j:ℝ)+1 := hArc t₁
    change (j:ℝ)+(1-d)≤(f₀ (a t₁)).1
    linarith only [hBound,he,hε]
  let K := Icc d (1-d)
  have hExists (x : K) : ∃ y : I, h y=(j:ℝ)+x.val := by
    apply intermediate_value_univ (a t₀) (a t₁) hh
    exact ⟨hLeft.trans (by linarith only [x.property.1]),(by linarith only [x.property.2] : (j:ℝ)+x.val≤(j:ℝ)+(1-d)).trans hRight⟩
  choose b hb using hExists
  let z (x : ℝ) := (f₀ (b (projIcc d (1-d) hd' x))).2
  have hRep (x : K) : z x.val=(f₀ (b x)).2 := by
    dsimp only [z]
    rw [projIcc_val]
  have hlip : LipschitzOnWith 1 z K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    let x' : K := ⟨x,hx⟩
    let y' : K := ⟨y,hy⟩
    have hbX : (f₀ (b x')).1=(j:ℝ)+x := hb x'
    have hbY : (f₀ (b y')).1=(j:ℝ)+y := hb y'
    have hh' := forwardLiftGraphPoint_center_secant hL hLift hIn D f hf n (b x') (b y')
    change ‖(f₀ (b x')).2-(f₀ (b y')).2‖≤|(f₀ (b x')).1-(f₀ (b y')).1| at hh'
    rw [hbX,hbY,add_sub_add_left_eq_sub] at hh'
    rw [show z x=(f₀ (b x')).2 from hRep x',show z y=(f₀ (b y')).2 from hRep y']
    simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul] using hh'
  refine ⟨z,hlip,?_,?_⟩
  · intro x hx
    let x' : K := ⟨x,hx⟩
    exact ⟨b x',Prod.ext (hb x') (hRep x').symm⟩
  · intro x hx
    let x' : K := ⟨x.val,hx⟩
    have hfx : (f₀ (b x')).1=(j:ℝ)+x.val := hb x'
    have hgx : (g₀ (a x)).1=(j:ℝ)+x.val := hArc x
    have hSep := forwardLiftGraphPoint_center_secant hL hLift hIn D g hg n (b x') (a x)
    change ‖(g₀ (b x')).2-(g₀ (a x)).2‖≤|(g₀ (b x')).1-(g₀ (a x)).1| at hSep
    have hClose' : |(g₀ (b x')).1-(g₀ (a x)).1|≤ε := by rw [hgx,←hfx,abs_sub_comm]; exact hX _
    rw [hRep x']
    have he : (f₀ (b x')).2-(g₀ (a x)).2=
        ((f₀ (b x')).2-(g₀ (b x')).2)+((g₀ (b x')).2-(g₀ (a x)).2) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith only [hZ (b x'),hSep,hClose'])

#print axioms forwardLiftGraphPoint_center_secant
#print axioms finite_forward_arc_continues_on_collar

end
end BasinCrisis
