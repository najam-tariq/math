import NT.DynamicalSystems.BasinCrisis.PerturbedPlaqueAttraction
import Mathlib.Topology.ContinuousMap.Interval

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology NNReal BasinCrisis

noncomputable section

theorem lift_cone_iterate_expansion_and_slope {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ}
    (D : HorizontalConeJetBounds L S Λ A B H) (p q : LiftState)
    (hp : ∀ n, (L^[n]) p∈S) (hq : ∀ n, (L^[n]) q∈S)
    (hOrd : 0<q.1-p.1) (hCone : ‖q.2-p.2‖≤q.1-p.1) (n : ℕ) :
    Λ^n*(q.1-p.1)≤liftOrbitWidth L p q n ∧
      ‖(liftOrbitGap L p q n).2‖≤liftOrbitWidth L p q n := by
  have hC := positive_orbit_secants hL hS D p q hp hq hOrd hCone
  refine ⟨?_,(hC n).2⟩
  induction n with
  | zero => simp only [pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    have hb := ((averagedLiftDerivative_cone hL hS D (hp n) (hq n)).1.1
      _ (normalizedSecant_norm (hC n).1 (hC n).2)).1
    rw [pow_succ',mul_assoc,(secant_expansion_and_slope hL n (hC n).1).1]
    exact (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans D.expander).le).trans (by
      rw [mul_comm Λ]
      exact mul_le_mul_of_nonneg_left hb (hC n).1.le)

theorem nearest_deck_translate_sub (p q : LiftState) :
    ∃ j l : ℤ, ‖q-deckTranslation j l-p‖=dist (liftProjection q) (liftProjection p) := by
  obtain ⟨x,hx,hDx⟩ := nearby_circle_representative p.1 (q.1:Circle)
  obtain ⟨y,hy,hDy⟩ := nearby_circle_representative p.2.1 (q.2.1:Circle)
  have hx₀ : (((q.1-x):ℝ):Circle)=0 := by rw [AddCircle.coe_sub,hx,sub_self]
  have hy₀ : (((q.2.1-y):ℝ):Circle)=0 := by rw [AddCircle.coe_sub,hy,sub_self]
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp hx₀
  obtain ⟨l,hl⟩ := (AddCircle.coe_eq_zero_iff _).mp hy₀
  rw [zsmul_eq_mul,mul_one] at hj hl
  have hj' : q.1-(j:ℝ)=x := by linarith only [hj]
  have hl' : q.2.1-(l:ℝ)=y := by linarith only [hl]
  refine ⟨j,l,?_⟩
  change max ‖q.1-(j:ℝ)-p.1‖ (max ‖q.2.1-(l:ℝ)-p.2.1‖ ‖q.2.2-0-p.2.2‖) =
    max (dist (q.1:Circle) (p.1:Circle)) (max (dist (q.2.1:Circle) (p.2.1:Circle)) (dist q.2.2 p.2.2))
  rw [hj',hl',sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,hDx,hDy,Real.dist_eq,Real.norm_eq_abs]

set_option maxHeartbeats 1550000 in
/-- A common sufficiently late iterate of every qualifying lifted
length-two cone plaque contains a full crop in the saddle rectangle. -/
theorem UniformQuarterPlaqueApproach.crops_forward_lift
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftHeightBand 0 highTop) Λ A B H)
    {p : LiftState} {δ : ℝ} (hA : UniformQuarterPlaqueApproach F p δ)
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (hrρ : r≤ρ/2) :
    ∃ N : ℕ, ∀ n≥N, ∀ (a : ℝ) (v : ℝ→CenterVector),
      LipschitzOnWith 1 v (Icc a (a+2)) →
      (∀ x∈Icc a (a+2), (v x).2∈Icc 0 highTop) →
      (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2), dist ((v x).1:Circle) ((v y).1:Circle)≤(δ/320)*|x-y|) →
      ∃ (j l : ℤ) (g : LocalLiftGraphSpace p r ρ) (u : C(LocalGraphBase r,ℝ)),
        StrictMono u ∧ MapsTo u univ (Icc a (a+2)) ∧
        ∀ t, (L^[n]) (u t,v (u t))=liftGraphPoint p g t+deckTranslation j l := by
  obtain ⟨N₀,q,C,hq,hq₁,_,hAccess⟩ := hA
  have hEv₁ : ∀ᶠ k : ℕ in atTop, r+ρ/4≤Λ^k*(1/4:ℝ) :=
    ((tendsto_pow_atTop_atTop_of_one_lt D.expander).atTop_mul_const (by norm_num)).eventually_ge_atTop _
  have hT : Tendsto (fun k : ℕ => C*q^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).const_mul C
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp hEv₁
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (hT.eventually (gt_mem_nhds (show 0<ρ/4 by positivity)))
  refine ⟨max N₁ (N₀+N₂),fun n hn a v hV hHeight hPhase => ?_⟩
  let I := Icc a (a+2)
  let z (x : ℝ) : UpperSheetCenter :=
    (((v x).1:Circle),projIcc 0 highTop (by norm_num) (v x).2)
  have hZ : ContinuousOn z I :=
    ((AddCircle.continuous_mk' (p:=1)).comp_continuousOn hV.continuousOn.fst).prodMk
      ((continuous_projIcc).comp_continuousOn hV.continuousOn.snd)
  obtain ⟨x,hx,hAt⟩ := hAccess a z hZ hPhase
  have hxI : x∈I := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  let Q (y : ℝ) := (L^[n]) (y,v y)
  have hPx : liftProjection (x,v x)=upperSheetPoint (x:Circle) (z x) := by
    change ((x:Circle),((v x).1:Circle),(v x).2)= ((x:Circle),((v x).1:Circle),(projIcc 0 highTop (by norm_num : (0:ℝ)≤highTop) (v x).2).val)
    rw [projIcc_of_mem _ (hHeight x hxI)]
  have hn₂ : N₀+N₂≤n := (le_max_right _ _).trans hn
  have hn₀ : N₀≤n := by omega
  have hAt' := hAt (n-N₀)
  rw [Nat.add_sub_of_le hn₀,←hPx,←hLift.iterate_right] at hAt'
  have hQ : dist (liftProjection (Q x)) (liftProjection p)<ρ/4 :=
    hAt'.trans_lt (hN₂ _ (by omega))
  obtain ⟨j,l,hDeck⟩ := nearest_deck_translate_sub p (Q x)
  let Δ := deckTranslation j l
  have hNear : ‖Q x-Δ-p‖<ρ/4 := hDeck.trans_lt hQ
  have hX : |(Q x).1-Δ.1-p.1|≤ρ/4 := (norm_fst_le (Q x-Δ-p)).trans hNear.le
  have hY : ‖(Q x).2-Δ.2-p.2‖≤ρ/4 := (norm_snd_le (Q x-Δ-p)).trans hNear.le
  have hOrb (y : ℝ) (hy : y∈I) (k : ℕ) : (L^[k]) (y,v y)∈liftHeightBand 0 highTop := by
    change liftProjection ((L^[k]) (y,v y))∈physicalWindow 0 highTop
    rw [hLift.iterate_right]
    exact (hIn.iterate k) (hHeight y hy)
  have hStep (s t : ℝ) (hs : s∈I) (ht : t∈I) (hst : s<t) :
      Λ^n*(t-s)≤(Q t).1-(Q s).1 ∧ ‖(Q t).2-(Q s).2‖≤(Q t).1-(Q s).1 := by
    have hSlo := hV.dist_le_mul t ht s hs
    rw [dist_eq_norm,Real.dist_eq,NNReal.coe_one,one_mul,abs_of_pos (sub_pos.mpr hst)] at hSlo
    exact lift_cone_iterate_expansion_and_slope hL (liftHeightBand_convex _ _) D (s,v s) (t,v t)
      (hOrb s hs) (hOrb t ht) (sub_pos.mpr hst) hSlo n
  let h (s : I) := (Q s.val).1-Δ.1
  have hMono : StrictMono h := by
    intro s t hs
    have hh := (hStep s.val t.val s.property t.property hs).1
    have hPos := mul_pos (pow_pos (zero_lt_one.trans D.expander) n) (sub_pos.mpr (show s.val<t.val from hs))
    change (Q s.val).1-Δ.1<(Q t.val).1-Δ.1
    linarith only [hh,hPos]
  have hC : Continuous (fun s : I => Q s.val) := (hL.continuous.iterate n).comp
    (continuous_subtype_val.prodMk (continuousOn_iff_continuous_restrict.mp hV.continuousOn))
  have hh : Continuous h := hC.fst.sub continuous_const
  have hE := hh.isClosedEmbedding hMono.injective
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let aL : I := ⟨a,le_rfl,by linarith⟩
  let aR : I := ⟨a+2,by linarith,le_rfl⟩
  have hWide := hN₁ _ ((le_max_left _ _).trans hn)
  have hLeft := (hStep a x aL.property hxI (by linarith only [hx.1])).1
  have hRight := (hStep x (a+2) hxI aR.property (by linarith only [hx.2])).1
  have hLw := mul_le_mul_of_nonneg_left (show (1:ℝ)/4≤x-a by linarith only [hx.1])
    (pow_nonneg (zero_lt_one.trans D.expander).le n)
  have hRw := mul_le_mul_of_nonneg_left (show (1:ℝ)/4≤a+2-x by linarith only [hx.2])
    (pow_nonneg (zero_lt_one.trans D.expander).le n)
  have hHas (t : LocalGraphBase r) : ∃ s : I, h s=p.1+t.val := by
    apply intermediate_value_univ aL aR hh
    refine ⟨?_,?_⟩
    · change (Q a).1-Δ.1 ≤ p.1+t.val
      linarith only [hLeft,hLw,hWide,t.property.1,(abs_le.mp hX).2]
    · change p.1+t.val≤(Q (a+2)).1-Δ.1
      linarith only [hRight,hRw,hWide,t.property.2,(abs_le.mp hX).1]
  choose inv hinv using hHas
  have hInv : Continuous inv := hE.isEmbedding.continuous_iff.mpr (by
    rw [show h ∘ inv = fun t : LocalGraphBase r => p.1+t.val from funext hinv]
    exact continuous_const.add continuous_subtype_val)
  have hInvMono : StrictMono inv := by
    intro s t hst
    apply hMono.lt_iff_lt.mp
    rw [hinv,hinv]
    linarith only [(show s.val<t.val from hst)]
  let g (t : LocalGraphBase r) := (Q (inv t).val).2-Δ.2
  have hg : Continuous g := (hC.snd.comp hInv).sub continuous_const
  have hCone (s t : I) : ‖(Q s.val).2-(Q t.val).2‖≤|h s-h t| := by
    rcases lt_trichotomy s t with hs|rfl|ht
    · have hS := (hStep s.val t.val s.property t.property hs).2
      have ho : (Q s.val).1≤(Q t.val).1 := by
        have hh := hMono hs
        change (Q s.val).1-Δ.1<(Q t.val).1-Δ.1 at hh
        linarith only [hh]
      change ‖(Q s.val).2-(Q t.val).2‖≤|(Q s.val).1-Δ.1-((Q t.val).1-Δ.1)|
      rwa [norm_sub_rev,sub_sub_sub_cancel_right,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ho)]
    · simp
    · have hS := (hStep t.val s.val t.property s.property ht).2
      have ho : (Q t.val).1≤(Q s.val).1 := by
        have hh := hMono ht
        change (Q t.val).1-Δ.1<(Q s.val).1-Δ.1 at hh
        linarith only [hh]
      change ‖(Q s.val).2-(Q t.val).2‖≤|(Q s.val).1-Δ.1-((Q t.val).1-Δ.1)|
      rwa [sub_sub_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr ho)]
  have hRadius (t : LocalGraphBase r) : dist (g t) p.2≤ρ := by
    have h := hCone (inv t) ⟨x,hxI⟩
    rw [hinv] at h
    change ‖(Q (inv t).val).2-(Q x).2‖ ≤ |p.1+t.val-((Q x).1-Δ.1)| at h
    have h' : |p.1+t.val-((Q x).1-Δ.1)|≤r+ρ/4 := by
      have ht : |t.val|≤r := abs_le.mpr t.property
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp ht).1,(abs_le.mp hX).2],
        by linarith only [(abs_le.mp ht).2,(abs_le.mp hX).1]⟩
    rw [dist_eq_norm]
    change ‖(Q (inv t).val).2-Δ.2-p.2‖≤ρ
    rw [show (Q (inv t).val).2-Δ.2-p.2=((Q (inv t).val).2-(Q x).2)+((Q x).2-Δ.2-p.2) by abel]
    exact (norm_add_le _ _).trans (by linarith only [h,h',hY,hrρ])
  have hSlope (s t : LocalGraphBase r) : dist (g s) (g t)≤1*dist s t := by
    have he := hCone (inv s) (inv t)
    rw [hinv,hinv,add_sub_add_left_eq_sub] at he
    change ‖((Q (inv s).val).2-Δ.2)-((Q (inv t).val).2-Δ.2)‖≤1*|s.val-t.val|
    rw [sub_sub_sub_cancel_right,one_mul]
    exact he
  let G : LocalLiftGraphSpace p r ρ := ⟨⟨g,hg⟩,hRadius,hSlope⟩
  let u : C(LocalGraphBase r,ℝ) := ⟨fun t => (inv t).val,continuous_subtype_val.comp hInv⟩
  refine ⟨j,l,G,u,(fun s t hst => hInvMono hst),fun t _ => (inv t).property,fun t => ?_⟩
  have he := hinv t
  change (Q (inv t).val).1-Δ.1=p.1+t.val at he
  apply Prod.ext
  · change (Q (inv t).val).1=p.1+t.val+Δ.1
    linarith only [he]
  · exact (sub_add_cancel _ _).symm

private theorem crop_projection_add_deck (q : LiftState) (j l : ℤ) :
    liftProjection (q+deckTranslation j l)=liftProjection q := by
  simp [liftProjection,deckTranslation]

/-- Every iterate of the cropped graph transform is a subset of the
corresponding actual forward image in physical coordinates. -/
theorem local_cropped_graph_iterates_are_forward_pieces
    {L : LiftState→LiftState} {F : State→State} (hLift : Semiconj liftProjection L F)
    {p : LiftState} {r ρ : ℝ} {j : ℤ}
    (T : LocalLiftGraphSpace p r ρ→LocalLiftGraphSpace p r ρ)
    (u : LocalLiftGraphSpace p r ρ→C(LocalGraphBase r,LocalGraphBase r))
    (hStep : ∀ g y, L (liftGraphPoint p g (u g y))=liftGraphPoint p (T g) y+deckTranslation j 0)
    (g : LocalLiftGraphSpace p r ρ) :
    ∀ n (y : LocalGraphBase r), ∃ x : LocalGraphBase r,
      (F^[n]) (liftProjection (liftGraphPoint p g x))=
        liftProjection (liftGraphPoint p ((T^[n]) g) y) := by
  intro n
  induction n with
  | zero => intro y; exact ⟨y,rfl⟩
  | succ n ih =>
    intro y
    obtain ⟨x,hx⟩ := ih (u ((T^[n]) g) y)
    refine ⟨x,?_⟩
    rw [iterate_succ_apply',hx,←hLift.eq,hStep,crop_projection_add_deck,iterate_succ_apply']

/-- On the same rectangle, the fixed graph attracts all input crops
uniformly, in a time independent of the initial cropped graph. -/
theorem local_crop_transform_uniform_approach {p : LiftState} {r ρ : ℝ}
    (hρ : 0≤ρ) {q : ℝ≥0}
    {T : LocalLiftGraphSpace p r ρ→LocalLiftGraphSpace p r ρ}
    (hT : ContractingWith q T) {g : LocalLiftGraphSpace p r ρ} (hg : IsFixedPt T g) :
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ (f : LocalLiftGraphSpace p r ρ) (x : LocalGraphBase r),
      dist (liftGraphPoint p ((T^[n]) f) x) (liftGraphPoint p g x)<ε := by
  let G := LocalLiftGraphSpace p r ρ
  have hDiam (f : G) : dist f g≤2*ρ := by
    change dist f.val g.val≤2*ρ
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    exact (dist_triangle _ p.2 _).trans (by
      have hh := f.property.1 t
      have hg' := g.property.1 t
      rw [dist_comm p.2]
      linarith only [hh,hg'])
  have hBound (f : G) (n : ℕ) : dist ((T^[n]) f) g≤(q:ℝ)^n*(2*ρ) := by
    induction n with
    | zero => simpa only [iterate_zero_apply,pow_zero,one_mul] using hDiam f
    | succ n ih =>
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      have h := hT.dist_le_mul ((T^[n]) f) g
      rw [show T g=g from hg] at h
      exact h.trans (mul_le_mul_of_nonneg_left ih q.coe_nonneg)
  have hq : (q:ℝ)<1 := by exact_mod_cast hT.1
  have hLim : Tendsto (fun n : ℕ => (q:ℝ)^n*(2*ρ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg hq).mul_const (2*ρ)
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hLim.eventually (gt_mem_nhds hε))
  refine ⟨N,fun n hn f x => ?_⟩
  have h := ContinuousMap.dist_apply_le_dist (f:=((T^[n]) f).val) (g:=g.val) x
  change max (dist (p.1+x.val) (p.1+x.val)) (dist (((T^[n]) f).val x) (g.val x))<ε
  rw [dist_self,max_eq_right dist_nonneg]
  exact (h.trans (hBound f n)).trans_lt (hN n hn)

#print axioms lift_cone_iterate_expansion_and_slope
#print axioms nearest_deck_translate_sub
#print axioms UniformQuarterPlaqueApproach.crops_forward_lift
#print axioms local_cropped_graph_iterates_are_forward_pieces
#print axioms local_crop_transform_uniform_approach

end
end BasinCrisis
