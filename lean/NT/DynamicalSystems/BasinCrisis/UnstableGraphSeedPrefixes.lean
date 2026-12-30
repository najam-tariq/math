import NT.DynamicalSystems.BasinCrisis.ContinuedSaddleUnstableGraph

namespace BasinCrisis

open Set Function Filter MeasureTheory
open scoped Topology NNReal BasinCrisis

noncomputable section

theorem liftProjection_add_horizontal_deck (q : LiftState) (j : ℤ) :
    liftProjection (q+deckTranslation j 0)=liftProjection q := by
  simp [liftProjection,deckTranslation]

private theorem liftGraphPoint_same_base_dist {p : LiftState} {r ρ : ℝ}
    (g f : LocalLiftGraphSpace p r ρ) (x : LocalGraphBase r) :
    dist (liftGraphPoint p g x) (liftGraphPoint p f x) = dist (g.val x) (f.val x) := by
  change max (dist (p.1+x.val) (p.1+x.val)) (dist (g.val x) (f.val x))=_
  rw [dist_self,max_eq_right dist_nonneg]

def HasShrinkingUnstableSeedPrefixes (L : LiftState→LiftState) (F : State→State)
    (p : LiftState) (j M : ℤ) : Prop :=
    ∃ (r ρ : ℝ) (_ : 0<r) (_ : 0<ρ) (g : LocalLiftGraphSpace p r ρ),
      LocalSaddleTransformFor L p j g ∧
      (∀ x : LocalGraphBase r, x.val=0 → liftGraphPoint p g x=p) ∧
      (∀ x : LocalGraphBase r, ∃ b : ℕ→LocalGraphBase r, b 0=x ∧
        (∀ n, L (liftGraphPoint p g (b (n+1)))=liftGraphPoint p g (b n)+deckTranslation j 0) ∧
        Tendsto (fun n => liftGraphPoint p g (b n)) atTop (𝓝 p)) ∧
      ∃ (W : ℕ→SeedInterval) (a : ℕ→C(LocalGraphBase r,ℝ))
        (gLocal : ℕ→LocalLiftGraphSpace p r ρ) (deck : ℕ→ℤ),
        Tendsto (fun n => (W n).width) atTop (𝓝 0) ∧
        Tendsto gLocal atTop (𝓝 g) ∧
        (deck 0=0 ∧ ∀ n, deck (n+1)=j+M*deck n) ∧
        (∀ n x, (L^[n]) (a n x,p.2)=liftGraphPoint p (gLocal n) x+deckTranslation (deck n) 0) ∧
        (∀ n, p.1∈Ioo (W n).left (W n).right ∧
          Icc (W (n+1)).left (W (n+1)).right ⊆ Icc (W n).left (W n).right ∧
          StrictMono (a n) ∧ range (a n)=Icc (W n).left (W n).right) ∧
        ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ x : LocalGraphBase r,
          dist ((F^[n]) (liftProjection (a n x,p.2))) (liftProjection (liftGraphPoint p g x))<ε

set_option maxHeartbeats 1600000 in
/-- Exact nested pullbacks of the whole transform interval give horizontal
seeds through the saddle. Their widths tend to zero, and their (n)-th
physical images converge uniformly to the actual local unstable arc.
Only the indicated nested pieces are used, not all arcs of a fixed seed. -/
theorem HasLocalUnstableLiftGraph.shrinking_horizontal_seed_prefixes
    {L : LiftState→LiftState} {F : State→State} {p : LiftState} {j : ℤ}
    (h : HasLocalUnstableLiftGraph L p j) (hLift : Semiconj liftProjection L F)
    {M : ℤ} (hDeck : ∀ d q, L (q+deckTranslation d 0)=L q+deckTranslation (M*d) 0) :
    HasShrinkingUnstableSeedPrefixes L F p j M := by
  obtain ⟨r,ρ,hr,hρ,g,hTransform,hgAnchor,hBack⟩ := h
  have hTransformData := hTransform
  obtain ⟨_,_,κ,θ,T,u,hT,hθ,hu,hAnchor,hg,hLim⟩ := hTransformData
  let I := LocalGraphBase r
  let G := LocalLiftGraphSpace p r ρ
  have hOrd : -r≤r := by linarith only [hr]
  let l : I := ⟨-r,le_rfl,hOrd⟩
  let z : I := ⟨0,by linarith only [hr],hr.le⟩
  let v : I := ⟨r,hOrd,le_rfl⟩
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f₀ : G := ⟨ContinuousMap.const _ p.2,⟨fun _ => by
    simpa only [ContinuousMap.const_apply,dist_self] using hρ.le,fun _ _ => by
    simpa only [ContinuousMap.const_apply,dist_self,one_mul] using dist_nonneg⟩⟩
  let f (n : ℕ) := (T^[n]) f₀
  have hf₀ : f 0=f₀ := rfl
  have hf (n : ℕ) : f (n+1)=T (f n) := iterate_succ_apply' T n f₀
  let b : ℕ→C(I,I) := fun n => Nat.rec (ContinuousMap.id I)
    (fun m bm => bm.comp (u (f m))) n
  have hb (n : ℕ) (x : I) : b (n+1) x=b n (u (f n) x) := rfl
  have hMono (n : ℕ) : StrictMono (b n) := by
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact ih.comp (hu (f n)).1
  have hLip (n : ℕ) : LipschitzWith (θ^n) (b n) := by
    induction n with
    | zero => simpa only [pow_zero] using (LipschitzWith.id : LipschitzWith 1 (id : I→I))
    | succ n ih =>
      simpa only [pow_succ] using ih.comp (hu (f n)).2.1
  have hfz (n : ℕ) : (f n).val z=p.2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hf]; exact (hAnchor (f n) z rfl ih).2
  have hbz (n : ℕ) : b n z=z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hb,(hAnchor (f n) z rfl (hfz n)).1,ih]
  let a (n : ℕ) : C(I,ℝ) := ⟨fun x => p.1+(b n x).val,
    continuous_const.add (continuous_subtype_val.comp (b n).continuous)⟩
  have hA (n : ℕ) : StrictMono (a n) := by
    intro x y hxy
    change p.1+(b n x).val<p.1+(b n y).val
    linarith only [(show (b n x).val<(b n y).val from hMono n hxy)]
  have ha (n : ℕ) (x : I) : a n x=p.1+(b n x).val := rfl
  have haz (n : ℕ) : a n z=p.1 := by rw [ha,hbz]; exact add_zero _
  let W (n : ℕ) : SeedInterval := ⟨a n l,a n v,hA n (show -r<r by linarith only [hr])⟩
  have hWidth (n : ℕ) : (W n).width≤((θ:ℝ)^n)*(2*r) := by
    have hd := (hLip n).dist_le_mul v l
    change |(b n v).val-(b n l).val|≤((θ^n:ℝ≥0):ℝ)*|r-(-r)| at hd
    rw [abs_of_nonneg (sub_nonneg.mpr (show (b n l).val≤(b n v).val from
      (hMono n).monotone (show l≤v from hOrd))),abs_of_nonneg (by linarith only [hr] : 0≤r-(-r)),
      NNReal.coe_pow] at hd
    change p.1+(b n v).val-(p.1+(b n l).val)≤_
    linarith only [hd]
  have hWidthLim : Tendsto (fun n => (W n).width) atTop (𝓝 0) := by
    have hdecay := (tendsto_pow_atTop_nhds_zero_of_lt_one (θ:ℝ≥0).coe_nonneg
      (by exact_mod_cast hθ : (θ:ℝ)<1)).mul_const (2*r)
    rw [zero_mul] at hdecay
    exact squeeze_zero (fun n => (W n).width_pos.le) hWidth hdecay
  let deck : ℕ→ℤ := fun n => Nat.rec 0 (fun _ q => j+M*q) n
  have hDeckZero : deck 0=0 := rfl
  have hDeckNext (n : ℕ) : deck (n+1)=j+M*deck n := rfl
  have hDeckAdd (a b : ℤ) : deckTranslation a 0+deckTranslation b 0=deckTranslation (a+b) 0 := by
    simp [deckTranslation,Int.cast_add]
  have hExact (n : ℕ) (x : I) :
      (L^[n]) (a n x,p.2)=liftGraphPoint p (f n) x+deckTranslation (deck n) 0 := by
    induction n generalizing x with
    | zero =>
      rw [hDeckZero,show deckTranslation 0 0=0 by simp [deckTranslation],add_zero]
      rfl
    | succ n ih =>
      have ha' : a (n+1) x=a n (u (f n) x) := rfl
      rw [ha',iterate_succ_apply',ih,hDeck,(hu (f n)).2.2,add_assoc,hDeckAdd,hDeckNext,hf]
  have hEq (n : ℕ) (x : I) :
      (F^[n]) (liftProjection (a n x,p.2))=liftProjection (liftGraphPoint p (f n) x) := by
    rw [←hLift.iterate_right,hExact,liftProjection_add_horizontal_deck]
  refine ⟨r,ρ,hr,hρ,g,hTransform,hgAnchor,hBack,W,a,f,deck,hWidthLim,hLim f₀,⟨hDeckZero,hDeckNext⟩,hExact,fun n => ?_,fun ε hε => ?_⟩
  · have hInside : p.1∈Ioo (W n).left (W n).right := by
      change a n l<p.1 ∧ p.1<a n v
      rw [←haz n]
      exact ⟨hA n (show -r<(0:ℝ) by linarith only [hr]),hA n hr⟩
    have hEnds (x : I) : a n x∈Icc (W n).left (W n).right :=
      ⟨(hA n).monotone x.property.1,(hA n).monotone x.property.2⟩
    have hRange : range (a n) = Icc (W n).left (W n).right :=
      subset_antisymm (range_subset_iff.mpr hEnds) (intermediate_value_univ l v (a n).continuous)
    refine ⟨hInside,?_,hA n,hRange⟩
    intro y hy
    exact ⟨(hEnds (u (f n) l)).1.trans hy.1,hy.2.trans (hEnds (u (f n) v)).2⟩
  · have hCont : Continuous (Subtype.val : G→C(I,CenterVector)) := continuous_subtype_val
    have hV : Tendsto (fun n => (f n).val) atTop (𝓝 g.val) :=
      hCont.continuousAt.tendsto.comp (hLim f₀)
    filter_upwards [hV.eventually (Metric.ball_mem_nhds _ hε)] with n hn x
    rw [hEq]
    exact (liftProjection_dist_le _ _).trans_lt (by
      rw [liftGraphPoint_same_base_dist]
      exact (ContinuousMap.dist_apply_le_dist x).trans_lt (Metric.mem_ball.mp hn))

#print axioms liftProjection_add_horizontal_deck
#print axioms HasLocalUnstableLiftGraph.shrinking_horizontal_seed_prefixes

end
end BasinCrisis
