import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCriticalBands

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

abbrev InitialArcLabel := Bool × Bool

/-- Rising inverse branch of the exact period-one sine forcing. -/
def sineInverse (r : ℝ) : ℝ := Real.arcsin r/(2*Real.pi)

def initialEndpointLevel (δ τ : ℝ) (i : InitialArcLabel) (right : Bool) : ℝ :=
  if right = i.2 then initialLevel i.1 τ+δ else initialLevel i.1 τ-δ

def initialEndpoint (δ τ : ℝ) (i : InitialArcLabel) (right : Bool) : ℝ :=
  let u := sineInverse (initialEndpointLevel δ τ i right)
  if i.2 = true then u else 1/2-u

def initialArc (δ τ : ℝ) (i : InitialArcLabel) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Ioo (initialEndpoint δ τ i false) (initialEndpoint δ τ i true)

theorem initialEndpointLevel_bounds {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) (right : Bool) :
    (if i.1 = true then initialEndpointLevel δ τ i right∈Icc (1/16) (7/16)
     else initialEndpointLevel δ τ i right∈Icc (-15/16) (-9/16)) := by
  obtain ⟨p,a⟩ := i
  have ht₀ := hτ.1
  have ht₁ := hτ.2
  cases p <;> cases a <;> cases right <;>
    simp [initialEndpointLevel,initialLevel] <;> constructor <;> linarith

theorem initialEndpointLevel_abs_lt_one {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) (right : Bool) :
    |initialEndpointLevel δ τ i right| < 1 := by
  have h := initialEndpointLevel_bounds hδ₀ hδ₁ hτ i right
  split at h <;> exact abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem sineInverse_lt_sineInverse {l r : ℝ} (hl : -1 ≤ l) (hr : r ≤ 1) (h : l < r) :
    sineInverse l < sineInverse r :=
  div_lt_div_of_pos_right (Real.arcsin_lt_arcsin hl h hr) (by positivity)

private theorem sineInverse_mem_quarter {r : ℝ} (h : |r| < 1) :
    sineInverse r ∈ Ioo (-1/4:ℝ) (1/4) := by
  have h₂ : 0 < 2*Real.pi := by positivity
  have h' := abs_lt.mp h
  refine ⟨(lt_div_iff₀ h₂).mpr ?_, (div_lt_iff₀ h₂).mpr ?_⟩
  · have h₁ : -(Real.pi/2) < Real.arcsin r :=
      lt_of_not_ge (fun he => h'.1.not_ge (Real.arcsin_le_neg_pi_div_two.mp he))
    linarith
  · have h₁ := Real.arcsin_lt_pi_div_two.mpr h'.2
    linarith

private theorem sineInverse_sin {r : ℝ} (h : |r| < 1) :
    Real.sin (2*Real.pi*sineInverse r)=r := by
  rw [sineInverse,mul_div_cancel₀ _ (by positivity : 2*Real.pi≠0)]
  exact Real.sin_arcsin (abs_lt.mp h).1.le (abs_lt.mp h).2.le

private theorem sine_half_mono :
    StrictMonoOn (fun u : ℝ => Real.sin (2*Real.pi*u)) (Icc (-1/4:ℝ) (1/4)) := by
  intro u hu v hv h
  have hp : 0 < 2*Real.pi := by positivity
  refine Real.strictMonoOn_sin ?_ ?_ (mul_lt_mul_of_pos_left h hp)
  · exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hu.1 hp.le],
      by nlinarith [mul_le_mul_of_nonneg_left hu.2 hp.le]⟩
  · exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hv.1 hp.le],
      by nlinarith [mul_le_mul_of_nonneg_left hv.2 hp.le]⟩

private theorem sine_window_up {l r u : ℝ} (hl : |l| < 1) (hr : |r| < 1)
    (hu : u∈Icc (-1/4:ℝ) (1/4)) :
    Real.sin (2*Real.pi*u)∈Ioo l r ↔ u∈Ioo (sineInverse l) (sineInverse r) := by
  have hl' := Ioo_subset_Icc_self (sineInverse_mem_quarter hl)
  have hr' := Ioo_subset_Icc_self (sineInverse_mem_quarter hr)
  change l < Real.sin (2*Real.pi*u) ∧ Real.sin (2*Real.pi*u) < r ↔ _
  simpa only [sineInverse_sin hl,sineInverse_sin hr] using
    and_congr (sine_half_mono.lt_iff_lt hl' hu) (sine_half_mono.lt_iff_lt hu hr')

private theorem sine_window_down {l r u : ℝ} (hl : |l| < 1) (hr : |r| < 1)
    (hu : u∈Icc (1/4:ℝ) (3/4)) :
    Real.sin (2*Real.pi*u)∈Ioo l r ↔
      u∈Ioo (1/2-sineInverse r) (1/2-sineInverse l) := by
  have hv : 1/2-u∈Icc (-1/4:ℝ) (1/4) := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have he : Real.sin (2*Real.pi*u)=Real.sin (2*Real.pi*(1/2-u)) := by
    rw [show 2*Real.pi*(1/2-u)=Real.pi-2*Real.pi*u by ring,Real.sin_pi_sub]
  rw [he,sine_window_up hl hr hv]
  simp only [mem_Ioo]
  constructor <;> intro h <;> exact ⟨by linarith [h.2],by linarith [h.1]⟩

private theorem mem_initialArc_iff_level {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (θ : UnitAddCircle) (p : Bool) :
    (∃ a : Bool, θ∈initialArc δ τ (p,a)) ↔
      BaseSine.sine θ∈Ioo (initialLevel p τ-δ) (initialLevel p τ+δ) := by
  have hlo : |initialLevel p τ-δ| < 1 := by
    simpa [initialEndpointLevel,sub_eq_add_neg] using
      initialEndpointLevel_abs_lt_one hδ₀ hδ₁ hτ (p,true) false
  have hhi : |initialLevel p τ+δ| < 1 := by
    simpa [initialEndpointLevel] using initialEndpointLevel_abs_lt_one hδ₀ hδ₁ hτ (p,true) true
  have hL := sineInverse_mem_quarter hlo
  have hU := sineInverse_mem_quarter hhi
  constructor
  · rintro ⟨a,u,hu,rfl⟩
    rw [BaseSine.sine_coe]
    cases a
    · change u∈Ioo (1/2-sineInverse (initialLevel p τ+δ))
        (1/2-sineInverse (initialLevel p τ-δ)) at hu
      have hu' : u∈Icc (1/4:ℝ) (3/4) := ⟨by linarith [hu.1,hU.2],by linarith [hu.2,hL.1]⟩
      exact (sine_window_down hlo hhi hu').mpr hu
    · change u∈Ioo (sineInverse (initialLevel p τ-δ)) (sineInverse (initialLevel p τ+δ)) at hu
      have hu' : u∈Icc (-1/4:ℝ) (1/4) := ⟨by linarith [hu.1,hL.1],by linarith [hu.2,hU.2]⟩
      exact (sine_window_up hlo hhi hu').mpr hu
  · have hrep : θ∈((↑) : ℝ → UnitAddCircle) '' Icc (-1/4) (-1/4+1) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    obtain ⟨u,hu,rfl⟩ := hrep
    rw [BaseSine.sine_coe]
    intro hs
    by_cases hq : u ≤ 1/4
    · have hb := (sine_window_up hlo hhi (show u∈Icc (-1/4:ℝ) (1/4) from ⟨hu.1,hq⟩)).mp hs
      exact ⟨true,u,by simpa [initialEndpoint,initialEndpointLevel,sub_eq_add_neg] using hb,rfl⟩
    · have hb := (sine_window_down hlo hhi
        (show u∈Icc (1/4:ℝ) (3/4) from ⟨by linarith,by linarith [hu.2]⟩)).mp hs
      exact ⟨false,u,by simpa [initialEndpoint,initialEndpointLevel,sub_eq_add_neg] using hb,rfl⟩

/-- The four actual arcs exhaust the initial critical set. -/
theorem firstCritical_four_arcs (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow) :
    firstCritical b τ = ⋃ i : InitialArcLabel, initialArc (initialBandRadius b) τ i := by
  ext θ
  rw [firstCritical_iff_levels b τ hb hτ,mem_iUnion]
  have hδ := initialBandRadius_pos_le hb
  have h' (p : Bool) := mem_initialArc_iff_level hδ.1.le hδ.2 hτ θ p
  constructor
  · rintro ⟨p,hp⟩
    have hw := abs_lt.mp hp
    obtain ⟨a,ha⟩ := (h' p).mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
    exact ⟨(p,a),ha⟩
  · rintro ⟨⟨p,a⟩,ha⟩
    have hs := (h' p).mp ⟨a,ha⟩
    exact ⟨p,abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩⟩

theorem initialArc_nonempty_open_connected {δ τ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) :
    (initialArc δ τ i).Nonempty ∧ IsOpen (initialArc δ τ i) ∧ IsConnected (initialArc δ τ i) := by
  obtain ⟨p,a⟩ := i
  have hL := abs_lt.mp (initialEndpointLevel_abs_lt_one hδ₀.le hδ₁ hτ (p,true) false)
  have hR := abs_lt.mp (initialEndpointLevel_abs_lt_one hδ₀.le hδ₁ hτ (p,true) true)
  have hl : -1 ≤ initialLevel p τ-δ := by
    simpa [initialEndpointLevel,sub_eq_add_neg] using hL.1.le
  have hr : initialLevel p τ+δ ≤ 1 := by simpa [initialEndpointLevel] using hR.2.le
  have hs := sineInverse_lt_sineInverse hl hr (by linarith : initialLevel p τ-δ < initialLevel p τ+δ)
  have hi : initialEndpoint δ τ (p,a) false < initialEndpoint δ τ (p,a) true := by
    cases a
    · exact sub_lt_sub_left hs (1/2:ℝ)
    · exact hs
  have hcon : IsConnected (initialArc δ τ (p,a)) :=
    (isConnected_Ioo hi).image _ (AddCircle.continuous_mk' 1).continuousOn
  exact ⟨hcon.1,QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo,hcon⟩

private def quadrantStart : InitialArcLabel → ℝ
  | (false,true) => -1/4
  | (true,true) => 0
  | (true,false) => 1/4
  | (false,false) => 1/2

private theorem initialEndpoint_quadrant {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) (right : Bool) :
    initialEndpoint δ τ i right∈Ioo (quadrantStart i) (quadrantStart i+1/4) := by
  let r := initialEndpointLevel δ τ i right
  have hq := sineInverse_mem_quarter (initialEndpointLevel_abs_lt_one hδ₀ hδ₁ hτ i right)
  have hr := initialEndpointLevel_bounds hδ₀ hδ₁ hτ i right
  obtain ⟨p,a⟩ := i
  cases p
  · have hneg : sineInverse r < 0 :=
      div_neg_of_neg_of_pos (Real.arcsin_lt_zero.mpr (by linarith [hr.2])) (by positivity)
    cases a <;> change sineInverse r∈_ at hq <;>
      simp [initialEndpoint,quadrantStart,← show r=initialEndpointLevel δ τ (_,_) right from rfl]
    · exact ⟨by linarith,by linarith [hq.1]⟩
    · exact ⟨hq.1,by linarith⟩
  · have hpos : 0 < sineInverse r :=
      div_pos (Real.arcsin_pos.mpr (by linarith [hr.1])) (by positivity)
    cases a <;> change sineInverse r∈_ at hq <;>
      simp [initialEndpoint,quadrantStart,← show r=initialEndpointLevel δ τ (_,_) right from rfl]
    · exact ⟨by linarith [hq.2],by linarith⟩
    · exact ⟨hpos,by linarith [hq.2]⟩

theorem initialEndpoint_fundamental {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) (right : Bool) :
    initialEndpoint δ τ i right∈Icc (-1/4:ℝ) (3/4) := by
  have h := initialEndpoint_quadrant hδ₀ hδ₁ hτ i right
  obtain ⟨p,a⟩ := i
  cases p <;> cases a <;> simp only [quadrantStart] at h <;>
    exact ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem quadrant_order {i j : InitialArcLabel} (hij : i≠j) :
    quadrantStart i+1/4 ≤ quadrantStart j ∨ quadrantStart j+1/4 ≤ quadrantStart i := by
  obtain ⟨p,a⟩ := i
  obtain ⟨q,c⟩ := j
  cases p <;> cases a <;> cases q <;> cases c
  all_goals first | exact (hij rfl).elim | norm_num [quadrantStart]

theorem initialArc_pairwise_disjoint {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16) (hτ : τ∈initialTwistWindow) :
    Pairwise (fun i j : InitialArcLabel => Disjoint (initialArc δ τ i) (initialArc δ τ j)) := by
  have hdom {i : InitialArcLabel} {u : ℝ}
      (hu : u∈Ioo (initialEndpoint δ τ i false) (initialEndpoint δ τ i true)) :
      u∈Ioo (quadrantStart i) (quadrantStart i+1/4) := by
    have hL := initialEndpoint_quadrant hδ₀ hδ₁ hτ i false
    have hR := initialEndpoint_quadrant hδ₀ hδ₁ hτ i true
    exact ⟨hL.1.trans hu.1,hu.2.trans hR.2⟩
  have hrep {i : InitialArcLabel} {u : ℝ} (hu : u∈Ioo (quadrantStart i) (quadrantStart i+1/4)) :
      u∈Ico (-1/4:ℝ) (-1/4+1) := by
    obtain ⟨p,a⟩ := i
    cases p <;> cases a <;> simp [quadrantStart] at hu <;> exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro θ ⟨u,hu,hux⟩ ⟨v,hv,hvx⟩
  have hu' := hdom hu
  have hv' := hdom hv
  have he : u=v :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (hrep hu') (hrep hv')).mp (hux.trans hvx.symm)
  subst v
  rcases quadrant_order hij with h | h <;> linarith only [h,hu'.1,hu'.2,hv'.1,hv'.2]

theorem initialArc_sine_mem {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16) (hτ : τ∈initialTwistWindow)
    (i : InitialArcLabel) {θ : UnitAddCircle} (h : θ∈initialArc δ τ i) :
    BaseSine.sine θ∈Ioo (initialLevel i.1 τ-δ) (initialLevel i.1 τ+δ) :=
  (mem_initialArc_iff_level hδ₀ hδ₁ hτ θ i.1).mp ⟨i.2,h⟩

/-- A continuous parametrization by sine level on the chosen inverse arc. -/
def initialArc_phaseAtLevel (i : InitialArcLabel) (r : ℝ) : UnitAddCircle :=
  ((if i.2 = true then sineInverse r else 1/2-sineInverse r):ℝ)

theorem initialArc_phaseAtLevel_continuous (i : InitialArcLabel) :
    Continuous (initialArc_phaseAtLevel i) := by
  apply (AddCircle.continuous_mk' (1:ℝ)).comp
  have hq : Continuous sineInverse := Real.continuous_arcsin.div_const _
  by_cases h : i.2 = true
  · simpa only [if_pos h] using hq
  · simpa only [if_neg h] using continuous_const.sub hq

theorem initialArc_phaseAtLevel_spec {δ τ r : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel)
    (hr : r∈Ioo (initialLevel i.1 τ-δ) (initialLevel i.1 τ+δ)) :
    initialArc_phaseAtLevel i r∈initialArc δ τ i ∧ BaseSine.sine (initialArc_phaseAtLevel i r)=r := by
  obtain ⟨p,a⟩ := i
  have hL : |initialLevel p τ-δ| < 1 := initialEndpointLevel_abs_lt_one hδ₀ hδ₁ hτ (p,true) false
  have hR : |initialLevel p τ+δ| < 1 := initialEndpointLevel_abs_lt_one hδ₀ hδ₁ hτ (p,true) true
  have h : |r| < 1 := abs_lt.mpr ⟨(abs_lt.mp hL).1.trans hr.1,hr.2.trans (abs_lt.mp hR).2⟩
  have hl := sineInverse_lt_sineInverse (abs_lt.mp hL).1.le (abs_lt.mp h).2.le hr.1
  have hR' := sineInverse_lt_sineInverse (abs_lt.mp h).1.le (abs_lt.mp hR).2.le hr.2
  cases a
  · let u := 1/2-sineInverse r
    refine ⟨⟨u,⟨sub_lt_sub_left hR' _, sub_lt_sub_left hl _⟩,rfl⟩,?_⟩
    change BaseSine.sine (u:UnitAddCircle)=r
    rw [BaseSine.sine_coe,show 2*Real.pi*u=Real.pi-2*Real.pi*sineInverse r by dsimp [u]; ring,
      Real.sin_pi_sub,sineInverse_sin h]
  · refine ⟨⟨sineInverse r,⟨hl,hR'⟩,rfl⟩,?_⟩
    change BaseSine.sine (sineInverse r:UnitAddCircle)=r
    rw [BaseSine.sine_coe,sineInverse_sin h]

theorem initialArc_real_branch {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16) (hτ : τ∈initialTwistWindow)
    (i : InitialArcLabel) {θ : UnitAddCircle} (h : θ∈initialArc δ τ i) :
    ∃ u : ℝ, (u:UnitAddCircle)=θ ∧
      (if i.2 = true then u∈Ioo (-1/4:ℝ) (1/4) else u∈Ioo (1/4:ℝ) (3/4)) := by
  obtain ⟨u,hu,he⟩ := h
  have hL := initialEndpoint_quadrant hδ₀ hδ₁ hτ i false
  have hR := initialEndpoint_quadrant hδ₀ hδ₁ hτ i true
  have h' : u∈Ioo (quadrantStart i) (quadrantStart i+1/4) :=
    ⟨hL.1.trans hu.1,hu.2.trans hR.2⟩
  refine ⟨u,he,?_⟩
  obtain ⟨p,a⟩ := i
  cases p <;> cases a <;> simp only [quadrantStart] at h' <;>
    simp only [if_pos,if_neg,Bool.false_ne_true] <;> exact ⟨by linarith [h'.1],by linarith [h'.2]⟩

/-- Each sine level in a band has precisely one phase in each of its
two actual inverse arcs. -/
theorem initialArc_existsUnique_sine {δ τ y : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel)
    (hy : y∈Ioo (initialLevel i.1 τ-δ) (initialLevel i.1 τ+δ)) :
    ∃! θ : UnitAddCircle, θ∈initialArc δ τ i ∧ BaseSine.sine θ=y := by
  obtain ⟨p,a⟩ := i
  let l := initialLevel p τ-δ
  let r := initialLevel p τ+δ
  have hL : |l| < 1 := initialEndpointLevel_abs_lt_one hδ₀ hδ₁ hτ (p,true) false
  have hR : |r| < 1 := initialEndpointLevel_abs_lt_one hδ₀ hδ₁ hτ (p,true) true
  have hY : |y| < 1 := abs_lt.mpr ⟨((abs_lt.mp hL).1).trans hy.1, hy.2.trans (abs_lt.mp hR).2⟩
  have hl := sineInverse_lt_sineInverse (abs_lt.mp hL).1.le (abs_lt.mp hY).2.le hy.1
  have hr := sineInverse_lt_sineInverse (abs_lt.mp hY).1.le (abs_lt.mp hR).2.le hy.2
  have hl' := sineInverse_mem_quarter hL
  have hr' := sineInverse_mem_quarter hR
  have hy' := sineInverse_mem_quarter hY
  cases a
  · let u := 1/2-sineInverse y
    have hsin (v : ℝ) : Real.sin (2*Real.pi*v)=Real.sin (2*Real.pi*(1/2-v)) := by
      rw [show 2*Real.pi*(1/2-v)=Real.pi-2*Real.pi*v by ring,Real.sin_pi_sub]
    have hu : BaseSine.sine (u:UnitAddCircle)=y := by
      rw [BaseSine.sine_coe,hsin,show 1/2-u=sineInverse y by dsimp [u]; ring,sineInverse_sin hY]
    refine ⟨(u:UnitAddCircle),⟨⟨u,?_ ,rfl⟩,hu⟩,?_⟩
    · change u∈Ioo (1/2-sineInverse r) (1/2-sineInverse l)
      exact ⟨sub_lt_sub_left hr _, sub_lt_sub_left hl _⟩
    · rintro θ ⟨⟨v,hv,rfl⟩,hs⟩
      change v∈Ioo (1/2-sineInverse r) (1/2-sineInverse l) at hv
      have hv' : 1/2-v∈Icc (-1/4:ℝ) (1/4) := ⟨by linarith [hv.2,hl'.1],by linarith [hv.1,hr'.2]⟩
      have he : Real.sin (2*Real.pi*(1/2-v))=Real.sin (2*Real.pi*sineInverse y) := by
        rw [← hsin,sineInverse_sin hY]
        simpa only [BaseSine.sine_coe] using hs
      have hx := sine_half_mono.injOn hv' (Ioo_subset_Icc_self hy') he
      exact congrArg (fun x : ℝ => (x:UnitAddCircle)) (show v=u by dsimp [u]; linarith)
  · let u := sineInverse y
    have hu : BaseSine.sine (u:UnitAddCircle)=y := by rw [BaseSine.sine_coe]; exact sineInverse_sin hY
    refine ⟨(u:UnitAddCircle),⟨⟨u,?_ ,rfl⟩,hu⟩,?_⟩
    · exact ⟨hl,hr⟩
    · rintro θ ⟨⟨v,hv,rfl⟩,hs⟩
      change v∈Ioo (sineInverse l) (sineInverse r) at hv
      have hv' : v∈Icc (-1/4:ℝ) (1/4) := ⟨hl'.1.le.trans hv.1.le,hv.2.le.trans hr'.2.le⟩
      have he : Real.sin (2*Real.pi*v)=Real.sin (2*Real.pi*u) := by
        rw [show Real.sin (2*Real.pi*u)=y from sineInverse_sin hY]
        simpa only [BaseSine.sine_coe] using hs
      exact congrArg (fun x : ℝ => (x:UnitAddCircle)) (sine_half_mono.injOn hv' (Ioo_subset_Icc_self hy') he)

theorem initialArc_connectedComponentIn {b τ : ℝ} (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (i : InitialArcLabel) {θ : UnitAddCircle} (hx : θ∈initialArc (initialBandRadius b) τ i) :
    connectedComponentIn (firstCritical b τ) θ = initialArc (initialBandRadius b) τ i := by
  let δ := initialBandRadius b
  let U := initialArc δ τ i
  let V := ⋃ j : {j : InitialArcLabel // j≠i}, initialArc δ τ j.1
  have hδ := initialBandRadius_pos_le hb
  have hU := initialArc_nonempty_open_connected hδ.1 hδ.2 hτ i
  have hV : IsOpen V := isOpen_iUnion
    (fun j => (initialArc_nonempty_open_connected hδ.1 hδ.2 hτ j.1).2.1)
  have hd : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    exact Set.disjoint_left.mp (initialArc_pairwise_disjoint hδ.1.le hδ.2 hτ (Ne.symm j.2)) hx hj
  have hcover : firstCritical b τ ⊆ U∪V := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((firstCritical_four_arcs b τ hb hτ) ▸ hx)
    by_cases hji : j=i
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
  have hsub : U ⊆ firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact subset_iUnion (fun j => initialArc (initialBandRadius b) τ j) i
  exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union hU.2.1 hV hd
    ((connectedComponentIn_subset _ _).trans hcover) ⟨θ,mem_connectedComponentIn (hsub hx),hx⟩)
    (hU.2.2.2.subset_connectedComponentIn hx hsub)

#print axioms firstCritical_four_arcs
#print axioms initialArc_nonempty_open_connected
#print axioms initialArc_pairwise_disjoint
#print axioms initialArc_existsUnique_sine
#print axioms initialArc_connectedComponentIn

end
end AutonomousStrange.BaseProjective
