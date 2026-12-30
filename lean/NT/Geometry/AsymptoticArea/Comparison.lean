import NT.Geometry.AsymptoticArea.AreaIntegral

open Real Set Filter Finset GromovVisual
open scoped Topology BigOperators

namespace GromovArea
noncomputable section

structure Cuts (a b₁ b₂ R : ℝ) where
  p : ∀ u : Bool, Cut a 0 R (fun _ => planeZ a u)
  c₁ : ∀ u : Bool, Cut a b₁ R (zEnd a b₁ u)
  c₂ : ∀ u : Bool, Cut a b₂ R (zEnd a b₂ u)

theorem cuts_eventually {a b₁ b₂ : ℝ} (ha : 0<a) (h₁ : 0<b₁) (h₂ : 0<b₂)
    (hA₁ : opening b₁=a) (hA₂ : opening b₂=a) :
    ∀ᶠ R : ℝ in atTop, Nonempty (Cuts a b₁ b₂ R) := by
  filter_upwards [(plane_end_data ha false).cut,(plane_end_data ha true).cut,
    (cat_end_data h₁ hA₁ false).cut,(cat_end_data h₁ hA₁ true).cut,
    (cat_end_data h₂ hA₂ false).cut,(cat_end_data h₂ hA₂ true).cut]
    with R p0 p1 c10 c11 c20 c21
  obtain ⟨p0⟩ := p0
  obtain ⟨p1⟩ := p1
  obtain ⟨c10⟩ := c10
  obtain ⟨c11⟩ := c11
  obtain ⟨c20⟩ := c20
  obtain ⟨c21⟩ := c21
  exact ⟨⟨fun u => by cases u; exact p0; exact p1,
    fun u => by cases u; exact c10; exact c11,
    fun u => by cases u; exact c20; exact c21⟩⟩

def planeTotal (a R : ℝ) : ℝ :=
  2*π*((1+1/cosh (2*a))*cosh R-2)

def normal (R : ℝ) : ℝ := planeDiskArea R

theorem plane_cut_exact {a R : ℝ} (up : Bool) (P : Cut a 0 R (fun _ => planeZ a up)) :
    cosh P.r * cosh (planeZ a up-a) = cosh R := by
  have h := (sphere_iff (θ := 0)).mpr P.onSphere
  rwa [shell_axis] at h

theorem plane_total_exact {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R) :
    (∑ u : Bool, planeDiskArea (D.p u).r)=planeTotal a R := by
  have h₀ := plane_cut_exact false (D.p false)
  have h₁ := plane_cut_exact true (D.p true)
  simp [planeZ,show -a-a = -(2*a) by ring,cosh_neg] at h₀ h₁
  have h₀' := (eq_div_iff (cosh_pos (2*a)).ne').mpr h₀
  simp [planeDiskArea,planeTotal,h₀',h₁]
  ring

def annulusQty {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R) (u : Bool) : ℝ :=
  bandArea (D.c₁ u).r (D.c₂ u).r (zEnd a b₁ u (D.c₁ u).r) (zEnd a b₂ u (D.c₂ u).r)

def lossQty {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R) : ℝ :=
  (∑ u : Bool, catArcArea b₁ (D.c₁ u).r) + ∑ u : Bool, catArcArea b₂ (D.c₂ u).r

def bandQty {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R) : ℝ := ∑ u : Bool, annulusQty D u

theorem cut_area_comparison {a b₁ b₂ : ℝ} (ha : 0<a) (h₁ : 0<b₁) (h₂ : 0<b₂) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ᶠ R : ℝ in atTop, ∀ D : Cuts a b₁ b₂ R,
      |planeTotal a R+lossQty D-3*planeTotal a R| ≤ A ∧
      0 ≤ bandQty D ∧ bandQty D ≤ B*exp (-R) := by
  obtain ⟨K₁,hK₁,hK₁'⟩ := tail_fast b₁ h₁
  obtain ⟨K₂,hK₂,hK₂'⟩ := tail_fast b₂ h₂
  obtain ⟨M₁,hM₁,hM₁'⟩ := cat_area_uniform h₁
  obtain ⟨M₂,hM₂,hM₂'⟩ := cat_area_uniform h₂
  let L₁ := K₁*exp (6*a)
  let L₂ := K₂*exp (6*a)
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; positivity
  let T₁ := M₁+2*π*(2*L₁+1)
  let T₂ := M₂+2*π*(2*L₂+1)
  refine ⟨2*T₁+2*T₂,2*(6*π*(L₁+L₂)),by dsimp [T₁,T₂]; positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max (b₁+1) (b₂+1)+2*a)] with R hR D
  have hR₁ : b₁+1 ≤ R-2*a := by linarith only [le_max_left (b₁+1) (b₂+1),hR]
  have hR₂ : b₂+1 ≤ R-2*a := by linarith only [le_max_right (b₁+1) (b₂+1),hR]
  have hR' : 1≤R-2*a := by linarith only [hR₁,h₁]
  have hR₀ : 0≤R := by linarith only [hR',ha]
  have hT (u : Bool) :
      tail b₁ (D.c₁ u).r ≤ L₁*exp (-3*R) ∧ tail b₂ (D.c₂ u).r ≤ L₂*exp (-3*R) :=
    ⟨cutoff_tail hK₁ (D.c₁ u) hR₁ hK₁',cutoff_tail hK₂ (D.c₂ u) hR₂ hK₂'⟩
  have step {b M L : ℝ} (hb : 0<b) (hL : 0≤L) (hM' : ∀ r≥b, |catArcArea b r-2*π*cosh r| ≤ M)
      (u : Bool) (c : Cut a b R (zEnd a b u)) (hTc : tail b c.r ≤ L*exp (-3*R)) :
      |catArcArea b c.r-planeDiskArea (D.p u).r| ≤ M+2*π*(2*L+1) := by
    have hdiff := (cosh_cutoff_diff ⟨hb.le.trans c.admissible,c.upper⟩
      ⟨(D.p u).admissible,(D.p u).upper⟩).trans
      (mul_le_mul_of_nonneg_left ((cutoff_radius_near u hb c (D.p u) hR').trans
        (mul_le_mul_of_nonneg_left hTc (by norm_num))) (exp_pos R).le)
    have hbnd : |cosh c.r-cosh (D.p u).r| ≤ 2*L := by
      apply hdiff.trans
      have he : exp R*(2*(L*exp (-3*R)))= 2*L*exp (-2*R) := by
        rw [← show exp R*exp (-3*R)=exp (-2*R) by rw [← exp_add]; congr 1; ring]
        ring
      rw [he]
      exact mul_le_of_le_one_right (by positivity)
        (by rw [← exp_zero, exp_le_exp]; linarith)
    have he := abs_sub_le (catArcArea b c.r) (2*π*cosh c.r) (planeDiskArea (D.p u).r)
    have hd : |2*π*cosh c.r-planeDiskArea (D.p u).r| ≤ 2*π*(2*L+1) := by
      rw [planeDiskArea,show 2*π*cosh c.r-2*π*(cosh (D.p u).r-1) =
        (2*π)*((cosh c.r-cosh (D.p u).r)+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤2*π)]
      exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (by rw [abs_one]; linarith only [hbnd]))
        (by positivity)
    exact he.trans (add_le_add (hM' _ c.admissible) hd)
  have c₁ (u : Bool) := step h₁ hL₁ hM₁' u (D.c₁ u) (hT u).1
  have c₂ (u : Bool) := step h₂ hL₂ hM₂' u (D.c₂ u) (hT u).2
  have hband (u : Bool) : 0≤annulusQty D u ∧
      annulusQty D u≤6*π*(L₁+L₂)*exp (-R) := by
    have r₁ : (D.c₁ u).r ∈ Icc 0 R := ⟨h₁.le.trans (D.c₁ u).admissible,(D.c₁ u).upper⟩
    have r₂ : (D.c₂ u).r ∈ Icc 0 R := ⟨h₂.le.trans (D.c₂ u).admissible,(D.c₂ u).upper⟩
    have h := cutoff_pair_near u h₁ h₂ (D.c₁ u) (D.c₂ u) (D.p u) hR'
    have h' : tail b₁ (D.c₁ u).r + tail b₂ (D.c₂ u).r ≤ (L₁+L₂)*exp (-3*R) := by
      rw [add_mul]
      exact add_le_add (hT u).1 (hT u).2
    exact ⟨(band_estimate (z₁ := zEnd a b₁ u (D.c₁ u).r)
      (z₂ := zEnd a b₂ u (D.c₂ u).r) r₁ r₂).1,
      band_area_fast hR₀ (add_nonneg hL₁ hL₂) r₁ r₂
        (h.1.trans (mul_le_mul_of_nonneg_left h' (by norm_num))) (h.2.trans h')⟩
  refine ⟨?_,?_,?_⟩
  · rw [← plane_total_exact D]
    simp only [Fintype.sum_bool,lossQty] at *
    have E := abs_add_le
      ((catArcArea b₁ (D.c₁ false).r-planeDiskArea (D.p false).r) +
        (catArcArea b₁ (D.c₁ true).r-planeDiskArea (D.p true).r))
      ((catArcArea b₂ (D.c₂ false).r-planeDiskArea (D.p false).r) +
        (catArcArea b₂ (D.c₂ true).r-planeDiskArea (D.p true).r))
    have E₁ := (abs_add_le _ _).trans (add_le_add (c₁ false) (c₁ true))
    have E₂ := (abs_add_le _ _).trans (add_le_add (c₂ false) (c₂ true))
    have h := E.trans (add_le_add E₁ E₂)
    convert h using 1
    · congr 1
      ring
    · dsimp [T₁,T₂]
      ring
  · exact sum_nonneg fun u _ => (hband u).1
  · simp only [bandQty,Fintype.sum_bool]
    linarith only [(hband false).2,(hband true).2]

#print axioms cut_area_comparison

end
end GromovArea
