import NT.Geometry.AsymptoticArea.Comparison

open Real Set Filter GromovVisual
open scoped Topology BigOperators

namespace GromovArea
noncomputable section

def radial (b : ℝ) (z : ℝ → ℝ) : Set Vec := {x | ∃ r≥b, x∈circleAt r (z r)}
def planePatch (s : ℝ) : Set Vec := radial 0 (fun _ => s)

def W (a b₁ b₂ : ℝ) : Set Vec :=
  ((planePatch (-a) ∪ planePatch a) ∪ sphereCat a b₁) ∪ sphereCat a b₂

def V (a : ℝ) : Set Vec := idealCircle (N (-a)) ∪ idealCircle (N a)

def center (a : ℝ) : Vec := X 0 a 0

def disks {a b₁ b₂ R : ℝ} (_D : Cuts a b₁ b₂ R) : Set Vec :=
  (planePatch (-a) ∪ planePatch a) ∩ closedBall (center a) R

def sideBand {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R) (u : Bool) : Set Vec :=
  band (D.c₁ u).r (D.c₂ u).r (zEnd a b₁ u (D.c₁ u).r) (zEnd a b₂ u (D.c₂ u).r)

def bandEdges {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R) (u : Bool) : Set Vec :=
  endpoints (D.c₁ u).r (D.c₂ u).r (zEnd a b₁ u (D.c₁ u).r) (zEnd a b₂ u (D.c₂ u).r)

def competitor {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R) : Set Vec :=
  (disks D ∪ sideBand D false) ∪ sideBand D true

theorem sphereCat_decomp (a b : ℝ) :
    sphereCat a b = radial b (zEnd a b false) ∪ radial b (zEnd a b true) := by
  ext x
  constructor
  · rintro ⟨r,hr,u,θ,h⟩
    cases u
    · exact Or.inl ⟨r,hr,θ,h⟩
    · exact Or.inr ⟨r,hr,θ,h⟩
  · rintro (⟨r,hr,θ,h⟩ | ⟨r,hr,θ,h⟩)
    · exact ⟨r,hr,false,θ,h⟩
    · exact ⟨r,hr,true,θ,h⟩

theorem exact_boundary {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R) :
    W a b₁ b₂ ∩ sphere (center a) R =
      ((circleAt (D.p false).r (-a) ∪ circleAt (D.p true).r a) ∪ bandEdges D false) ∪ bandEdges D true := by
  unfold W center planePatch bandEdges
  rw [sphereCat_decomp,sphereCat_decomp]
  simp only [union_inter_distrib_right]
  have hp₀ : radial 0 (fun _ => -a) ∩ sphere (X 0 a 0) R = circleAt (D.p false).r (-a) :=
    exact_cut_circle (D.p false)
  have hp₁ : radial 0 (fun _ => a) ∩ sphere (X 0 a 0) R = circleAt (D.p true).r a :=
    exact_cut_circle (D.p true)
  have hc {b : ℝ} {z : ℝ → ℝ} (C : Cut a b R z) :
      radial b z ∩ sphere (X 0 a 0) R = circleAt C.r (z C.r) := exact_cut_circle C
  rw [hp₀,hp₁,hc (D.c₁ false),hc (D.c₁ true),hc (D.c₂ false),hc (D.c₂ true),endpoints_eq,endpoints_eq]
  ext x
  simp only [mem_union]
  tauto

theorem competitor_inside {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R) :
    competitor D ⊆ closedBall (center a) R := by
  have h (u : Bool) : sideBand D u ⊆ closedBall (center a) R :=
    band_inside (D.c₁ u).onSphere (D.c₂ u).onSphere
  rintro x ((hd | h0) | h1)
  · exact hd.2
  · exact h false h0
  · exact h true h1

theorem band_distinct {a b₁ b₂ R : ℝ} (hb : 0<b₁) (h₁₂ : b₁<b₂)
    (ha₁ : opening b₁=a) (ha₂ : opening b₂=a) (D : Cuts a b₁ b₂ R) (u : Bool) :
    ((D.c₁ u).r,zEnd a b₁ u (D.c₁ u).r) ≠ ((D.c₂ u).r,zEnd a b₂ u (D.c₂ u).r) := by
  intro h
  let x := X (D.c₁ u).r (zEnd a b₁ u (D.c₁ u).r) 0
  have hx : x ∈ sphereCat a b₁ := ⟨_,(D.c₁ u).admissible,u,0,rfl⟩
  have hy : x ∈ sphereCat a b₂ := by
    refine ⟨_,(D.c₂ u).admissible,u,0,?_⟩
    exact congrArg (fun p : ℝ×ℝ => X p.1 p.2 0) h
  exact Set.disjoint_left.mp (nested_disjoint hb h₁₂ ha₁ ha₂) hx hy

theorem plane_cat_disjoint {a b : ℝ} (hb : 0<b) (ha : opening b=a) (u : Bool) :
    Disjoint (planePatch (planeZ a u)) (sphereCat a b) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨r,hr,θ,h⟩ ⟨q,hq,v,φ,h'⟩
  have he := (X_meridian_inj hr (hb.le.trans hq) (h.symm.trans h')).2
  have hB := zEnd_bounds hb hq ha v
  cases u <;> simp [planeZ] at he <;> linarith only [hB.1,hB.2,he]

theorem planes_disjoint {a : ℝ} (ha : 0<a) : Disjoint (planePatch (-a)) (planePatch a) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨r,hr,θ,h⟩ ⟨q,hq,φ,h'⟩
  have he := (X_meridian_inj hr hq (h.symm.trans h')).2
  linarith only [ha,he]

theorem center_mem {a b₁ b₂ : ℝ} : center a ∈ W a b₁ b₂ :=
  Or.inl (Or.inl (Or.inr ⟨0,le_rfl,0,rfl⟩))

/-- Primitive geometric identifications for the standard hyperbolic
metric, its projective compactification, and its induced areas.
The cut locations, annulus endpoints, inclusion in the ball, and
asymptotic area comparison do not occur in these hypotheses. -/
structure Geometry where
  area : Set Vec → ℝ
  minimal : Set Vec → Prop
  smooth : Set Vec → Prop
  ideal : Set Vec → Set Vec
  smoothIdeal : Set Vec → Prop
  coneAsymptotic : Set Vec → Set Vec → Prop
  spansIdeal : Set Vec → Set Vec → Prop
  spansCut : Set Vec → Set Vec → Prop
  plane_geom : ∀ s, IsClosed (planePatch s) ∧ smooth (planePatch s) ∧ minimal (planePatch s)
  cat_geom : ∀ b>0, ∀ a, opening b=a →
    IsClosed (sphereCat a b) ∧ smooth (sphereCat a b) ∧ minimal (sphereCat a b)
  unionSmooth : ∀ S T, IsClosed S → IsClosed T → Disjoint S T →
    smooth S → smooth T → smooth (S∪T)
  unionMinimal : ∀ S T, minimal S → minimal T → minimal (S∪T)
  ideal_plane : ∀ s, ideal (planePatch s) = idealCircle (N s)
  ideal_cat : ∀ b>0, ∀ a, opening b=a → ideal (sphereCat a b)=V a
  ideal_union : ∀ S T, ideal (S∪T)=ideal S∪ideal T
  smooth_ideal : ∀ a>0, smoothIdeal (V a)
  span_disks : ∀ a>0, ∀ S, planePatch (-a) ∪ planePatch a ⊆ S → spansIdeal S (V a)
  cone_from_fermi : ∀ a>0, ∀ b₁ b₂, 0<b₁ → 0<b₂ → opening b₁=a → opening b₂=a →
    (Tendsto (fun r => cosh r*tail b₁ r) atTop (𝓝 0)) →
    (Tendsto (fun r => cosh r*tail b₂ r) atTop (𝓝 0)) →
    coneAsymptotic (W a b₁ b₂) (V a)
  finitePiece : Set Vec → Prop
  finite_union : ∀ {S T}, finitePiece S → finitePiece T → finitePiece (S ∪ T)
  area_mono : ∀ {S T}, finitePiece S → finitePiece T → S ⊆ T → area S ≤ area T
  area_union_le : ∀ {S T}, finitePiece S → finitePiece T → area (S∪T) ≤ area S+area T
  area_disjoint_add : ∀ {S T}, finitePiece S → finitePiece T → Disjoint S T →
    area (S∪T)=area S+area T
  disk_finite : ∀ {a R : ℝ} (u : Bool) (_P : Cut a 0 R (fun _ => planeZ a u)),
    finitePiece (planePatch (planeZ a u) ∩ closedBall (center a) R)
  cat_finite : ∀ b>0, ∀ a, opening b=a → ∀ R,
    finitePiece (sphereCat a b ∩ closedBall (center a) R)
  band_finite : ∀ r₁ r₂ z₁ z₂ : ℝ, 0<r₁ → 0<r₂ → (r₁,z₁)≠(r₂,z₂) →
    finitePiece (band r₁ r₂ z₁ z₂)
  disk_area : ∀ {a R : ℝ} (u : Bool) (P : Cut a 0 R (fun _ => planeZ a u)),
    area (planePatch (planeZ a u) ∩ closedBall (center a) R)=planeDiskArea P.r
  cat_area : ∀ b>0, ∀ a, opening b=a → ∀ R (C : ∀ u : Bool, Cut a b R (zEnd a b u)),
    area (sphereCat a b ∩ closedBall (center a) R)=∑ u : Bool, catArcArea b (C u).r
  band_area : ∀ r₁ r₂ z₁ z₂ : ℝ, 0<r₁ → 0<r₂ → (r₁,z₁)≠(r₂,z₂) →
    area (band r₁ r₂ z₁ z₂)=bandArea r₁ r₂ z₁ z₂
  cut_span_by_disk_band : ∀ {a b₁ b₂ R : ℝ} (D : Cuts a b₁ b₂ R),
    0<R → 0<(D.p false).r → 0<(D.p true).r →
    (∀ u : Bool, 0<(D.c₁ u).r ∧ 0<(D.c₂ u).r ∧
      ((D.c₁ u).r,zEnd a b₁ u (D.c₁ u).r)≠((D.c₂ u).r,zEnd a b₂ u (D.c₂ u).r)) →
    spansCut (competitor D)
      (((circleAt (D.p false).r (-a) ∪ circleAt (D.p true).r a) ∪ bandEdges D false) ∪ bandEdges D true)

theorem Geometry.cat_components {a b₁ b₂ : ℝ} (G : Geometry) (ha : 0<a)
    (hb : 0<b₁) (h₁₂ : b₁<b₂) (ha₁ : opening b₁=a) (ha₂ : opening b₂=a) :
    IsClosed (W a b₁ b₂) ∧ G.smooth (W a b₁ b₂) ∧ G.minimal (W a b₁ b₂) ∧
    G.ideal (W a b₁ b₂)=V a ∧ G.smoothIdeal (V a) ∧ G.spansIdeal (W a b₁ b₂) (V a) ∧
    G.coneAsymptotic (W a b₁ b₂) (V a) := by
  have hb₂ := hb.trans h₁₂
  obtain ⟨hP₁,sP₁,mP₁⟩ := G.plane_geom (-a)
  obtain ⟨hP₂,sP₂,mP₂⟩ := G.plane_geom a
  obtain ⟨hC₁,sC₁,mC₁⟩ := G.cat_geom b₁ hb a ha₁
  obtain ⟨hC₂,sC₂,mC₂⟩ := G.cat_geom b₂ hb₂ a ha₂
  have hA := hP₁.union hP₂
  have da : Disjoint (planePatch (-a) ∪ planePatch a) (sphereCat a b₁) :=
    disjoint_union_left.mpr ⟨plane_cat_disjoint hb ha₁ false,plane_cat_disjoint hb ha₁ true⟩
  have db : Disjoint ((planePatch (-a) ∪ planePatch a) ∪ sphereCat a b₁) (sphereCat a b₂) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨plane_cat_disjoint hb₂ ha₂ false,plane_cat_disjoint hb₂ ha₂ true⟩,
      nested_disjoint hb h₁₂ ha₁ ha₂⟩
  have hS := G.unionSmooth _ _ hP₁ hP₂ (planes_disjoint ha) sP₁ sP₂
  have hSm := G.unionSmooth _ _ hA hC₁ da hS sC₁
  refine ⟨(hA.union hC₁).union hC₂,G.unionSmooth _ _ (hA.union hC₁) hC₂ db hSm sC₂,
    G.unionMinimal _ _ (G.unionMinimal _ _ (G.unionMinimal _ _ mP₁ mP₂) mC₁) mC₂,
    ?_,G.smooth_ideal a ha,G.span_disks a ha _ (subset_union_left.trans subset_union_left),
    G.cone_from_fermi a ha b₁ b₂ hb hb₂ ha₁ ha₂
      (scaled_tail_tends_zero hb (speed_integrable hb.le))
      (scaled_tail_tends_zero hb₂ (speed_integrable hb₂.le))⟩
  simp [W,G.ideal_union,G.ideal_plane,G.ideal_cat b₁ hb a ha₁,G.ideal_cat b₂ hb₂ a ha₂,V]

theorem Geometry.dens_sum {a b₁ b₂ R : ℝ} (G : Geometry) (ha : 0<a)
    (hb : 0<b₁) (h₁₂ : b₁<b₂) (ha₁ : opening b₁=a) (ha₂ : opening b₂=a)
    (D : Cuts a b₁ b₂ R) :
    G.area (W a b₁ b₂ ∩ closedBall (center a) R)=planeTotal a R+lossQty D := by
  have hb₂ := hb.trans h₁₂
  have h₀ := G.disk_area false (D.p false)
  have h₁ := G.disk_area true (D.p true)
  change G.area (planePatch (-a) ∩ closedBall (center a) R)=_ at h₀
  change G.area (planePatch a ∩ closedBall (center a) R)=_ at h₁
  have hC₁ := G.cat_area b₁ hb a ha₁ R D.c₁
  have hC₂ := G.cat_area b₂ hb₂ a ha₂ R D.c₂
  let B := closedBall (center a) R
  have da : Disjoint (planePatch (-a) ∪ planePatch a) (sphereCat a b₁) :=
    disjoint_union_left.mpr ⟨plane_cat_disjoint hb ha₁ false,plane_cat_disjoint hb ha₁ true⟩
  have db : Disjoint ((planePatch (-a) ∪ planePatch a) ∪ sphereCat a b₁) (sphereCat a b₂) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨plane_cat_disjoint hb₂ ha₂ false,plane_cat_disjoint hb₂ ha₂ true⟩,nested_disjoint hb h₁₂ ha₁ ha₂⟩
  have f₀ := G.disk_finite false (D.p false)
  have f₁ := G.disk_finite true (D.p true)
  have fC₁ := G.cat_finite b₁ hb a ha₁ R
  have fC₂ := G.cat_finite b₂ hb₂ a ha₂ R
  have F {S T : Set Vec} (hS : G.finitePiece (S∩B)) (hT : G.finitePiece (T∩B)) :
      G.finitePiece ((S∪T)∩B) := by
    rw [union_inter_distrib_right]
    exact G.finite_union hS hT
  have cut {S T : Set Vec} (hd : Disjoint S T) (hS : G.finitePiece (S∩B))
      (hT : G.finitePiece (T∩B)) :
      G.area ((S∪T)∩B)=G.area (S∩B)+G.area (T∩B) := by
    rw [union_inter_distrib_right,G.area_disjoint_add hS hT (hd.mono inter_subset_left inter_subset_left)]
  have hp := plane_total_exact D
  simp only [Fintype.sum_bool] at hp
  rw [W,cut db (F (F f₀ f₁) fC₁) fC₂,cut da (F f₀ f₁) fC₁,
    cut (planes_disjoint ha) f₀ f₁]
  dsimp only [B]
  rw [h₀,h₁,hC₁,hC₂,lossQty]
  linarith only [hp]

theorem Geometry.competitor_est {a b₁ b₂ R : ℝ} (G : Geometry) (ha : 0<a)
    (hb : 0<b₁) (h₁₂ : b₁<b₂) (ha₁ : opening b₁=a) (ha₂ : opening b₂=a)
    (D : Cuts a b₁ b₂ R) (hR : 2*a<R) :
    G.spansCut (competitor D) (W a b₁ b₂ ∩ sphere (center a) R) ∧
    planeTotal a R ≤ G.area (competitor D) ∧
    G.area (competitor D) ≤ planeTotal a R+bandQty D := by
  have hb₂ := hb.trans h₁₂
  have pos (u : Bool) : 0<(D.c₁ u).r ∧ 0<(D.c₂ u).r ∧
      ((D.c₁ u).r,zEnd a b₁ u (D.c₁ u).r)≠((D.c₂ u).r,zEnd a b₂ u (D.c₂ u).r) :=
    ⟨hb.trans_le (D.c₁ u).admissible,hb₂.trans_le (D.c₂ u).admissible,
      band_distinct hb h₁₂ ha₁ ha₂ D u⟩
  have f₀ := G.disk_finite false (D.p false)
  have f₁ := G.disk_finite true (D.p true)
  have diskF : G.finitePiece (disks D) := by
    unfold disks
    rw [union_inter_distrib_right]
    exact G.finite_union f₀ f₁
  have disk : G.area (disks D)=planeTotal a R := by
    have h := plane_total_exact D
    simp only [Fintype.sum_bool] at h
    have h₀ := G.disk_area false (D.p false)
    have h₁ := G.disk_area true (D.p true)
    change G.area (planePatch (-a) ∩ closedBall (center a) R)=_ at h₀
    change G.area (planePatch a ∩ closedBall (center a) R)=_ at h₁
    have he : G.area (planePatch (-a) ∩ closedBall (center a) R ∪
      planePatch a ∩ closedBall (center a) R)=_ :=
      G.area_disjoint_add f₀ f₁ ((planes_disjoint ha).mono inter_subset_left inter_subset_left)
    rw [disks,union_inter_distrib_right,he,h₀,h₁]
    linarith only [h]
  have fBand (u : Bool) : G.finitePiece (sideBand D u) :=
    G.band_finite _ _ _ _ (pos u).1 (pos u).2.1 (pos u).2.2
  have hBand (u : Bool) : G.area (sideBand D u)=annulusQty D u :=
    G.band_area _ _ _ _ (pos u).1 (pos u).2.1 (pos u).2.2
  have hR₀ : 0<R := by linarith
  have hPL (u : Bool) : 0 < (D.p u).r := (sub_pos.mpr hR).trans_le (D.p u).lower
  refine ⟨?_,disk ▸ G.area_mono diskF (G.finite_union (G.finite_union diskF (fBand false)) (fBand true))
    (subset_union_left.trans subset_union_left : disks D ⊆ competitor D),?_⟩
  · rw [exact_boundary D]
    exact G.cut_span_by_disk_band D hR₀ (hPL false) (hPL true) pos
  · have h := (G.area_union_le (G.finite_union diskF (fBand false)) (fBand true)).trans
      (add_le_add (G.area_union_le diskF (fBand false)) (le_refl _))
    rw [disk,hBand false,hBand true] at h
    simp only [bandQty,Fintype.sum_bool]
    exact h.trans_eq (by ring)

#print axioms exact_boundary
#print axioms Geometry.dens_sum

end
end GromovArea
