import NT.MathematicalPhysics.KitaevSquares.SignedTest
import NT.MathematicalPhysics.KitaevSquares.Square

namespace LocalSquares

open Finset

abbrev Config := Finset Site

def zeroSpin {m : ℕ} : Spin m := fun _=>false

def sample (k : ℕ) (s : Spin (width k)) : Config :=
  (univ.filter fun v=>s v=true).image (embedded k)

theorem mem_sample {k : ℕ} {s : Spin (width k)} {x : Site} :
    x∈sample k s ↔ ∃ v : V (width k), s v=true ∧ embedded k v=x := by
  simp [sample]

theorem sample_at {k : ℕ} (s : Spin (width k)) (v : V (width k)) :
    embedded k v∈sample k s ↔ s v=true := by
  rw [mem_sample]
  constructor
  · rintro ⟨w,hw,h⟩
    rwa [embedded_injective k h] at hw
  · exact fun h=>⟨v,h,rfl⟩

theorem sample_card_le (k : ℕ) (s : Spin (width k)) : (sample k s).card≤12*width k := by
  unfold sample
  exact card_image_le.trans ((card_filter_le _ _).trans (by simp))

def restrictBall (j : Site) (r : ℕ) (F : Config) : Config :=
  F.filter (fun x=>cheb j x≤r)

theorem restrictBall_subset (j : Site) (r : ℕ) (F : Config) : restrictBall j r F ⊆ F :=
  filter_subset _ _

theorem restrictBall_arc_eq {k : ℕ} {j : Site} {r : ℕ} {a b : Spin (width k)}
    {t : V (width k)} {l : ℕ}
    (hArc : ∀ v : V (width k), cheb j (embedded k v)≤r → v∈arcVertices t l)
    (hEq : ∀ v∈arcVertices t l, a v=b v) :
    restrictBall j r (sample k a)=restrictBall j r (sample k b) := by
  ext x
  simp only [restrictBall,mem_filter]
  constructor
  · rintro ⟨hx,hj⟩
    obtain ⟨v,hv,rfl⟩ := mem_sample.mp hx
    exact ⟨(sample_at b v).mpr ((hEq v (hArc v hj)).symm.trans hv),hj⟩
  · rintro ⟨hx,hj⟩
    obtain ⟨v,hv,rfl⟩ := mem_sample.mp hx
    exact ⟨(sample_at a v).mpr ((hEq v (hArc v hj)).trans hv),hj⟩

/-- A necessary condition on the norm of an annihilating operator applied
to each finite spin-flip basis vector. Only one exponent is used. -/
structure Profile where
  amplitude : Site → Config → ℝ
  nonneg : ∀ j F, 0≤amplitude j F
  vacuum : ∀ j, amplitude j ∅=0
  C : ℝ
  c_nonneg : 0≤C
  locality : ∀ j x F, x∉F →
    |amplitude j (insert x F)-amplitude j F|≤C/(1+(cheb j x:ℝ))^8

namespace Profile

theorem boundedInsert (A : Profile) {j x : Site} (F : Config) {b : ℝ}
    (h : A.C/(1+(cheb j x:ℝ))^8≤b) :
    |A.amplitude j (insert x F)-A.amplitude j F|≤b := by
  by_cases hx : x∈F
  · rw [insert_eq_of_mem hx,sub_self,abs_zero]
    exact (div_nonneg A.c_nonneg (by positivity) : 0≤A.C/(1+(cheb j x:ℝ))^8).trans h
  · exact (A.locality j x F hx).trans h

theorem addSites (A : Profile) (j : Site) (B E : Config) {b : ℝ}
    (h : ∀ x∈E, A.C/(1+(cheb j x:ℝ))^8≤b) :
    |A.amplitude j (E∪B)-A.amplitude j B| ≤ (E.card:ℝ)*b := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert x E hx ih =>
    have h₁ := A.boundedInsert (E∪B) (h x (mem_insert_self _ _))
    have h₂ := ih (fun y hy=>h y (mem_insert_of_mem hy))
    rw [insert_union]
    rw [show A.amplitude j (insert x (E∪B))-A.amplitude j B =
      (A.amplitude j (insert x (E∪B))-A.amplitude j (E∪B))+
        (A.amplitude j (E∪B)-A.amplitude j B) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by simp [card_insert_of_notMem hx]; ring_nf; rfl))

theorem subsetError (A : Profile) (j : Site) {B F : Config} (hB : B⊆F) {b : ℝ}
    (h : ∀ x∈F\B, A.C/(1+(cheb j x:ℝ))^8≤b) :
    |A.amplitude j F-A.amplitude j B|≤((F\B).card:ℝ)*b := by
  have hr : (F\B)∪B=F := sdiff_union_of_subset hB
  simpa only [hr] using A.addSites j B (F\B) h

theorem amplitudeBound (A : Profile) (j : Site) (F : Config) {b : ℝ}
    (h : ∀ x∈F, A.C/(1+(cheb j x:ℝ))^8≤b) :
    A.amplitude j F≤(F.card:ℝ)*b := by
  simpa only [union_empty,A.vacuum,sub_zero,abs_of_nonneg (A.nonneg j F)] using
    A.addSites j ∅ F h

theorem trivialAmplitude (A : Profile) (j : Site) (F : Config) :
    A.amplitude j F≤(F.card:ℝ)*A.C := by
  apply A.amplitudeBound
  intro x _
  have hc : (1:ℝ)≤(1+(cheb j x:ℝ))^8 := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [A.c_nonneg])

def radius (k : ℕ) : ℕ := 10*(k+1)

theorem radius_width (k : ℕ) : width k=10*radius k := by unfold width radius; omega

def samplePower (A : Profile) (k : ℕ) (j : Site) (s : Spin (width k)) : ℝ :=
  (A.amplitude j (sample k s))^2

def shortPower (A : Profile) (k : ℕ) (j : Site) (s : Spin (width k)) : ℝ :=
  (A.amplitude j (restrictBall j (radius k) (sample k s)))^2

def cap (A : Profile) (k : ℕ) : ℝ := (12*(width k:ℝ))*A.C

theorem cap_nonneg (A : Profile) (k : ℕ) : 0≤A.cap k :=
  mul_nonneg (by positivity) A.c_nonneg

theorem sample_amp_bound (A : Profile) (k : ℕ) (j : Site) (s : Spin (width k))
    {F : Config} (hF : F⊆sample k s) :
    A.amplitude j F≤A.cap k := by
  refine (A.trivialAmplitude j F).trans (mul_le_mul_of_nonneg_right ?_ A.c_nonneg)
  have h := (card_le_card hF).trans (sample_card_le k s)
  exact_mod_cast h

theorem short_nonneg (A : Profile) (k : ℕ) (j : Site) : 0≤signedTest (A.shortPower k j) := by
  have hr : 0 < radius k := by unfold radius; omega
  obtain ⟨t,ht⟩ := embedded_ball_arc k j (radius k) (by rw [radius_width]; omega)
  apply signedTest_nonneg _ t (8*radius k) (by rw [radius_width]; omega)
  · intro a b h
    simp only [shortPower,restrictBall_arc_eq ht h]
  · intro a
    exact sq_nonneg _

theorem one_plus_pow_le {a b : ℕ} (h : a≤b) :
    (1+(a:ℝ))^8≤(1+(b:ℝ))^8 := by gcongr

theorem sample_amp_error (A : Profile) (k : ℕ) (j : Site) (s : Spin (width k)) :
    |A.amplitude j (sample k s)-A.amplitude j (restrictBall j (radius k) (sample k s))| ≤
      A.cap k/(1+(radius k:ℝ))^8 := by
  let f := sample k s
  let b := restrictBall j (radius k) f
  have he := A.subsetError j (restrictBall_subset j (radius k) f)
    (b:=A.C/(1+(radius k:ℝ))^8) (fun x hx=>?_ )
  · refine he.trans ?_
    have hs : (((f\b).card:ℕ):ℝ)≤12*(width k:ℝ) := by
      exact_mod_cast (card_le_card (sdiff_subset (s:=f) (t:=b))).trans (sample_card_le k s)
    exact (mul_le_mul_of_nonneg_right hs (by positivity [A.c_nonneg])).trans (by rw [cap,mul_div_assoc])
  · have hx' := mem_sdiff.mp hx
    have hq : radius k≤cheb j x := by
      have hn : ¬ cheb j x≤radius k := fun h=>hx'.2 (mem_filter.mpr ⟨hx'.1,h⟩)
      omega
    exact div_le_div_of_nonneg_left A.c_nonneg (by positivity) (one_plus_pow_le hq)

theorem near_signed_lower (A : Profile) (k : ℕ) (j : Site) :
    -(4*(A.cap k)^2/(1+(radius k:ℝ))^8)≤signedTest (A.samplePower k j) := by
  have h (s : Spin (width k)) : |A.samplePower k j s-A.shortPower k j s| ≤
      2*(A.cap k)^2/(1+(radius k:ℝ))^8 := by
    let x := A.amplitude j (sample k s)
    let y := A.amplitude j (restrictBall j (radius k) (sample k s))
    have hx : x≤A.cap k := A.sample_amp_bound k j s (by exact subset_refl _)
    have hy : y≤A.cap k := A.sample_amp_bound k j s (restrictBall_subset _ _ _)
    have hn : 0≤x+y := add_nonneg (A.nonneg _ _) (A.nonneg _ _)
    change |x^2-y^2|≤_
    rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul,abs_of_nonneg hn]
    have hg := A.sample_amp_error k j s
    change |x-y|≤_ at hg
    refine (mul_le_mul hg (show x+y≤2*A.cap k by linarith) hn (div_nonneg (A.cap_nonneg k) (by positivity))).trans ?_
    ring_nf
    rfl
  have hp := abs_le.mp (signedTest_bound h)
  rw [signedTest_sub] at hp
  have hn := A.short_nonneg k j
  have he : 2*(2*(A.cap k)^2/(1+(radius k:ℝ))^8) =
      4*(A.cap k)^2/(1+(radius k:ℝ))^8 := by ring
  rw [he] at hp
  linarith only [hp.1,hn]

#print axioms short_nonneg
#print axioms near_signed_lower

end Profile
end LocalSquares
