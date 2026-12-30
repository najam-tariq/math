import NT.MathematicalPhysics.KitaevSquares.Profile
import NT.MathematicalPhysics.KitaevSquares.LatticeMass

namespace LocalSquares
namespace Profile

open Finset

noncomputable section

theorem radius_one (k : ℕ) : (1:ℝ)≤(radius k:ℝ) := by
  exact_mod_cast (show 1≤radius k by unfold radius; omega)

theorem cap_radius (A : Profile) (k : ℕ) : A.cap k=120*(radius k:ℝ)*A.C := by
  unfold cap
  rw [radius_width]
  push_cast
  ring

theorem far_point_bound (A : Profile) (k : ℕ) (j : Site)
    (hj : 6*width k < cheb j (origin k)) (v : V (width k)) :
    A.C/(1+(cheb j (embedded k v):ℝ))^8 ≤
      16*A.C*shiftedMass k j/(radius k:ℝ)^4 := by
  let p : ℝ := 1+(cheb j (embedded k v):ℝ)
  let q₁ : ℝ := 1+((j.1-(origin k).1).natAbs:ℝ)
  let q₂ : ℝ := 1+((j.2-(origin k).2).natAbs:ℝ)
  let r : ℝ := radius k
  have hp : 0<p := by dsimp [p]; positivity
  have hq₁ : 0<q₁ := by dsimp [q₁]; positivity
  have hq₂ : 0<q₂ := by dsimp [q₂]; positivity
  have hr : 0<r := zero_lt_one.trans_le (radius_one k)
  have ht := cheb_triangle j (embedded k v) (origin k)
  have hb := origin_dist_bound k v
  rw [cheb_symm (origin k)] at hb
  have hR := radius_width k
  have hrp : r≤p := by
    dsimp [p,r]
    have hh : radius k≤cheb j (embedded k v) := by omega
    have hh' : (radius k:ℝ)≤(cheb j (embedded k v):ℝ) := by exact_mod_cast hh
    linarith
  have he : 1+(cheb j (origin k):ℝ)≤2*p := by
    dsimp [p]
    have hh : cheb j (origin k)≤2*cheb j (embedded k v) := by omega
    have hh' : (cheb j (origin k):ℝ)≤2*(cheb j (embedded k v):ℝ) := by exact_mod_cast hh
    linarith
  have h₁ : q₁≤2*p := le_trans (by
    dsimp [q₁]
    exact add_le_add le_rfl (by exact_mod_cast le_max_left _ _)) he
  have h₂ : q₂≤2*p := le_trans (by
    dsimp [q₂]
    exact add_le_add le_rfl (by exact_mod_cast le_max_right _ _)) he
  have hmul : q₁^2*q₂^2*r^4≤16*p^8 := by
    calc
      _ ≤ (2*p)^2*(2*p)^2*p^4 := by gcongr
      _ = _ := by ring
  have heq : shiftedMass k j=1/(q₁^2*q₂^2) := shiftedMass_formula k j
  rw [heq]
  change A.C/p^8≤16*A.C*(1/(q₁^2*q₂^2))/r^4
  rw [show 16*A.C*(1/(q₁^2*q₂^2))/r^4 = (16*A.C)/(q₁^2*q₂^2*r^4) by
    rw [mul_one_div,div_div]]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_le_mul_of_nonneg_left hmul A.c_nonneg
  linarith only [h]

theorem far_amplitude (A : Profile) (k : ℕ) (j : Site)
    (hj : 6*width k < cheb j (origin k)) (s : Spin (width k)) :
    A.amplitude j (sample k s) ≤ 16*(120*A.C)*shiftedMass k j/(radius k:ℝ)^3 := by
  have hB : 0≤16*A.C*shiftedMass k j/(radius k:ℝ)^4 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) A.c_nonneg)
      (shiftedMass_pos k j).le) (by positivity)
  have h := A.amplitudeBound j (sample k s) (fun x hx=>by
    obtain ⟨v,_,rfl⟩ := mem_sample.mp hx
    exact A.far_point_bound k j hj v)
  have hCard : ((sample k s).card:ℝ)≤12*(width k:ℝ) := by exact_mod_cast sample_card_le k s
  refine h.trans ((mul_le_mul_of_nonneg_right hCard hB).trans ?_)
  rw [radius_width]
  push_cast
  have hr : (radius k:ℝ)≠0 := (zero_lt_one.trans_le (radius_one k)).ne'
  field_simp [hr]
  <;> ring_nf
  <;> exact le_rfl

def tailConstant (A : Profile) : ℝ := (4*61^4+512)*(120*A.C)^2

theorem tailConstant_nonneg (A : Profile) : 0≤A.tailConstant := by unfold tailConstant; positivity

theorem near_lower (A : Profile) (k : ℕ) (j : Site)
    (hj : cheb j (origin k)≤6*width k) :
    -(A.tailConstant/(radius k:ℝ)^2*shiftedMass k j) ≤ signedTest (A.samplePower k j) := by
  let r : ℝ := radius k
  let K : ℝ := (120*A.C)^2
  have hr : 0<r := zero_lt_one.trans_le (radius_one k)
  have hk : 0≤K := by dsimp [K]; positivity
  have hNear : 1+(cheb j (origin k):ℝ)≤61*r := by
    rw [radius_width] at hj
    have h : (cheb j (origin k):ℝ)≤6*(10*r) := by
      dsimp [r]
      exact_mod_cast hj
    linarith [radius_one k]
  have hmass := shiftedMass_lower (show 0<61*r by positivity) hNear
  have hCap : (A.cap k)^2=r^2*K := by rw [cap_radius]; dsimp [r,K]; ring
  have he₁ : 4*(A.cap k)^2/(1+r)^8≤4*K/r^6 := by
    rw [hCap]
    calc
      _ ≤ 4*(r^2*K)/r^8 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; linarith)
      _ = _ := by field_simp [hr.ne']
  have he₂ : 4*K/r^6≤(4*61^4*K/r^2)*shiftedMass k j := by
    calc
      _ = (4*61^4*K/r^2)*(1/(61*r)^4) := by field_simp [hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have he₃ : (4*61^4*K/r^2)*shiftedMass k j ≤
      A.tailConstant/(radius k:ℝ)^2*shiftedMass k j := by
    change (4*61^4*K/r^2)*shiftedMass k j ≤ ((4*61^4+512)*K/r^2)*shiftedMass k j
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hk) (sq_nonneg r))
      (shiftedMass_pos k j).le
  have h := A.near_signed_lower k j
  exact (neg_le_neg ((he₁.trans he₂).trans he₃)).trans h

theorem far_lower (A : Profile) (k : ℕ) (j : Site)
    (hj : 6*width k < cheb j (origin k)) :
    -(A.tailConstant/(radius k:ℝ)^2*shiftedMass k j) ≤ signedTest (A.samplePower k j) := by
  let r : ℝ := radius k
  let K : ℝ := (120*A.C)^2
  let w := shiftedMass k j
  have hr : 0<r := zero_lt_one.trans_le (radius_one k)
  have hk : 0≤K := by dsimp [K]; positivity
  have hw : 0<w := shiftedMass_pos k j
  have hw' : w≤1 := shiftedMass_le_one k j
  have hSq (s : Spin (width k)) : |A.samplePower k j s|≤256*K*w/r^6 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have ha := A.far_amplitude k j hj s
    unfold samplePower
    calc
      _ ≤ (16*(120*A.C)*w/r^3)^2 := (sq_le_sq₀ (A.nonneg _ _) (by positivity [A.c_nonneg])).mpr ha
      _ = 256*K*w^2/r^6 := by dsimp [K]; ring
      _ ≤ _ := by
        have hww : w^2≤w := by nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hw')]
        gcongr
  have hb := (abs_le.mp (signedTest_bound hSq)).1
  have hFrac : 2*(256*K*w/r^6) ≤ A.tailConstant/(radius k:ℝ)^2*shiftedMass k j := by
    calc
      _ = 512*K/r^6*w := by ring
      _ ≤ 512*K/r^2*w := by
        have hh : r^2≤r^6 := pow_le_pow_right₀ (radius_one k) (by decide)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hk) (by positivity) hh) hw.le
      _ ≤ _ := by
        change (512*K/r^2)*w≤((4*61^4+512)*K/r^2)*w
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hk) (sq_nonneg r)) hw.le
  exact (neg_le_neg hFrac).trans hb

theorem uniform_lower (A : Profile) (k : ℕ) (j : Site) :
    -(A.tailConstant/(radius k:ℝ)^2*shiftedMass k j)≤signedTest (A.samplePower k j) := by
  by_cases h : cheb j (origin k)≤6*width k
  · exact A.near_lower k j h
  · exact A.far_lower k j (lt_of_not_ge h)

#print axioms uniform_lower

end
end Profile
end LocalSquares
