import Witness.LocalizedOscillatoryFields

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- A smooth base direction with a strictly positive multiplicative
velocity on the physical interval. The pushed field is a smooth
representative of the value formula there. -/
structure PositiveOddDirection (F ψ : ℝ→ℝ) (I : Set ℝ) (v b : ℝ→ℝ) : Prop where
  smooth_v : ContDiff ℝ shapeSmoothOrder v
  smooth_b : ContDiff ℝ shapeSmoothOrder b
  odd_v : IsOddField v
  push : EqOn b (pushOddField F ψ v) I
  positive : ∀ x ∈ I, 0 < v x-b x

/-- Starting from one positive direction, the actual localized
oscillatory test fields give either strict sign of the quadratic
normal coefficient. The frequency is chosen after a common small
amplitude, so the positive velocity and the odd conjugacy survive. -/
theorem OscillatoryCollars.exists_signed_positive_direction
    {F ψ ρ χ : ℝ→ℝ} {I Z : Set ℝ} {m M C : ℝ}
    (H : OscillatoryCollars F ψ ρ χ I Z m M C)
    (hI : IsCompact I) (hne : I.Nonempty)
    {v₀ b₀ : ℝ→ℝ} (hBase : PositiveOddDirection F ψ I v₀ b₀)
    (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hsquare : ell (χ^2)≠0)
    (hTang : ∀ v b, PositiveOddDirection F ψ I v b → ell v=ell b)
    {d : ℝ} (hd : d≠0) :
    ∃ v b : ℝ→ℝ, PositiveOddDirection F ψ I v b ∧ ell (v-b)=0 ∧
      0 < d*ell (velocityBracket v b) := by
  have hcont : Continuous (v₀-b₀) := hBase.smooth_v.continuous.sub hBase.smooth_b.continuous
  obtain ⟨p,hp,hMin⟩ := hI.exists_isMinOn hne hcont.continuousOn
  let k := v₀ p-b₀ p
  have hk : 0 < k := hBase.positive p hp
  let B := 2*(C/m+C)+(C+M*C)
  have hB : 0 < B := by
    dsimp only [B]
    positivity [H.lower_pos,H.upper_nonneg,H.bump_pos]
  let s := k/(2*B)
  have hs : 0 < s := div_pos hk (by positivity)
  have hsB : s*B=k/2 := by dsimp only [s]; field_simp
  let L := (d-ell (velocityBracket v₀ b₀))/(s^2*ell (χ^2))
  have hL : s^2*ell (χ^2)*L=d-ell (velocityBracket v₀ b₀) := by
    dsimp only [L]
    field_simp [hs.ne',hsquare]
  obtain ⟨v,b,hv,hb,hOdd,hPush,hBound,hBracket⟩ := H.construct L
  let V (a : ℝ) := v₀+a • v
  let W (a : ℝ) := b₀+a • b
  have hDir (a : ℝ) (ha : |a| ≤ s) : PositiveOddDirection F ψ I (V a) (W a) := by
    refine ⟨hBase.smooth_v.add (contDiff_const.mul hv),hBase.smooth_b.add (contDiff_const.mul hb),?_,?_,?_⟩
    · intro x
      change v₀ (-x)+a*v (-x)= -(v₀ x+a*v x)
      rw [hBase.odd_v x,hOdd x]
      ring
    · intro x hx
      unfold V W
      rw [map_add,map_smul]
      change b₀ x+a*b x=pushOddField F ψ v₀ x+a*(pushOddField F ψ v x)
      rw [hBase.push hx,hPush hx]
    · intro x hx
      have hGap : k ≤ v₀ x-b₀ x := hMin hx
      have ht := hBound x hx
      have hSum : |v x-b x| ≤ B := (abs_sub _ _).trans (add_le_add ht.1 ht.2)
      have hSize : |a*(v x-b x)| ≤ s*B := by
        rw [abs_mul]
        exact mul_le_mul ha hSum (abs_nonneg _) hs.le
      have hLower : -(s*B) ≤ a*(v x-b x) :=
        (abs_le.mp hSize).1
      change 0 < v₀ x+a*v x-(b₀ x+a*b x)
      linarith only [hGap,hLower,hsB,hk]
  have hPlus := hDir s (by rw [abs_of_pos hs])
  have hMinus := hDir (-s) (by rw [abs_neg,abs_of_pos hs])
  have hAvg := congrArg ell (velocityBracket_two_sign_average
    (hBase.smooth_v.differentiable (by simp [shapeSmoothOrder]))
    (hv.differentiable (by simp [shapeSmoothOrder]))
    (hBase.smooth_b.differentiable (by simp [shapeSmoothOrder]))
    (hb.differentiable (by simp [shapeSmoothOrder])) s)
  have hAvg' : ell (velocityBracket (V s) (W s))+ell (velocityBracket (V (-s)) (W (-s)))=2*d := by
    rw [map_add,map_add,map_smul,map_smul,hBracket,map_smul] at hAvg
    change _ = (2:ℝ)*ell (velocityBracket v₀ b₀)+(2*s^2)*(L*ell (χ^2)) at hAvg
    calc
      _ = _ := hAvg
      _ = 2*(ell (velocityBracket v₀ b₀)+(s^2*ell (χ^2))*L) := by ring
      _ = 2*d := by rw [hL]; ring
  have hTotal := congrArg (fun x : ℝ => d*x) hAvg'
  have hPos : 0 < 2*d^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hd)
  by_cases hh : 0 < d*ell (velocityBracket (V s) (W s))
  · exact ⟨V s,W s,hPlus,by rw [map_sub,hTang _ _ hPlus,sub_self],hh⟩
  · refine ⟨V (-s),W (-s),hMinus,by rw [map_sub,hTang _ _ hMinus,sub_self],?_⟩
    change d*(ell (velocityBracket (V s) (W s))+ell (velocityBracket (V (-s)) (W (-s))))=d*(2*d) at hTotal
    linarith only [hTotal,le_of_not_gt hh,hPos]

#print axioms OscillatoryCollars.exists_signed_positive_direction

end
end FeigenbaumTangency
