import Witness.ShapeEndpointGluing
import Witness.Velocity

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- Odd reflection of a trial field. -/
def oddTrial (u : ℝ→ℝ) (x : ℝ) : ℝ := u x-u (-x)

def IsOddField (u : ℝ→ℝ) : Prop := ∀ x, u (-x)= -u x

theorem oddTrial_isOdd (u : ℝ→ℝ) : IsOddField (oddTrial u) := by
  intro x
  unfold oddTrial
  rw [neg_neg,neg_sub]

theorem oddTrial_smooth {u : ℝ→ℝ} (hu : ContDiff ℝ shapeSmoothOrder u) :
    ContDiff ℝ shapeSmoothOrder (oddTrial u) :=
  hu.sub (hu.comp contDiff_id.neg)

/-- The actual local inverse branch defines a linear push on real
fields. Smooth extensions of this push may be compared on the
physical interval without choosing a global inverse there. -/
def pushOddField (F ψ : ℝ→ℝ) : (ℝ→ℝ) →ₗ[ℝ] (ℝ→ℝ) where
  toFun v y := deriv F (ψ y)*v (ψ y)
  map_add' u v := by ext y; simp [mul_add]
  map_smul' a u := by ext y; simp [mul_left_comm]

@[simp] theorem pushOddField_apply (F ψ v : ℝ→ℝ) (y : ℝ) :
    pushOddField F ψ v y=deriv F (ψ y)*v (ψ y) := rfl

/-- Real bracket in the sign convention whose half is the
second-order normal coefficient of the compensated flow curve. -/
def velocityBracket (v b : ℝ→ℝ) (x : ℝ) :=
  deriv v x*b x-deriv b x*v x

/-- Differentiation and support separation kill a bracket at every
point when the closed supports do not meet. -/
theorem velocityBracket_zero_of_disjoint {v b : ℝ→ℝ}
    (h : Disjoint (tsupport v) (tsupport b)) : velocityBracket v b=0 := by
  funext x
  have hzero {f : ℝ→ℝ} (hf : x∉tsupport f) : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hf] with y hy
    change f y=0
    exact notMem_support.mp (fun hs => hy (subset_closure hs))
  by_cases hv : x∈tsupport v
  · have hb := hzero (disjoint_left.mp h hv)
    have hv0 := hb.eq_of_nhds
    have hd := hb.deriv_eq
    change b x=0 at hv0
    unfold velocityBracket
    change deriv b x=deriv (fun _ : ℝ => (0:ℝ)) x at hd
    rw [deriv_const] at hd
    rw [hv0,hd]
    simp
  · have hv' := hzero hv
    have hv0 := hv'.eq_of_nhds
    have hd := hv'.deriv_eq
    change v x=0 at hv0
    unfold velocityBracket
    change deriv v x=deriv (fun _ : ℝ => (0:ℝ)) x at hd
    rw [deriv_const] at hd
    rw [hv0,hd]
    simp

theorem velocityBracket_add_left {u v b : ℝ→ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) :
    velocityBracket (u+v) b=velocityBracket u b+velocityBracket v b := by
  funext x
  simp only [velocityBracket,deriv_add (hu x) (hv x),Pi.add_apply]
  ring

theorem velocityBracket_add_right {u v b : ℝ→ℝ} (hv : Differentiable ℝ v)
    (hb : Differentiable ℝ b) :
    velocityBracket u (v+b)=velocityBracket u v+velocityBracket u b := by
  funext x
  simp only [velocityBracket,deriv_add (hv x) (hb x),Pi.add_apply]
  ring

theorem velocityBracket_smul_both {u v : ℝ→ℝ} {s : ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    velocityBracket (s • u) (s • v)=(s^2) • velocityBracket u v := by
  funext x
  have h₁ := ((hu x).hasDerivAt.const_mul s).deriv
  have h₂ := ((hv x).hasDerivAt.const_mul s).deriv
  change deriv (s • u) x=s*deriv u x at h₁
  change deriv (s • v) x=s*deriv v x at h₂
  simp only [velocityBracket,h₁,h₂,Pi.smul_apply,smul_eq_mul]
  ring

/-- Pairing the two simultaneous signs cancels every term linear
in the perturbation. -/
theorem velocityBracket_two_sign_average {u v b c : ℝ→ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hb : Differentiable ℝ b) (hc : Differentiable ℝ c) (s : ℝ) :
    velocityBracket (u+s • v) (b+s • c)+velocityBracket (u+(-s) • v) (b+(-s) • c)=
      (2:ℝ) • velocityBracket u b+(2*s^2) • velocityBracket v c := by
  funext x
  have hv' (a : ℝ) : Differentiable ℝ (a • v) := fun y =>
    ((hv y).hasDerivAt.const_mul a).differentiableAt
  have hc' (a : ℝ) : Differentiable ℝ (a • c) := fun y =>
    ((hc y).hasDerivAt.const_mul a).differentiableAt
  have dv (a : ℝ) : deriv (a • v) x=a*deriv v x := ((hv x).hasDerivAt.const_mul a).deriv
  have dc (a : ℝ) : deriv (a • c) x=a*deriv c x := ((hc x).hasDerivAt.const_mul a).deriv
  simp only [velocityBracket,deriv_add (hu x) (hv' _ x),deriv_add (hb x) (hc' _ x),
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,dv,dc]
  ring

/-- The sine/cosine pair produces the exact amplified square;
the cutoff derivative cancels. -/
theorem velocityBracket_sin_cos {χ : ℝ→ℝ} (hχ : Differentiable ℝ χ) (L : ℝ) :
    velocityBracket (fun x => χ x*Real.sin (L*x)) (fun x => χ x*Real.cos (L*x))=
      L • (χ^2) := by
  funext x
  have hD : HasDerivAt (fun x : ℝ => L*x) L x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul L
  have hs := (hχ x).hasDerivAt.mul ((Real.hasDerivAt_sin (L*x)).comp x hD)
  have hc := (hχ x).hasDerivAt.mul ((Real.hasDerivAt_cos (L*x)).comp x hD)
  have hs' : HasDerivAt (fun t => χ t*Real.sin (L*t))
      (deriv χ x*Real.sin (L*x)+χ x*(Real.cos (L*x)*L)) x := hs
  have hc' : HasDerivAt (fun t => χ t*Real.cos (L*t))
      (deriv χ x*Real.cos (L*x)+χ x*(-Real.sin (L*x)*L)) x := hc
  unfold velocityBracket
  rw [hs'.deriv,hc'.deriv]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
  calc
    _ = L*(χ x)^2*(Real.sin (L*x)^2+Real.cos (L*x)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

/-- Differences of squares detect any nonzero local test. The
smooth plateau is one wherever the test is nonzero. -/
theorem normal_detects_local_square
    (ℓ : (ℝ→ℝ)→ₗ[ℝ] ℝ) {K U : Set ℝ} {g plateau : ℝ→ℝ}
    (hℓ : ∀ f₁ f₂, EqOn f₁ f₂ K → ℓ f₁=ℓ f₂)
    (hg : ContDiff ℝ shapeSmoothOrder g) (hp : ContDiff ℝ shapeSmoothOrder plateau)
    (hU : IsClosed U) (hgU : tsupport g⊆U) (hpU : tsupport plateau⊆U)
    (hOne : EqOn plateau 1 (tsupport g)) (hDetect : ℓ g≠0) :
    ∃ χ : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder χ ∧ tsupport χ⊆U ∧ ℓ (χ^2)≠0 := by
  have hEq : EqOn ((plateau+g)^2-(plateau-g)^2) ((4:ℝ) • g) K := by
    intro x _
    simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hx : x∈tsupport g
    · have he : plateau x=1 := hOne hx
      rw [he]
      ring
    · have he : g x=0 := notMem_support.mp (fun hh => hx (subset_tsupport g hh))
      rw [he]
      ring
  have hSup (s : ℝ) : tsupport (plateau+s • g)⊆U := by
    apply closure_minimal _ hU
    intro x hx
    by_contra hn
    have hg0 : g x=0 := notMem_support.mp (fun h => hn (hgU (subset_tsupport g h)))
    have hp0 : plateau x=0 := notMem_support.mp (fun h => hn (hpU (subset_tsupport plateau h)))
    exact hx (by simp [hg0,hp0])
  by_cases h : ℓ ((plateau+g)^2)≠0
  · refine ⟨plateau+g,hp.add hg,?_,h⟩
    simpa only [one_smul] using hSup 1
  · have hh := hℓ _ _ hEq
    rw [map_sub,map_smul,not_not.mp h,zero_sub] at hh
    have hn : ℓ ((plateau-g)^2)≠0 := by
      intro he
      rw [he,neg_zero,smul_eq_mul] at hh
      exact hDetect ((mul_eq_zero.mp hh.symm).resolve_left (by norm_num))
    exact ⟨plateau-g,hp.sub hg,by simpa only [neg_one_smul,sub_eq_add_neg] using hSup (-1),hn⟩

#print axioms velocityBracket_zero_of_disjoint
#print axioms velocityBracket_two_sign_average
#print axioms velocityBracket_sin_cos
#print axioms normal_detects_local_square

end
end FeigenbaumTangency
