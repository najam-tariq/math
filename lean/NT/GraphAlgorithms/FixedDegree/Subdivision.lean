import NT.GraphAlgorithms.FixedDegree.Path

open Finset
open scoped BigOperators

namespace FixedDegree

structure Network (V E : Type*) where
  tail : E → V
  head : E → V

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Each base vertex occurs exactly three times among the edge endpoints. -/
def Network.Cubic (G : Network V E) : Prop :=
  ∀ g : V → ℝ, (∑ e, (g (G.tail e) + g (G.head e))) = 3 * ∑ v, g v

noncomputable def Network.baseEnergy (G : Network V E) (g : V → ℝ) : ℝ :=
  ∑ e, (g (G.head e)-g (G.tail e))^2

/-- The slightly weaker rational lower bound implied by the cubic Ramanujan
gap. It is stated on the zero-sum subspace, so the eigenvalue at 3 is exempt. -/
def Network.BaseGap (G : Network V E) : Prop :=
  ∀ g : V → ℝ, (∑ v, g v) = 0 →
    (171/1000 : ℝ) * (∑ v, g v ^ 2) ≤ G.baseEnergy g

abbrev Internal := {j : ℕ // j ∈ Finset.Ico 1 1000}
abbrev VertexOf (V E : Type*) := V ⊕ (E × Internal)

/-- The endpoints belong to the original graph; interior vertices have the
edge label as well as a position, so distinct paths acquire disjoint interiors. -/
def Network.vertex (G : Network V E) (e : E) (j : ℕ) : VertexOf V E :=
  if h : j ∈ Ico 1 1000 then .inr (e,⟨j,h⟩)
  else if j = 0 then .inl (G.tail e) else .inl (G.head e)

omit [Fintype V] [Fintype E] in
@[simp] theorem Network.vertex_zero (G : Network V E) (e : E) :
    G.vertex e 0 = .inl (G.tail e) := by simp [Network.vertex]
omit [Fintype V] [Fintype E] in
@[simp] theorem Network.vertex_end (G : Network V E) (e : E) :
    G.vertex e 1000 = .inl (G.head e) := by simp [Network.vertex]
omit [Fintype V] [Fintype E] in
@[simp] theorem Network.vertex_internal (G : Network V E) (e : E) (j : Internal) :
    G.vertex e j = .inr (e,j) := by
  rcases j with ⟨j,hj⟩
  simp [Network.vertex,hj]

noncomputable def sqNorm {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  ∑ i, f i ^ 2

noncomputable def Network.path (G : Network V E) (f : VertexOf V E → ℝ) (e : E) (j : ℕ) : ℝ :=
  f (G.vertex e j)

noncomputable def Network.energy (G : Network V E) (f : VertexOf V E → ℝ) : ℝ :=
  ∑ e, Path.energy (G.path f e)

theorem sum_internal (f : ℕ → ℝ) :
    (∑ j : Internal, f j.val) = ∑ j ∈ Ico 1 1000, f j := by
  exact Finset.sum_attach (s := Ico 1 1000) f

/-- Base values give the interpolant, and the remainder vanishes at old vertices. -/
noncomputable def Network.lin (G : Network V E) (g : V → ℝ) : VertexOf V E → ℝ
  | .inl i => g i
  | .inr (e,j) => Path.lin (g (G.tail e)) (g (G.head e)) j

noncomputable def Network.res (G : Network V E) (f : VertexOf V E → ℝ) (i : VertexOf V E) : ℝ :=
  f i - G.lin (f ∘ Sum.inl) i

noncomputable def Network.resEnergy (G : Network V E) (f : VertexOf V E → ℝ) : ℝ :=
  ∑ e, Path.energy (Path.residual (G.path f e))

theorem Network.energy_split (G : Network V E) (f : VertexOf V E → ℝ) :
    G.energy f = G.baseEnergy (f ∘ Sum.inl)/1001 + G.resEnergy f := by
  unfold Network.energy Network.baseEnergy Network.resEnergy
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact (Path.energy_decomp (G.path f e)).trans (by
    simp only [Network.path, Network.vertex_zero, Network.vertex_end, Function.comp_apply])

theorem Network.lin_norm (G : Network V E) (hdeg : G.Cubic) (g : V → ℝ) :
    sqNorm (G.lin g) ≤ (2999/2 : ℝ) * sqNorm g := by
  have hb (e : E) :
      (∑ j : Internal, Path.lin (g (G.tail e)) (g (G.head e)) (j : ℕ) ^ 2) ≤
        (999/2) * (g (G.tail e)^2 + g (G.head e)^2) := by
    rw [sum_internal (fun j => Path.lin (g (G.tail e)) (g (G.head e)) j ^ 2)]
    exact Path.local_lin_bound _ _
  rw [sqNorm,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ i : V, g i^2) + (∑ e : E, ∑ j : Internal, Path.lin _ _ _ ^ 2) ≤ _
  have h := Finset.sum_le_sum (fun (e : E) (_ : e ∈ univ) => hb e)
  rw [← Finset.mul_sum,hdeg (fun i => g i^2)] at h
  unfold sqNorm
  linarith

theorem Network.res_norm (G : Network V E) (f : VertexOf V E → ℝ) :
    sqNorm (G.res f) ≤ 168000 * G.resEnergy f := by
  unfold sqNorm
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hp (i : V) : G.res f (.inl i)^2 = 0 := by simp [Network.res,Network.lin]
  simp only [hp,sum_const_zero,zero_add]
  have hterm (e : E) (j : Internal) :
      G.res f (.inr (e,j)) = Path.residual (G.path f e) j := by
    simp [Network.res,Network.lin,Network.path,Path.residual]
  simp only [hterm]
  unfold Network.resEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [sum_internal (fun j => Path.residual (G.path f e) j ^ 2)]
  exact Path.residual_norm_bound _

private theorem mix_sq (a b P Q : ℝ) (hp : 0 < P) (hq : 0 < Q) :
    (a+b)^2 ≤ (P+Q)*(a^2/P+b^2/Q) := by
  have h : 0 ≤ (Q*a-P*b)^2 / (P*Q) := by positivity
  have he : (P+Q)*(a^2/P+b^2/Q) - (a+b)^2 = (Q*a-P*b)^2 / (P*Q) := by
    field_simp [hp.ne',hq.ne']
    ring
  linarith

theorem mix_norm {α : Type*} [Fintype α] (f g : α → ℝ) {P Q x y : ℝ}
    (hp : 0 < P) (hq : 0 < Q) (hf : sqNorm f ≤ P*x) (hg : sqNorm g ≤ Q*y) :
    sqNorm (fun i => f i+g i) ≤ (P+Q)*(x+y) := by
  have hF : sqNorm f / P ≤ x := (div_le_iff₀ hp).mpr (by linarith)
  have hG : sqNorm g / Q ≤ y := (div_le_iff₀ hq).mpr (by linarith)
  unfold sqNorm at *
  calc
    _ ≤ ∑ i : α, (P+Q)*(f i^2/P+g i^2/Q) := Finset.sum_le_sum fun _ _ => mix_sq _ _ _ _ hp hq
    _ = (P+Q)*((∑ i : α, f i^2)/P+(∑ i : α, g i^2)/Q) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_div,Finset.sum_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hF hG) (by positivity)

/-- A direct weighted Poincaré bound with the mean pinned on the old vertices.
The remaining work of constructing a base expander is isolated in BaseGap. -/
theorem Network.weighted_gap (G : Network V E) (hdeg : G.Cubic) (hgap : G.BaseGap)
    (f : VertexOf V E → ℝ) (hz : (∑ i : V, f (.inl i)) = 0) :
    sqNorm f ≤ (8948000 : ℝ) * G.energy f := by
  let g := f ∘ Sum.inl
  have hb := hgap g hz
  have hl := G.lin_norm hdeg g
  have hn := G.res_norm f
  have hlin : sqNorm (G.lin g) ≤ (8780000 : ℝ)*(G.baseEnergy g/1001) := by
    change sqNorm (G.lin g) ≤ (2999/2 : ℝ) * (∑ i : V, g i^2) at hl
    have he : 0 ≤ G.baseEnergy g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    norm_num at hl hb ⊢
    linarith
  have HM := mix_norm (G.lin g) (G.res f) (by norm_num) (by norm_num) hlin hn
  have identity : (fun i => G.lin g i + G.res f i) = f := by
    funext i
    change G.lin g i + (f i-G.lin g i) = f i
    ring
  rw [identity,← G.energy_split f] at HM
  norm_num at HM
  exact HM

#print axioms Network.energy_split
#print axioms Network.weighted_gap

end FixedDegree
