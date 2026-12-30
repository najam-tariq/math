import NT.DynamicalSystems.SpatialUniversality.AffineShape

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

def TerminalPair (f : ℝ→ℝ) (p : ℝ) : Prop :=
  ∃ z∈Ioo (1/2:ℝ) 1, 1<p*deriv f 0 ∧ p*deriv f z< -1 ∧
    ∀ y∈Icc (0:ℝ) 1, p*f y=y ↔ y=0 ∨ y=z

variable {a : ℝ} {F : ℝ→ℝ}

private theorem terminal_old (h : LinearModel a F) {σ : ℝ}
    (hσ : σ∈Ioo (99/100:ℝ) (10/9)) :
    ∃ z∈Ioo a (1-a), σ*deriv F z< -1 ∧
      ∀ x∈Icc (-1-a) (1+a), σ*(F x+1+a)=x+1+a ↔ x= -1-a ∨ x=z := by
  let E := fun x => σ*(F x+1+a)-(x+1+a)
  have hp := h.a_pos
  have hu := h.a_upper
  have hs : 0<σ := by linarith only [hσ.1]
  have hsub : a<1-a := by linarith
  have hL : F a=1-a := (h.cubic ⟨le_rfl,hsub.le⟩).trans (bridge_ends h.scale).1
  have hR : F (1-a)=a^2 := (h.cubic ⟨hsub.le,le_rfl⟩).trans (bridge_ends h.scale).2.1
  have hgap : 0<E a := by
    dsimp only [E]
    rw [hL]
    linarith only [hu,hσ.1]
  have hend : E (1-a)<0 := by
    dsimp only [E]
    rw [hR]
    have hh : a^2+1+a≤21/16 := by nlinarith only [hu,mul_le_mul_of_nonneg_left hu hp.le]
    linarith only [mul_le_mul_of_nonneg_left hh hs.le,hσ.2]
  have hc : Continuous E := by have := h.smooth.continuous; unfold E; fun_prop
  obtain ⟨z,hz,hE⟩ := intermediate_value_Ioo' hsub.le hc.continuousOn
    (show (0:ℝ)∈Ioo (E (1-a)) (E a) from ⟨hend,hgap⟩)
  have hfix : σ*(F z+1+a)=z+1+a := sub_eq_zero.mp hE
  have hneg := mul_le_mul_of_nonneg_left (h.gap_bound z (Ioo_subset_Icc_self hz)) hs.le
  refine ⟨z,hz,by linarith only [hneg,hσ.1],?_⟩
  intro x hx
  constructor
  · intro he
    rcases le_total x (-a) with hl|hl
    · left
      rw [h.left _ hl] at he
      have hh : (2*σ-1)*(x+1+a)=0 := by linarith only [he]
      linarith only [(mul_eq_zero.mp hh).resolve_left (by linarith only [hσ.1])]
    rcases le_total x 0 with hh|hh
    · have hle := h.rising.monotoneOn (show -a∈Iic (0:ℝ) from neg_nonpos.mpr hp.le) hh hl
      rw [h.left _ le_rfl] at hle
      exfalso
      linarith only [he,mul_le_mul_of_nonneg_left hle hs.le,hσ.1,hh,hu]
    · right
      have hz0 : z∈Ici (0:ℝ) := (hp.trans hz.1).le
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · linarith only [mul_lt_mul_of_pos_left (h.falling hh hz0 hlt) hs,he,hfix,hlt]
      · linarith only [mul_lt_mul_of_pos_left (h.falling hz0 hh hlt) hs,he,hfix,hlt]
  · rintro (rfl|rfl)
    · rw [h.left _ (by linarith : -1-a≤ -a)]
      ring
    · exact hfix

theorem shape_terminal (h : LinearModel a F) {p : ℝ} (hp : p∈Ioo (99/100*level a) 1) :
    TerminalPair (shape a F) p := by
  have ha := h.a_pos
  let σ := p/level a
  have hl := level_bounds h.scale
  have hpos : 0<level a := by linarith only [hl.1]
  have hσ : σ∈Ioo (99/100:ℝ) (10/9) := by
    unfold σ
    rw [mem_Ioo,lt_div_iff₀ hpos,div_lt_iff₀ hpos]
    exact ⟨hp.1,by linarith only [hp.2,hl.1]⟩
  obtain ⟨z,hz,hd,hfix⟩ := terminal_old h hσ
  have h0 : coord a (-1-a)=0 := by simp [coord,show (-1:ℝ)-a+1+a=0 by ring]
  have h1 : coord a (1+a)=1 := by unfold coord; field_simp; ring
  have hmi := coord_increases ha
  have hD (x : ℝ) : p*deriv (shape a F) (coord a x)=σ*deriv F x := by
    rw [(shape_deriv h _).deriv,old_coord ha]
    unfold σ level
    field_simp
  refine ⟨coord a z,⟨(coord_zero ha).symm.trans_lt (hmi (ha.trans hz.1)),
    (hmi (by linarith only [hz.2,ha] : z<1+a)).trans_eq h1⟩,?_,(hD z).trans_lt hd,?_⟩
  · have hh : HasDerivAt F 2 (-1-a) := by
      have he : F =ᶠ[𝓝 (-1-a)] fun x => 2*x+1+a :=
        (eventually_mem_set.mpr (Iic_mem_nhds (by linarith : -1-a< -a))).mono fun x hx => h.left x hx
      have hs := (((hasDerivAt_id (-1-a)).const_mul 2).add_const 1).add_const a
      rw [mul_one] at hs
      exact hs.congr_of_eventuallyEq he
    have he := hD (-1-a)
    rw [h0,hh.deriv] at he
    linarith only [he,hσ.1]
  · intro y hy
    obtain ⟨x,rfl⟩ : ∃ x, coord a x=y := ⟨old a y,coord_old ha y⟩
    have hi : x∈Icc (-1-a) (1+a) :=
      ⟨hmi.le_iff_le.mp (h0.trans_le hy.1),hmi.le_iff_le.mp (hy.2.trans_eq h1.symm)⟩
    rw [←h0,hmi.injective.eq_iff,hmi.injective.eq_iff,←hfix x hi,shape,old_coord ha]
    unfold coord σ level
    field_simp

#print axioms shape_terminal

end
end FeigenbaumSpatial
