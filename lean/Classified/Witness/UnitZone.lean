module

public import Witness.UnitBreak

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n d q : ℕ} (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]


theorem persist {x y : α} {a : Vec K d} (ha : a∈labels W x) (hy : y∈layer W x) :
    a∈labels W y := by
  obtain ⟨g,hg,he⟩ := ha
  obtain ⟨b,k,hk,rfl⟩ := hy
  have hh : step W.v (W.L (-b)) k⁻¹ := by rw [map_neg]; exact hk.neg W.null (W.perp _)
  have hs := step_join W (step_join W hk hg) hh
  rw [add_comm b,add_assoc,add_neg_cancel,add_zero] at hs
  exact ⟨_,hs,by rw [mul_smul,inv_smul_smul,mul_smul,he]⟩

theorem labels_skew {x : α} {a b : Vec K d} (ha : a∈labels W x) (hb : b∈labels W x) :
    skewForm a b∈centralFix W x := by
  obtain ⟨g,hg,h1⟩ := ha
  obtain ⟨k,hk,h2⟩ := hb
  have he := hg.exch hk W.null (W.perp _) (W.perp _)
  have hh : skewForm (W.L a) (W.L b)=skewForm a b := by
    apply Subtype.ext
    change pair _ _-pair _ _=pair b a-pair a b
    rw [W.iso,W.iso]
  rw [hh] at he
  change transvection _ _ • x=x
  simpa only [mul_smul,h1,h2] using (congrArg (· • x) he).symm

theorem split_zone (hb : Breaker W) {x : α} {t : traceZero K} (ht : t∉centralFix W x)
    {a : Vec K d} (ha : a∈labels W x) (hn : a≠0) :
    ∃ y, centralFix W y=centralFix W x ∧ Disjoint (layer W x) (layer W y) := by
  obtain ⟨g,c,b,hg,he,hc,hs⟩ := hb (centralFix W x) (fun e => ht (by rw [e]; trivial)) a hn
  refine ⟨g • x,stable_center W hg hc,Set.disjoint_left.mpr ?_⟩
  intro z hz hz'
  have hh := labels_skew W (persist W ha hz) (persist W (moved_label W hg he ha) hz')
  exact hs ((same_fix W hz) ▸ hh)

theorem zone_sub {x y : α} (h : centralFix W y=centralFix W x) :
    layer W y ⊆ zone W x := fun _ he => (same_fix W he).trans h

#print axioms split_zone

end
end HS.AlmostSimple.Hermitian
