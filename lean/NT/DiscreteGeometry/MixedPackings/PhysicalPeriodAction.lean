import NT.DiscreteGeometry.MixedPackings.PeriodicCellRealization
import NT.DiscreteGeometry.MixedPackings.StackRebase

namespace TSStack
noncomputable section
open PeriodQuotient

namespace Stacking

lemma basisCenter_injective (S : Stacking) : Function.Injective S.basisCenter := by
  intro p q he
  have hv : S.vertical p.2=S.vertical q.2 := congrArg Prod.snd he
  have h2 : p.2=q.2 := S.vertical_strictMono.injective hv
  apply Prod.ext _ h2
  have hh : S.horizontal p.2+asReal (basisVector p.1)=
      S.horizontal q.2+asReal (basisVector q.1) := congrArg Prod.fst he
  rw [h2,add_right_inj] at hh
  apply basisVector_injective
  funext i
  have hi := congrFun hh i
  change ((basisVector p.1 i : ℤ):ℝ)=((basisVector q.1 i : ℤ):ℝ) at hi
  exact_mod_cast hi

lemma horizontal_add_period (S : Stacking) {k : ℤ} (h : Function.Periodic S.mark k) (i : ℤ) :
    S.horizontal (i+k)=S.horizontal i+(S.horizontal k-S.horizontal 0) := by
  unfold horizontal
  rw [add_comm i k,twoSidedSum_rebase,twoSidedSum_zero]
  have he : (fun j : ℤ => (S.mark (k+j)).shift)=(fun j : ℤ => (S.mark j).shift) := by
    funext j
    rw [add_comm k j,h j]
  rw [he]
  abel

lemma vertical_add_period (S : Stacking) {k : ℤ} (h : Function.Periodic S.mark k) (i : ℤ) :
    S.vertical (i+k)=S.vertical i+(S.vertical k-S.vertical 0) := by
  unfold vertical
  rw [add_comm i k,twoSidedSum_rebase,twoSidedSum_zero]
  have he : (fun j : ℤ => (S.mark (k+j)).height)=(fun j : ℤ => (S.mark j).height) := by
    funext j
    rw [add_comm k j,h j]
  rw [he]
  abel

def periodOffset (S : Stacking) (q : LayerIndex) : Point :=
  (asReal (basisVector q.1)+(S.horizontal q.2-S.horizontal 0),S.vertical q.2-S.vertical 0)

lemma basisCenter_add_period (S : Stacking) (p q : LayerIndex)
    (h : Function.Periodic S.mark q.2) :
    S.basisCenter (p+q)=S.basisCenter p+S.periodOffset q := by
  apply Prod.ext
  · change S.horizontal (p.2+q.2)+asReal (basisVector (p.1+q.1))=
      S.horizontal p.2+asReal (basisVector p.1)+
        (asReal (basisVector q.1)+(S.horizontal q.2-S.horizontal 0))
    rw [S.horizontal_add_period h,basisVector_add',asReal_add']
    abel
  · exact S.vertical_add_period h p.2

lemma periodOffset_eq_sub (S : Stacking) (q : LayerIndex) (h : Function.Periodic S.mark q.2) :
    S.periodOffset q=S.basisCenter q-S.basisCenter 0 := by
  have he := S.basisCenter_add_period 0 q h
  rw [zero_add] at he
  exact eq_sub_of_add_eq (by simpa only [add_comm] using he.symm)

/-- The finite-index period subgroup acts by actual translations in
the four physical coordinates, including the registry slip. -/
def physicalPeriods (S : Stacking) (L : AddSubgroup LayerIndex)
    (h : ∀ q∈L, Function.Periodic S.mark q.2) : L →+ Point where
  toFun q := S.periodOffset q.val
  map_zero' := by
    change S.periodOffset (0:LayerIndex)=0
    rw [S.periodOffset_eq_sub 0 (h 0 L.zero_mem),sub_self]
  map_add' q r := by
    change S.periodOffset (q.val+r.val)=S.periodOffset q.val+S.periodOffset r.val
    rw [S.periodOffset_eq_sub _ (h _ (L.add_mem q.property r.property)),
      S.basisCenter_add_period _ _ (h _ r.property),S.periodOffset_eq_sub q.val (h _ q.property)]
    abel

theorem physicalPeriods_injective (S : Stacking) (L : AddSubgroup LayerIndex)
    (h : ∀ q∈L, Function.Periodic S.mark q.2) : Function.Injective (S.physicalPeriods L h) := by
  intro q r he
  change S.periodOffset q.val=S.periodOffset r.val at he
  rw [S.periodOffset_eq_sub _ (h _ q.property),S.periodOffset_eq_sub _ (h _ r.property),
    sub_left_inj] at he
  exact Subtype.ext (S.basisCenter_injective he)

theorem quotient_eq_iff_physicalPeriods (S : Stacking) (L : AddSubgroup LayerIndex)
    (h : ∀ q∈L, Function.Periodic S.mark q.2) (p q : LayerIndex) :
    (p:LayerIndex ⧸ L)=q ↔
      ∃ z : L, S.basisCenter p=S.basisCenter q+S.physicalPeriods L h z := by
  constructor
  · intro he
    have hz := QuotientAddGroup.eq_iff_sub_mem.mp he
    refine ⟨⟨p-q,hz⟩,?_⟩
    have hp := S.basisCenter_add_period q (p-q) (h _ hz)
    rw [show q+(p-q)=p by abel] at hp
    exact hp
  · rintro ⟨z,hz⟩
    have hp := S.basisCenter_add_period q z.val (h _ z.property)
    have he : p=q+z.val := S.basisCenter_injective (hz.trans hp.symm)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [he,show q+z.val-q=z.val by abel]
    exact z.property

#print axioms physicalPeriods_injective
#print axioms quotient_eq_iff_physicalPeriods

end Stacking
end
end TSStack
