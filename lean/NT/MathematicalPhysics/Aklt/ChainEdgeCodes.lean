import NT.MathematicalPhysics.Aklt.CoherentHubMarginal
import NT.MathematicalPhysics.Aklt.ChainIntegral

open Finset
open scoped BigOperators

namespace AKLT.CoarseRegion

open Site ManySite FiniteTensor

variable {d r : ℕ}

abbrev InternalPair (d : ℕ) :=
  {p : PortIndex d × PortIndex d // ¬(p.1=0 ∧ p.2=0)}

/-- One label per literal bond: the two hub bonds, the r bridges,
and every non-port left/right pair in each of the r+1 blocks. -/
abbrev ChainEdgeCode (d r : ℕ) := Bool ⊕ (Fin r ⊕ (Layer r × InternalPair d))

def leftEnd : ChainEdgeCode d r → ChainVertex d r
  | Sum.inl false => Sum.inr (first,false,0)
  | Sum.inl true => Sum.inl true
  | Sum.inr (Sum.inl k) => Sum.inr (k.succ,false,0)
  | Sum.inr (Sum.inr (k,p)) => Sum.inr (k,false,p.val.1)

def rightEnd : ChainEdgeCode d r → ChainVertex d r
  | Sum.inl false => Sum.inl false
  | Sum.inl true => Sum.inr (last,true,0)
  | Sum.inr (Sum.inl k) => Sum.inr (k.castSucc,true,0)
  | Sum.inr (Sum.inr (k,p)) => Sum.inr (k,true,p.val.2)

def templateSide : ChainVertex d r → Bool
  | Sum.inl b => !b
  | Sum.inr (_,b,_) => b

@[simp] theorem side_leftEnd (e : ChainEdgeCode d r) : templateSide (leftEnd e)=false := by
  rcases e with (b|k|⟨k,p⟩)
  · cases b <;> rfl
  · rfl
  · rfl

@[simp] theorem side_rightEnd (e : ChainEdgeCode d r) : templateSide (rightEnd e)=true := by
  rcases e with (b|k|⟨k,p⟩)
  · cases b <;> rfl
  · rfl
  · rfl

theorem code_adj (e : ChainEdgeCode d r) : chainTemplateAdj (leftEnd e) (rightEnd e) := by
  rcases e with (b|k|⟨k,p⟩)
  · cases b <;> simp [leftEnd,rightEnd,chainTemplateAdj]
  · exact Or.inr ⟨rfl,rfl,rfl⟩
  · exact Or.inl ⟨rfl,p.property⟩

theorem code_ends_injective :
    Function.Injective (fun e : ChainEdgeCode d r => (leftEnd e,rightEnd e)) := by
  rintro (a|a|⟨k,p⟩) (b|b|⟨l,q⟩) h
  · cases a <;> cases b <;> simp_all [leftEnd,rightEnd]
  · cases a <;> simp [leftEnd,rightEnd] at h
  · cases a <;> simp [leftEnd,rightEnd] at h
  · cases b <;> simp [leftEnd,rightEnd] at h
  · have he : ((a.castSucc : Layer r))=b.castSucc := by
      simpa [rightEnd] using congrArg Prod.snd h
    have e : a=b := Fin.ext (congrArg (fun v : Layer r => v.val) he)
    subst b
    rfl
  · have h₁ : a.succ=l ∧ 0=q.val.1 := by simpa [leftEnd] using congrArg Prod.fst h
    have h₂ : a.castSucc=l ∧ 0=q.val.2 := by simpa [rightEnd] using congrArg Prod.snd h
    have he := congrArg (fun v : Layer r => v.val) (h₁.1.trans h₂.1.symm)
    change a.val+1=a.val at he
    omega
  · cases b <;> simp [leftEnd,rightEnd] at h
  · have h₁ : k=b.succ ∧ p.val.1=0 := by simpa [leftEnd] using congrArg Prod.fst h
    have h₂ : k=b.castSucc ∧ p.val.2=0 := by simpa [rightEnd] using congrArg Prod.snd h
    have he := congrArg (fun v : Layer r => v.val) (h₁.1.symm.trans h₂.1)
    change b.val+1=b.val at he
    omega
  · have h₁ : k=l ∧ p.val.1=q.val.1 := by simpa [leftEnd] using congrArg Prod.fst h
    have h₂ : k=l ∧ p.val.2=q.val.2 := by simpa [rightEnd] using congrArg Prod.snd h
    have hp : p=q := Subtype.ext (Prod.ext h₁.2 h₂.2)
    obtain rfl := h₁.1
    obtain rfl := hp
    rfl

theorem code_of_left_right {u v : ChainVertex d r} (hu : templateSide u=false)
    (hv : templateSide v=true) (h : chainTemplateAdj u v) :
    ∃ e : ChainEdgeCode d r, leftEnd e=u ∧ rightEnd e=v := by
  rcases u with (a|⟨k,s,i⟩) <;> rcases v with (b|⟨l,t,j⟩)
  · exact h.elim
  · cases a <;> cases t <;> simp [templateSide,chainTemplateAdj] at hu hv h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Sum.inl true,rfl,rfl⟩
  · cases b <;> cases s <;> simp [templateSide,chainTemplateAdj] at hu hv h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Sum.inl false,rfl,rfl⟩
  · cases s <;> cases t <;> simp [templateSide,chainTemplateAdj] at hu hv h
    rcases h with ⟨he,hij⟩ | ⟨he,hi,hj⟩
    · subst l
      exact ⟨Sum.inr (Sum.inr (k,⟨(i,j),hij⟩)),rfl,rfl⟩
    · subst i
      subst j
      let q : Fin r := ⟨l.val,by have hk := k.isLt; omega⟩
      have hL : q.succ=k := Fin.ext he
      have hR : q.castSucc=l := Fin.ext rfl
      exact ⟨Sum.inr (Sum.inl q),by simp [leftEnd,hL],by simp [rightEnd,hR]⟩

theorem templateAdj_opposite {u v : ChainVertex d r} (h : chainTemplateAdj u v) :
    templateSide u≠templateSide v := by
  rcases u with (a|⟨k,s,i⟩) <;> rcases v with (b|⟨l,t,j⟩)
  · exact h.elim
  · cases a <;> cases t <;> simp_all [chainTemplateAdj,templateSide]
  · cases b <;> cases s <;> simp_all [chainTemplateAdj,templateSide]
  · cases s <;> cases t <;> simp_all [chainTemplateAdj,templateSide]

theorem code_of_templateAdj (c : ChainKey d) {u v : ChainVertex d r}
    (h : chainTemplateAdj u v) : ∃ e : ChainEdgeCode d r,
      (leftEnd e=u ∧ rightEnd e=v) ∨ (leftEnd e=v ∧ rightEnd e=u) := by
  have hn := templateAdj_opposite h
  cases hu : templateSide u <;> cases hv : templateSide v
  · exact (hn (hu.trans hv.symm)).elim
  · obtain ⟨e,he⟩ := code_of_left_right hu hv h
    exact ⟨e,Or.inl he⟩
  · have hs := (chainVertex_adj_iff c u v).mpr h
    obtain ⟨e,he⟩ := code_of_left_right hv hu ((chainVertex_adj_iff c v u).mp hs.symm)
    exact ⟨e,Or.inr he⟩
  · exact (hn (hu.trans hv.symm)).elim

noncomputable def templateInRegion (U : Finset (Base d)) (c : Eligible U)
    (u : ChainVertex d r) : Region U r :=
  ⟨chainVertex c.val u,chainVertex_region U c.val c.property u⟩

theorem templateInRegion_injective (U : Finset (Base d)) (c : Eligible U) :
    Function.Injective (templateInRegion (r:=r) U c) := by
  intro u v h
  exact chainVertex_injective c.val (congrArg Subtype.val h)

noncomputable def codeBond (U : Finset (Base d)) (c : Eligible U) (e : ChainEdgeCode d r) :
    ManySite.Bond (Region U r) :=
  orient (templateInRegion U c (leftEnd e)) (templateInRegion U c (rightEnd e))
    (fun h => by
      have hh := congrArg templateSide (templateInRegion_injective U c h)
      simp only [side_leftEnd,side_rightEnd,Bool.false_eq_true] at hh)

theorem orient_endpoints {X : Type*} [LinearOrder X] (u v : X) (h : u≠v) :
    ((orient u v h).lo=u ∧ (orient u v h).hi=v) ∨
    ((orient u v h).lo=v ∧ (orient u v h).hi=u) := by
  unfold orient
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem codeBond_endpoints (U : Finset (Base d)) (c : Eligible U) (e : ChainEdgeCode d r) :
    ((codeBond U c e).lo=templateInRegion U c (leftEnd e) ∧
      (codeBond U c e).hi=templateInRegion U c (rightEnd e)) ∨
    ((codeBond U c e).lo=templateInRegion U c (rightEnd e) ∧
      (codeBond U c e).hi=templateInRegion U c (leftEnd e)) :=
  orient_endpoints _ _ _

theorem template_edge_key (c : ChainKey d) {u v : ChainVertex d r} (h : chainTemplateAdj u v) :
    (siteChain (chainVertex c u)).or (siteChain (chainVertex c v))=some c := by
  rcases u with (a|⟨k,s,i⟩) <;> rcases v with (b|⟨l,t,j⟩)
  · exact h.elim
  · cases a <;> rfl
  · rfl
  · rfl

theorem codeBond_mem (U : Finset (Base d)) (c : Eligible U) (e : ChainEdgeCode d r) :
    codeBond U c e∈internalBonds U r ∧ bondChain U (codeBond U c e)=some c.val := by
  have hs := (chainVertex_adj_iff c.val (leftEnd e) (rightEnd e)).mpr (code_adj e)
  have hsym := (chainVertex_adj_iff c.val (rightEnd e) (leftEnd e)).mp hs.symm
  rcases codeBond_endpoints U c e with ⟨hL,hR⟩|⟨hL,hR⟩
  · exact ⟨(internalBonds_spec U _).mpr (by rw [hL,hR]; exact hs),by
      unfold bondChain
      rw [hL,hR]
      exact template_edge_key c.val (code_adj e)⟩
  · exact ⟨(internalBonds_spec U _).mpr (by rw [hL,hR]; exact hs.symm),by
      unfold bondChain
      rw [hL,hR]
      exact template_edge_key c.val hsym⟩

theorem codeBond_injective (U : Finset (Base d)) (c : Eligible U) :
    Function.Injective (codeBond (r:=r) U c) := by
  intro a b h
  have h₁ := congrArg ManySite.Bond.lo h
  have h₂ := congrArg ManySite.Bond.hi h
  let T := templateInRegion (r:=r) U c
  have hT := templateInRegion_injective (r:=r) U c
  rcases codeBond_endpoints U c a with ⟨ha,ha'⟩|⟨ha,ha'⟩ <;>
    rcases codeBond_endpoints U c b with ⟨hb,hb'⟩|⟨hb,hb'⟩ <;>
    rw [ha,hb] at h₁ <;> rw [ha',hb'] at h₂
  · exact code_ends_injective (Prod.ext (hT h₁) (hT h₂))
  · have he := congrArg templateSide (hT h₁)
    simp at he
  · have he := congrArg templateSide (hT h₁)
    simp at he
  · exact code_ends_injective (Prod.ext (hT h₂) (hT h₁))

noncomputable def chainFiber (U : Finset (Base d)) (r : ℕ) (c : Eligible U) :
    Finset (ManySite.Bond (Region U r)) := by
  classical
  exact (internalBonds U r).filter (fun e => bondChain U e=some c.val)

theorem mem_chainFiber (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (e : ManySite.Bond (Region U r)) :
    e∈chainFiber U r c ↔ e∈internalBonds U r ∧ bondChain U e=some c.val := by
  classical
  simp [chainFiber]

private theorem bond_eq_of_unordered {X : Type*} [LinearOrder X] {a b : ManySite.Bond X}
    (h : (a.lo=b.lo ∧ a.hi=b.hi) ∨ (a.lo=b.hi ∧ a.hi=b.lo)) : a=b :=
  h.elim (fun h => ManySite.Bond.ext h.1 h.2) (fun h => False.elim
    ((not_lt_of_ge b.ordered.le) (h.1 ▸ h.2 ▸ a.ordered)))

/-- The exact finite enumeration of each actual chain's edge fibre.
There are no doubled edges from opposite orientations. -/
noncomputable def chainEdgeEquiv (U : Finset (Base d)) (r : ℕ) (c : Eligible U) :
    ChainEdgeCode d r ≃ ↥(chainFiber U r c) := by
  let f (a : ChainEdgeCode d r) : ↥(chainFiber U r c) :=
    ⟨codeBond U c a,(mem_chainFiber U r c _).mpr (codeBond_mem U c a)⟩
  refine Equiv.ofBijective f ⟨fun a b h => codeBond_injective U c (congrArg Subtype.val h),?_⟩
  intro e
  have he := (mem_chainFiber U r c e.val).mp e.property
  obtain ⟨u,v,hu,hv,ha⟩ := bondChain_has_template U e.val he.1 he.2
  obtain ⟨a,hav⟩ := code_of_templateAdj c.val ha
  refine ⟨a,Subtype.ext (bond_eq_of_unordered ?_)⟩
  have hu' : templateInRegion U c u=e.val.lo := Subtype.ext hu
  have hv' : templateInRegion U c v=e.val.hi := Subtype.ext hv
  rcases hav with ⟨hl,hr⟩|⟨hl,hr⟩ <;>
    simpa only [f,hl,hr,hu',hv',or_comm] using codeBond_endpoints U c a

@[simp] theorem chainEdgeEquiv_apply_val (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (e : ChainEdgeCode d r) : (chainEdgeEquiv U r c e).val=codeBond U c e := rfl

#print axioms chainEdgeEquiv

end AKLT.CoarseRegion
