import NT.MathematicalPhysics.Aklt.ChainEdgeCodes
import NT.MathematicalPhysics.Aklt.ChainNormalization

open Finset MeasureTheory
open scoped BigOperators

namespace AKLT.CoarseRegion

open Site FiniteTensor

variable {d r : ℕ}

noncomputable def antipodalIso : E3 ≃ₗᵢ[ℝ] E3 :=
  coordinateIso (Equiv.refl (Fin 3)) (fun _ => -1) (by norm_num)

noncomputable def signSphere (s : ℝ) (w : Sphere) : Sphere :=
  if s=1 then w else restrictSphere antipodalIso w

theorem signSphere_preserving (s : ℝ) : MeasurePreserving (signSphere s) sphereUniform sphereUniform := by
  by_cases h : s=1
  · have he : signSphere s = id := by funext w; simp [signSphere,h]
    rw [he]
    exact MeasurePreserving.id sphereUniform
  · have he : signSphere s = restrictSphere antipodalIso := by funext w; simp [signSphere,h]
    rw [he]
    exact sphereUniform_preserving antipodalIso

theorem signSphere_direction (s : ℝ) (h : s=1 ∨ s= -1) (w : Sphere) (i : Fin 3) :
    direction (signSphere s w) i=s*direction w i := by
  rcases h with rfl|rfl
  · simp [signSphere]
  · change direction (if (-1:ℝ)=1 then w else restrictSphere antipodalIso w) i=_
    rw [if_neg (by norm_num)]
    rfl

theorem regionSign_cases (U : Finset (Base d)) (r : ℕ) (v : Region U r) :
    regionSign U r v=1 ∨ regionSign U r v= -1 := by
  unfold regionSign
  split <;> simp

def leftHub (U : Finset (Base d)) (c : Eligible U) : HubSlots U :=
  ⟨c.val.1,((mem_eligibleChains U c.val).mp c.property).1⟩

noncomputable def rightHub (U : Finset (Base d)) (c : Eligible U) : HubSlots U :=
  ⟨c.val.1+unit c.val.2,((mem_eligibleChains U c.val).mp c.property).2⟩

noncomputable def staggerHubs (U : Finset (Base d)) (r : ℕ) (h : HubDirections U) :
    HubDirections U := fun v => signSphere (regionSign U r (regionIndex U r (Sum.inl v))) (h v)

theorem staggerHubs_preserving (U : Finset (Base d)) (r : ℕ) :
    MeasurePreserving (staggerHubs U r) (hubSphereLaw U) (hubSphereLaw U) :=
  measurePreserving_pi _ _ (fun v => signSphere_preserving (regionSign U r (regionIndex U r (Sum.inl v))))

noncomputable def staggerBlockConfig (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (b : ChainDirections d r) (k : Layer r) : BlockConfig (2*d+2) :=
  fun p => signSphere (regionSign U r (templateInRegion U c (Sum.inr (k,p.1,p.2))))
    (b (k,p.1,p.2))

noncomputable def chainSphere (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (h : HubDirections U) (b : ChainDirections d r) : ChainVertex d r → Sphere
  | Sum.inl bool => if bool then staggerHubs U r h (rightHub U c) else staggerHubs U r h (leftHub U c)
  | Sum.inr (k,t,a) => staggerBlockConfig U r c b k (t,a)

theorem templateInRegion_leftHub (U : Finset (Base d)) (r : ℕ) (c : Eligible U) :
    templateInRegion U c (Sum.inl false : ChainVertex d r) =
      regionIndex U r (Sum.inl (leftHub U c)) := Subtype.ext rfl

theorem templateInRegion_rightHub (U : Finset (Base d)) (r : ℕ) (c : Eligible U) :
    templateInRegion U c (Sum.inl true : ChainVertex d r) =
      regionIndex U r (Sum.inl (rightHub U c)) := Subtype.ext rfl

theorem templateInRegion_node (U : Finset (Base d)) (r : ℕ) (c : Eligible U) (i : ChainSlots d r) :
    templateInRegion U c (Sum.inr i) = regionIndex U r (Sum.inr (c,i)) := by
  rcases i with ⟨k,b,a⟩
  exact Subtype.ext rfl

theorem chainSphere_direction (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (h : HubDirections U) (b : ChainDirections d r) (q : ChainVertex d r) :
    direction (chainSphere U r c h b q) =
      staggeredSphereDirection U r (pasteDirections U r (h,fillChain U r c b))
        (templateInRegion U c q) := by
  funext i
  have hsign (w : Region U r) := regionSign_cases U r w
  cases q with
  | inl t =>
    cases t
    · simp only [chainSphere,Bool.false_eq_true,if_false,staggeredSphereDirection,
        templateInRegion_leftHub,pasteDirections_hub,staggerHubs]
      exact signSphere_direction _ (hsign _) _ _
    · simp only [chainSphere,if_true,staggeredSphereDirection,templateInRegion_rightHub,
        pasteDirections_hub,staggerHubs]
      exact signSphere_direction _ (hsign _) _ _
  | inr q =>
    obtain ⟨k,t,a⟩ := q
    simp only [chainSphere,staggeredSphereDirection,staggerBlockConfig,templateInRegion_node,
      pasteDirections_node]
    have he : fillChain U r c b c=b := by
      simp only [fillChain,Function.update_self]
    rw [he]
    exact signSphere_direction _ (hsign _) _ _

theorem bond_symm (u v : Sphere) : bond u v=bond v u := by
  unfold bond dot
  congr 1
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Literal connector product in a nonempty chain: one bond to
each hub and all the successive port bridges. -/
theorem chainBonds_expanded (z : ℕ) [NeZero z] (r : ℕ) (u v : Sphere)
    (t : Fin (r+1) → BlockConfig z) :
    chainBonds z u v (r+1) t =
      bond u (t 0 (false,0)) *
        (∏ k : Fin r, bond (t k.castSucc (true,0)) (t k.succ (false,0))) *
        bond (t (Fin.last r) (true,0)) v := by
  induction r generalizing v with
  | zero => simp [chainBonds]
  | succ r ih =>
    rw [chainBonds,ih,Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_zero,Fin.succ_castSucc,Fin.succ_last]
    ring

theorem internalCode_product (z : ℕ) [NeZero z] (t : BlockConfig z) :
    (∏ p : {p : Fin z × Fin z // ¬(p.1=0 ∧ p.2=0)},
      bond (t (false,p.val.1)) (t (true,p.val.2))) = blockWeight z t := by
  classical
  let e : {p : Fin z × Fin z // ¬(p.1=0 ∧ p.2=0)} ≃ ↥(internalEdges z) :=
    Equiv.subtypeEquivRight (fun p => by
      simp [internalEdges,Prod.ext_iff])
  calc
    _ = ∏ p : ↥(internalEdges z), bond (t (false,p.val.1)) (t (true,p.val.2)) :=
      (e.symm.prod_comp (fun p => bond (t (false,p.val.1)) (t (true,p.val.2)))).symm
    _ = _ := by
      rw [←Finset.attach_eq_univ]
      exact prod_attach (internalEdges z) (fun p => bond (t (false,p.1)) (t (true,p.2)))

/-- Exact identification of a regional pointwise chain factor
with the unnormalized product used in the transfer calculation,
including the factor of one half contributed by each physical bond. -/
theorem chainAt_eq_rawFactor (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) (b : ChainDirections d r) :
    chainAt U r h c b =
      (1/2:ℝ)^(Fintype.card (ChainEdgeCode d r))*
        chainRawFactor (2*d+2) (r+1)
          (staggerHubs U r h (leftHub U c)) (staggerHubs U r h (rightHub U c))
          (staggerBlockConfig U r c b) := by
  classical
  let n := pasteDirections U r (h,fillChain U r c b)
  let f := chainSphere U r c h b
  let t := staggerBlockConfig U r c b
  let μ (e : ManySite.Bond (Region U r)) :=
    (1+dot (staggeredSphereDirection U r n e.lo)
      (staggeredSphereDirection U r n e.hi))/2
  change (∏ e ∈ chainFiber U r c, μ e) = _
  rw [← prod_attach,Finset.attach_eq_univ,← (chainEdgeEquiv U r c).prod_comp]
  have hμ (e : ChainEdgeCode d r) :
      μ ((chainEdgeEquiv U r c e).val) = bond (f (leftEnd e)) (f (rightEnd e))/2 := by
    rw [chainEdgeEquiv_apply_val]
    rcases codeBond_endpoints U c e with ⟨hL,hR⟩|⟨hL,hR⟩
    · simp only [μ,hL,hR,← chainSphere_direction U r c h b (leftEnd e),
        ← chainSphere_direction U r c h b (rightEnd e),f,n,bond]
    · rw [bond_symm]
      simp only [μ,hL,hR,← chainSphere_direction U r c h b (leftEnd e),
        ← chainSphere_direction U r c h b (rightEnd e),f,n,bond]
  simp only [hμ,div_eq_mul_inv,prod_mul_distrib,prod_const,card_univ]
  have he : (∏ e : ChainEdgeCode d r, bond (f (leftEnd e)) (f (rightEnd e))) =
      chainRawFactor (2*d+2) (r+1) (staggerHubs U r h (leftHub U c))
        (staggerHubs U r h (rightHub U c)) t := by
    rw [chainRawFactor,chainBonds_expanded]
    simp only [Fintype.prod_sum_type,Fintype.prod_prod_type]
    rw [Fintype.prod_bool]
    have h₁ : ∀ k : Layer r,
        (∏ j : InternalPair d, bond (f (leftEnd (Sum.inr (Sum.inr (k,j)))))
          (f (rightEnd (Sum.inr (Sum.inr (k,j)))))) = blockWeight (2*d+2) (t k) := by
      intro k
      exact internalCode_product (2*d+2) (t k)
    simp_rw [h₁]
    simp only [f,t,leftEnd,rightEnd,chainSphere,Bool.false_eq_true,if_false,if_true,first,last]
    have hb (k : Fin r) : bond (staggerBlockConfig U r c b k.succ (false,0))
        (staggerBlockConfig U r c b k.castSucc (true,0)) =
      bond (staggerBlockConfig U r c b k.castSucc (true,0))
        (staggerBlockConfig U r c b k.succ (false,0)) := bond_symm _ _
    simp_rw [hb]
    rw [bond_symm (staggerHubs U r h (rightHub U c))
      (staggerBlockConfig U r c b (Fin.last r) (true,0))]
    rw [bond_symm (staggerBlockConfig U r c b 0 (false,0))
      (staggerHubs U r h (leftHub U c))]
    ring
  rw [he,mul_comm,one_mul]

#print axioms chainBonds_expanded
#print axioms chainAt_eq_rawFactor

end AKLT.CoarseRegion
