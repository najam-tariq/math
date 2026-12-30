import NT.GeometryAndTopology.Quasifuchsian.Surface

namespace FGProduct

open Set Topology
variable {G H : Type*} [Group G] [Group H]

theorem Rep.pair_conj (a : Rep G) (b : Rep H) (g : G) (h : H) :
    (a.conjugated g).pair (b.conjugated h) = (a.pair b).conjugated (g,h) := rfl

def pairClass (p : Orbit G × Orbit H) : Orbit (G × H) :=
  Quotient.liftOn₂ p.1 p.2 (fun a b => cl (a.pair b)) (by
    rintro a b a' b' ⟨g,rfl⟩ ⟨h,rfl⟩
    exact cl_eq.mpr ⟨(g,h),(Rep.pair_conj a b g h).symm⟩)

@[simp] theorem pairClass_cl (a : Rep G) (b : Rep H) :
    pairClass (cl a,cl b) = cl (a.pair b) := rfl

def splitClass : Orbit (G × H) → Orbit G × Orbit H :=
  Quotient.lift
    (fun r => (cl (r.post (MonoidHom.fst G H)),cl (r.post (MonoidHom.snd G H))))
    (by
      rintro a b ⟨g,rfl⟩
      apply Prod.ext
      · apply cl_eq.mpr
        exact ⟨g.1,rfl⟩
      · apply cl_eq.mpr
        exact ⟨g.2,rfl⟩)

@[simp] theorem splitClass_cl (r : Rep (G × H)) :
    splitClass (cl r) = (cl (r.post (MonoidHom.fst G H)),cl (r.post (MonoidHom.snd G H))) := rfl

@[simp] theorem split_pairClass (p : Orbit G × Orbit H) : splitClass (pairClass p)=p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨a,rfl⟩ := cl_surjective x
  obtain ⟨b,rfl⟩ := cl_surjective y
  rfl

@[simp] theorem pair_splitClass (p : Orbit (G × H)) : pairClass (splitClass p)=p := by
  obtain ⟨r,rfl⟩ := cl_surjective p
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- The ordinary orbit quotient of product-group representations is
homeomorphic to the product of the two single-factor orbit quotients. -/
def orbitProduct : Orbit (G × H) ≃ₜ (Orbit G × Orbit H) where
  toFun := splitClass
  invFun := pairClass
  left_inv := pair_splitClass
  right_inv := split_pairClass
  continuous_toFun := by
    unfold splitClass
    apply Continuous.quotient_lift
    exact (cl_continuous.comp (Rep.continuous_post _ continuous_fst)).prodMk
      (cl_continuous.comp (Rep.continuous_post _ continuous_snd))
  continuous_invFun := by
    apply (cl_openQuotient.prodMap cl_openQuotient).isQuotientMap.continuous_iff.mpr
    change Continuous (fun p : Rep G × Rep H => cl (p.1.pair p.2))
    exact cl_continuous.comp Rep.continuous_pair

def DF (r : Rep G) : Prop :=
  Function.Injective r.eval ∧ DiscreteTopology (Set.range r.eval)

def DFOrbit (G : Type*) [Group G] [TopologicalSpace G] : Set (Orbit G) := cl '' {r | DF r}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- The first factor suffices for both halves of discrete faithfulness.
The range of the product continuously injects into its discrete first
range, and hence has the discrete topology itself. -/
theorem pair_DF (r : Rep G) (s : Rep H) (hr : DF r) : DF (r.pair s) := by
  constructor
  · intro a b hab
    apply hr.1
    rw [Rep.eval_pair] at hab
    exact congrArg Prod.fst hab
  · haveI := hr.2
    let f : Set.range (r.pair s).eval → Set.range r.eval := fun x =>
      ⟨x.val.1,by
        obtain ⟨a,ha⟩ := x.property
        refine ⟨a,?_⟩
        have hval := congrArg Prod.fst ha
        simpa only [Rep.eval_pair,MonoidHom.prod_apply] using hval⟩
    have hc : Continuous f := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hi : Function.Injective f := by
      rintro ⟨a,⟨x,rfl⟩⟩ ⟨b,⟨y,rfl⟩⟩ he
      have hh : r.eval x = r.eval y := by
        have hv := congrArg Subtype.val he
        change ((r.pair s).eval x).1 = ((r.pair s).eval y).1 at hv
        simpa only [Rep.eval_pair,MonoidHom.prod_apply] using hv
      exact Subtype.ext (congrArg (r.pair s).eval (hr.1 hh))
    exact DiscreteTopology.of_continuous_injective hc hi

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem pairClass_DF {x : Orbit G} (hx : x ∈ DFOrbit G) (y : Orbit H) :
    pairClass (x,y) ∈ DFOrbit (G × H) := by
  obtain ⟨r,hr,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := cl_surjective y
  rw [pairClass_cl]
  exact mem_image_of_mem _ (pair_DF r s hr)

#print axioms orbitProduct
#print axioms pair_DF

end FGProduct
