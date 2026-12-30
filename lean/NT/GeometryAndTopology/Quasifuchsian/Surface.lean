import Mathlib

namespace FGProduct

open Set Topology
open scoped MatrixGroups

variable {G H : Type*} [Group G] [Group H]

def bracket (a b : G) : G := a*b*a⁻¹*b⁻¹

def boundary (m : Fin 4 → G) : G := bracket (m 0) (m 1) * bracket (m 2) (m 3)

theorem boundary_map (f : G →* H) (m : Fin 4 → G) :
    boundary (f ∘ m) = f (boundary m) := by simp [boundary,bracket]

def genusTwoRel : FreeGroup (Fin 4) := boundary FreeGroup.of

def genusTwoRels : Set (FreeGroup (Fin 4)) := {genusTwoRel}

abbrev Surface := PresentedGroup genusTwoRels

def gen (i : Fin 4) : Surface := PresentedGroup.of i

theorem genus_two_relation : boundary gen = 1 := by
  have h := PresentedGroup.one_of_mem (rels := genusTwoRels) (x := genusTwoRel) (by simp [genusTwoRels])
  exact (boundary_map (PresentedGroup.mk genusTwoRels) FreeGroup.of).trans h

/-- A marked representation of the genus-two surface group. -/
abbrev Rep (G : Type*) [Group G] := {m : Fin 4 → G // boundary m = 1}

def Rep.eval (r : Rep G) : Surface →* G :=
  PresentedGroup.toGroup (f := r.val) (by
    intro v hv
    have h : v=genusTwoRel := hv
    subst v
    simpa only [genusTwoRel,boundary,bracket,map_mul,map_inv,FreeGroup.lift_apply_of] using r.property)

@[simp] theorem Rep.eval_gen (r : Rep G) (i : Fin 4) : r.eval (gen i) = r.val i :=
  PresentedGroup.toGroup.of _

def Rep.fromHom (r : Surface →* G) : Rep G :=
  ⟨r ∘ gen,by rw [boundary_map,genus_two_relation,map_one]⟩

@[simp] theorem Rep.eval_fromHom (r : Surface →* G) : (Rep.fromHom r).eval = r := by
  apply PresentedGroup.ext
  intro i
  exact Rep.eval_gen _ _

@[simp] theorem Rep.fromHom_eval (r : Rep G) : Rep.fromHom r.eval = r := by
  apply Subtype.ext
  funext i
  exact Rep.eval_gen _ _

def Rep.post (f : G →* H) (r : Rep G) : Rep H :=
  ⟨f ∘ r.val,by rw [boundary_map,r.property,map_one]⟩

@[simp] theorem Rep.eval_post (f : G →* H) (r : Rep G) :
    (r.post f).eval = f.comp r.eval := by
  apply PresentedGroup.ext
  intro i
  change (r.post f).eval (gen i) = f (r.eval (gen i))
  simp [Rep.post]

def Rep.pair (r : Rep G) (s : Rep H) : Rep (G × H) :=
  ⟨fun i => (r.val i,s.val i),Prod.ext r.property s.property⟩

@[simp] theorem Rep.eval_pair (r : Rep G) (s : Rep H) :
    (r.pair s).eval = r.eval.prod s.eval := by
  apply PresentedGroup.ext
  intro i
  change (r.pair s).eval (gen i) = (r.eval (gen i),s.eval (gen i))
  simp [Rep.pair]

def conj (g x : G) : G := g*x*g⁻¹

def conjHom (g : G) : G →* G where
  toFun := conj g
  map_one' := by simp [conj]
  map_mul' x y := by unfold conj; group

def Rep.conjugated (r : Rep G) (g : G) : Rep G := r.post (conjHom g)

@[simp] theorem Rep.conjugated_one (r : Rep G) : r.conjugated 1 = r := by
  apply Subtype.ext
  funext i
  change 1 * r.val i * (1:G)⁻¹ = _
  simp

theorem Rep.conjugated_comp (r : Rep G) (g h : G) :
    (r.conjugated h).conjugated g = r.conjugated (g*h) := by
  apply Subtype.ext
  funext i
  change conj g (conj h (r.val i)) = conj (g*h) (r.val i)
  unfold conj
  group

def orbitSetoid (G : Type*) [Group G] : Setoid (Rep G) where
  r a b := ∃ g, a.conjugated g = b
  iseqv :=
    ⟨fun a => ⟨1,a.conjugated_one⟩,fun {a b} ⟨g,h⟩ => ⟨g⁻¹,by
      rw [← h,Rep.conjugated_comp,inv_mul_cancel,Rep.conjugated_one]⟩,
    fun {a b c} ⟨g,h⟩ ⟨i,j⟩ => ⟨i*g,by rw [← Rep.conjugated_comp,h,j]⟩⟩

abbrev Orbit (G : Type*) [Group G] := Quotient (orbitSetoid G)

def cl (r : Rep G) : Orbit G := @Quotient.mk' (Rep G) (orbitSetoid G) r

theorem cl_eq {a b : Rep G} : cl a = cl b ↔ ∃ g, a.conjugated g = b :=
  @Quotient.eq _ (orbitSetoid G) a b

@[simp] theorem cl_conjugated (r : Rep G) (g : G) : cl (r.conjugated g) = cl r :=
  (cl_eq.mpr ⟨g,rfl⟩).symm

theorem cl_surjective : Function.Surjective (cl : Rep G → Orbit G) := @Quotient.mk'_surjective (Rep G) (orbitSetoid G)

variable [TopologicalSpace G] [TopologicalSpace H]

theorem Rep.continuous_of_coord {X : Type*} [TopologicalSpace X] (f : X → Rep G)
    (h : ∀ i, Continuous fun x => (f x).val i) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi h)

theorem Rep.coordinate_continuous (i : Fin 4) : Continuous fun r : Rep G => r.val i :=
  (continuous_apply i).comp continuous_subtype_val

theorem Rep.continuous_pair : Continuous (fun p : Rep G × Rep H => p.1.pair p.2) := by
  apply continuous_of_coord
  intro i
  exact ((coordinate_continuous i).comp continuous_fst).prodMk
    ((coordinate_continuous i).comp continuous_snd)

theorem Rep.continuous_post (f : G →* H) (h : Continuous f) :
    Continuous (fun r : Rep G => r.post f) := by
  apply continuous_of_coord
  intro i
  exact h.comp (coordinate_continuous i)

theorem cl_continuous : Continuous (cl : Rep G → Orbit G) :=
  @continuous_quotient_mk' (Rep G) _ (orbitSetoid G)

theorem cl_isQuotient : IsQuotientMap (cl : Rep G → Orbit G) :=
  @isQuotientMap_quotient_mk' (Rep G) _ (orbitSetoid G)

variable [IsTopologicalGroup G]

theorem Rep.continuous_conjugated (g : G) :
    Continuous (fun r : Rep G => r.conjugated g) := by
  apply continuous_of_coord
  intro i
  exact (continuous_const.mul (coordinate_continuous i)).mul continuous_const

theorem cl_open : IsOpenMap (cl : Rep G → Orbit G) := by
  intro s hs
  apply cl_isQuotient.isOpen_preimage.mp
  have he : cl ⁻¹' (cl '' s) =
      ⋃ g : G, (fun r : Rep G => r.conjugated g) ⁻¹' s := by
    ext r
    constructor
    · rintro ⟨q,hq,hqr⟩
      obtain ⟨g,he⟩ := cl_eq.mp hqr.symm
      exact mem_iUnion.mpr ⟨g,show r.conjugated g ∈ s from he.symm ▸ hq⟩
    · intro hr
      obtain ⟨g,hg⟩ := mem_iUnion.mp hr
      exact ⟨r.conjugated g,hg,cl_conjugated _ _⟩
  rw [he]
  exact isOpen_iUnion (fun g => hs.preimage (Rep.continuous_conjugated g))

theorem cl_openQuotient : IsOpenQuotientMap (cl : Rep G → Orbit G) :=
  ⟨cl_surjective,cl_continuous,cl_open⟩

/-- The topology on finite marked tuples is also the usual pointwise
topology on the representation space of the surface group. -/
theorem Rep.continuous_eval (w : Surface) :
    Continuous (fun r : Rep G => r.eval w) := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective genusTwoRels w
  induction w using FreeGroup.induction_on with
  | C1 =>
    simpa only [map_one] using (continuous_const : Continuous (fun _ : Rep G => (1 : G)))
  | of i =>
    change Continuous (fun r : Rep G => r.eval (gen i))
    simpa only [eval_gen] using (coordinate_continuous (G := G) i)
  | inv_of i ih => simpa only [map_inv] using ih.inv
  | mul x y hx hy => simpa only [map_mul] using hx.mul hy

end FGProduct
