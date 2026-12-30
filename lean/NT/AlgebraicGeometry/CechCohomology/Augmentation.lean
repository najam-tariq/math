import NT.AlgebraicGeometry.CechCohomology.DegreeOne
import NT.AlgebraicGeometry.CechCohomology.FixedOpenShift

open Set Topology
open scoped Classical BigOperators

namespace SerreFAC.Cech
noncomputable section

variable {J X : Type*} [LinearOrder J] [TopologicalSpace X]

def two (i j : J) (h : i<j) : Tuple J 1 := by
  refine ⟨Fin.cons i (fun _ => j),?_⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Fin.cons]
  exact h

omit [TopologicalSpace X] in
@[simp] theorem two_zero (i j : J) (h : i<j) : (two i j h).val 0=i := rfl

omit [TopologicalSpace X] in
@[simp] theorem two_one (i j : J) (h : i<j) : (two i j h).val 1=j := rfl

def row0 {U : J → Set X} {A : Set X} (c : cochains U A 0) (j : J) :
    LocallyConstant ↥(U j∩A) ℤ :=
  pull (by rw [domain_single]) (c (single j))

theorem row0_agree {U : J → Set X} {A : Set X} {c : cochains U A 0} (hc : δ c=0)
    {x : X} (ha : x∈A) (i j : J) (hi : x∈U i) (hj : x∈U j) :
    row0 c i ⟨x,hi,ha⟩=row0 c j ⟨x,hj,ha⟩ := by
  have ordered (i j : J) (h : i<j) (hi : x∈U i) (hj : x∈U j) :
      row0 c i ⟨x,hi,ha⟩=row0 c j ⟨x,hj,ha⟩ := by
    let t := two i j h
    have hx : x∈domain U t := by
      intro a
      fin_cases a
      · exact hi
      · exact hj
    have hz := DFunLike.congr_fun (congrFun hc t) (⟨x,hx,ha⟩ : ↥(domain U t∩A))
    have fzero : face t 0=single j := by
      apply Subtype.ext
      funext a
      rw [Fin.eq_zero a]
      rfl
    have fone : face t 1=single i := by
      apply Subtype.ext
      funext a
      rw [Fin.eq_zero a]
      rfl
    rw [δ_value,Fin.sum_univ_two] at hz
    have hzero : c (face t 0) ⟨x,face_inclusion U t 0 hx,ha⟩=row0 c j ⟨x,hj,ha⟩ := by
      unfold row0
      rw [pull_apply]
      exact eval_tuple_eq c fzero rfl
    have hone : c (face t 1) ⟨x,face_inclusion U t 1 hx,ha⟩=row0 c i ⟨x,hi,ha⟩ := by
      unfold row0
      rw [pull_apply]
      exact eval_tuple_eq c fone rfl
    rw [hzero,hone] at hz
    simp at hz
    linarith
  obtain h | rfl | h := lt_trichotomy i j
  · exact ordered i j h hi hj
  · rfl
  · exact (ordered j i h hj hi).symm

def sections0 {U : J → Set X} {A : Set X} (s : LocallyConstant ↥A ℤ) : cochains U A 0 :=
  fun _ => pull inter_subset_right s

theorem sections_glue {U : J → Set X} {A : Set X}
    (hopen : ∀ j, IsOpen (U j))
    (hcover : ∀ x∈A, ∃ j, x∈U j)
    {c : cochains U A 0} (hc : δ c=0) :
    ∃ s : LocallyConstant ↥A ℤ, sections0 s=c := by
  let choice (x : ↥A) := Classical.choose (hcover x.val x.property)
  have choice_mem (x : ↥A) : x.val∈U (choice x) := Classical.choose_spec (hcover x.val x.property)
  let f (x : ↥A) : ℤ := row0 c (choice x) ⟨x.val,choice_mem x,x.property⟩
  have f_eq (x : ↥A) (j : J) (hj : x.val∈U j) :
      f x=row0 c j ⟨x.val,hj,x.property⟩ :=
    row0_agree hc x.property (choice x) j (choice_mem x) hj
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    let j := choice x
    let xj : ↥(U j∩A) := ⟨x.val,choice_mem x,x.property⟩
    obtain ⟨V,hV,hxV,hconst⟩ := (row0 c j).isLocallyConstant.exists_open xj
    let inc : ↥(U j∩A) → ↥A := Set.inclusion inter_subset_right
    have hopenInc : IsOpenEmbedding inc := by
      let e : ↥(U j∩A) ≃ₜ ↥(A∩U j) := {
        toFun := fun x => ⟨x.val,x.property.2,x.property.1⟩
        invFun := fun x => ⟨x.val,x.property.2,x.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      exact (interInclusion_open (hopen j)).comp e.isOpenEmbedding
    refine ⟨inc '' V,hopenInc.isOpenMap _ hV,⟨xj,hxV,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (f_eq (inc y) j y.property.1).trans
      ((hconst y hy).trans (f_eq (inc xj) j xj.property.1).symm)
  refine ⟨⟨f,hf⟩,cochain_ext fun t x => ?_⟩
  let j := t.val 0
  have ht : single j=t := single_eq t
  change f ⟨x.val,x.property.2⟩=c t x
  apply (f_eq _ j (x.property.1 0)).trans
  unfold row0
  rw [pull_apply]
  exact eval_tuple_eq c ht rfl

def topSection {U : J → Set X} {A E : Set X} (s : LocallyConstant ↥(A∩E) ℤ) :
    cochains (added U E) A 0 := fun t =>
  if h : t=single ⊤ then pull
    (show domain (added U E) t∩A ⊆ A∩E by
      rw [h,domain_single,added_top]
      exact fun _ hx => ⟨hx.2,hx.1⟩) s
  else 0

theorem forget_topSection {U : J → Set X} {A E : Set X} (s : LocallyConstant ↥(A∩E) ℤ) :
    forget U E A 0 (topSection s)=0 := by
  apply cochain_ext
  intro t x
  have ht : oldTuple t ≠ single (⊤ : WithTop J) := by
    intro h
    have he := congrArg (fun r : Tuple (WithTop J) 0 => r.val 0) h
    exact WithTop.coe_ne_top he
  change topSection s (oldTuple t) x=0
  simp [topSection,ht,LocallyConstant.zero_apply]

theorem topSection_d {U : J → Set X} {A E : Set X} (s : LocallyConstant ↥(A∩E) ℤ) :
    kernelReading (δ (topSection (U := U) s))=sections0 s := by
  apply cochain_ext
  intro t x
  rw [kernel_value,δ_value,Fin.sum_univ_two]
  have h0 : face (appendTop t) 0=single (⊤ : WithTop J) := by
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    rfl
  have h1 : face (appendTop t) 1=oldTuple t := append_last_face t
  have hnot : face (appendTop t) 1≠single (⊤ : WithTop J) := by
    rw [h1]
    intro he
    exact WithTop.coe_ne_top (congrArg (fun r : Tuple (WithTop J) 0 => r.val 0) he)
  simp [topSection,h0,hnot,sections0]

theorem added_exact_one {U : J → Set X} {A E : Set X}
    (hopen : ∀ j, IsOpen (U j)) (hcover : ∀ x∈A, ∃ j, x∈U j)
    (ha : AllExact U A 0) : AllExact (added U E) A 0 := by
  intro c hc
  let p := forgetComplex U E A
  obtain ⟨u,hu,hz⟩ := p.kernel_surjects 0 ha c hc
  change cochains (added U E) A 0 at u
  have hker : forget U E A 1 (c-δ u)=0 := hz
  have hclosed : δ (c-δ u)=0 := hu
  have hRead : δ (kernelReading (c-δ u))=0 := by
    rw [← kernel_reading_commutes _ hker,hclosed]
    rfl
  obtain ⟨s,hs⟩ := sections_glue hopen (fun x hx => hcover x hx.1) hRead
  have hd0 : forget U E A 1 (δ (topSection s))=0 := by
    rw [forget_commutes,forget_topSection]
    exact map_zero (dHom U A 0)
  have hd : δ (topSection s)=c-δ u :=
    kernel_reading_injective hd0 hker ((topSection_d s).trans hs)
  refine ⟨topSection s+u,?_⟩
  change (dHom (added U E) A 0) (topSection s+u)=c
  rw [map_add]
  change δ (topSection s)+δ u=c
  rw [hd,sub_add_cancel]

theorem added_exact_all {U : J → Set X} {A E : Set X}
    (hopen : ∀ j, IsOpen (U j)) (hcover : ∀ x∈A, ∃ j, x∈U j)
    (ha : ∀ n, AllExact U A n) (he : ∀ n, AllExact U (A∩E) n) :
    ∀ n, AllExact (added U E) A n
  | 0 => added_exact_one hopen hcover (ha 0)
  | n+1 => (added_shift_exactness (ha n) (ha (n+1))).mpr (he n)

#print axioms sections_glue
#print axioms added_exact_one
#print axioms added_exact_all

end
end SerreFAC.Cech
