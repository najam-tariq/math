import NT.Shared.EndRepresentations.Projective
import NT.Shared.EndRepresentations.Deformation

namespace FGEnds
open Rep

noncomputable section

def active {G : Type*} (a b : G) : Fin 4 → G := ![a,b,b,a]

theorem active_boundary {G : Type*} [Group G] (a b : G) : boundary (active a b) = 1 := by
  change stamp a b * stamp b a = 1
  unfold stamp
  group

def deployed (p a b : PS) : Rep Page PS :=
  Rep.make 1 (fun j i =>
    if j = 0 then active a b i
    else if j = 2 then conjugate p (active a b i)
    else 1) (by
      intro j
      dsimp only
      split_ifs
      · exact active_boundary _ _
      · rw [boundary_conjugate,active_boundary,conjugate_one]
      · simp [boundary,stamp])

def witness (s : ℂ) : Rep Page PS := deployed (project (P s)) (project A) (project D)

def interiorWord : BookGroup Page := generator (some (0,0)) * generator (some (2,0))

theorem eval_interior_word (s : ℂ) :
    (witness s).eval interiorWord = project (A * (P s*A*(P s)⁻¹)) := by
  rw [interiorWord,map_mul,eval_generator,eval_generator]
  simp [witness,deployed,Rep.make,active,conjugate,map_mul,map_inv]

theorem witnesses_distinct : ¬ Rep.IsConjugate (witness 1) (witness 2) := by
  rintro ⟨g,h⟩
  have he := congrArg (fun r : Rep Page PS => squaredTrace (r.eval interiorWord)) h
  dsimp only at he
  rw [Rep.eval_conjugated,conjugate,squaredTrace_conjugation,eval_interior_word,eval_interior_word] at he
  exact cross_distinguishes he

def transition (e : End) (p q : PS) : PS :=
  if e = 1 ∨ e = 2 then q*p⁻¹ else 1

theorem same_end (p q a b : PS) (e : End) :
    ((deployed p a b).pull (adjacent e)).conjugated (transition e p q) =
      (deployed q a b).pull (adjacent e) := by
  apply Subtype.ext
  funext i
  cases i with
  | none => exact conjugate_one _
  | some ij =>
    obtain ⟨k,i⟩ := ij
    fin_cases e <;> cases k <;>
      simp [deployed,Rep.make,Rep.pull,Rep.conjugated,adjacent,transition,
        conjugate_comp,mul_assoc]

theorem product_witnesses_distinct (h : Rep Page PS) :
    ¬ Rep.IsConjugate (h.pair (witness 1)) (h.pair (witness 2)) := by
  rintro ⟨g,hg⟩
  apply witnesses_distinct
  refine ⟨g.2,?_⟩
  apply Subtype.ext
  funext i
  exact congrArg Prod.snd (congrFun (congrArg Subtype.val hg) i)

theorem product_ends_agree (h : Rep Page PS) (e : End) (s t : ℂ) :
    restrictClass (adjacent e) (cls (h.pair (witness s))) =
      restrictClass (adjacent e) (cls (h.pair (witness t))) := by
  simp only [restrictClass_cls,pull_pair]
  apply cls_eq.mpr
  refine ⟨(1,transition e (project (P s)) (project (P t))),?_⟩
  apply Subtype.ext
  funext i
  apply Prod.ext
  · exact one_conjugate _
  · exact congrFun (congrArg Subtype.val (same_end _ _ _ _ e)) i

theorem deployed_continuous (p : PS) :
    Continuous (fun v : PS × PS => deployed p v.1 v.2) := by
  apply continuous_of_coord
  intro i
  cases i with
  | none => exact continuous_const
  | some q =>
    obtain ⟨j,k⟩ := q
    change Continuous (fun v : PS × PS =>
      if j = 0 then active v.1 v.2 k
      else if j = 2 then conjugate p (active v.1 v.2 k)
      else 1)
    have hc : Continuous (fun v : PS × PS => active v.1 v.2 k) := by
      fin_cases k <;> first | exact continuous_fst | exact continuous_snd
    split_ifs
    · exact hc
    · exact (continuous_const.mul hc).mul continuous_const
    · exact continuous_const

theorem continuous_witness : Continuous witness := by
  have hp : Continuous (fun s => project (P s)) := continuous_project.comp continuous_P
  apply continuous_of_coord
  intro i
  cases i with
  | none => exact continuous_const
  | some q =>
    obtain ⟨j,k⟩ := q
    change Continuous (fun s : ℂ =>
      if j = 0 then active (project A) (project D) k
      else if j = 2 then conjugate (project (P s)) (active (project A) (project D) k)
      else 1)
    split_ifs
    · exact continuous_const
    · exact (hp.mul continuous_const).mul hp.inv
    · exact continuous_const

theorem deployed_trivial (p : PS) : deployed p 1 1 = Rep.trivial Page PS := by
  apply Subtype.ext
  funext i
  cases i with
  | none => rfl
  | some q => obtain ⟨j,k⟩ := q; fin_cases k <;>
      simp [deployed,Rep.make,Rep.trivial,active]

theorem joined_witness (s : ℂ) : Joined (Rep.trivial Page PS) (witness s) := by
  obtain ⟨pa⟩ := joined_PS (project A)
  obtain ⟨pb⟩ := joined_PS (project D)
  have p := (pa.prod pb).map (deployed_continuous (project (P s)))
  exact ⟨by simpa only [deployed_trivial,witness] using p⟩

#print axioms witnesses_distinct
#print axioms product_ends_agree

end
end FGEnds
