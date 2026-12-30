import NT.RepresentationTheory.SymplecticSaturation.Computed

namespace KTSymplectic
open Finset
set_option maxHeartbeats 900000

def rootImage (x : Box) : Weight :=
  ⟨x.a, (x.b:ℤ)-x.a, (x.c:ℤ)-x.b, 2*(x.d:ℤ)-x.c⟩

def rawBox (x : Box) : Weight := ⟨x.a,x.b,x.c,2*(x.d:ℤ)⟩

theorem prefix_injective : Function.Injective prefixCoords := by
  intro x y h
  have h₁ := congrArg V4.a h
  have h₂ := congrArg V4.b h
  have h₃ := congrArg V4.c h
  have h₄ := congrArg V4.d h
  change x.a=y.a at h₁
  change x.a+x.b=y.a+y.b at h₂
  change x.a+x.b+x.c=y.a+y.b+y.c at h₃
  change x.a+x.b+x.c+x.d=y.a+y.b+y.c+y.d at h₄
  exact V4.ext4 h₁ (by omega) (by omega) (by omega)

theorem prefix_rootImage (d : Box) : prefixCoords (rootImage d)=rawBox d := by
  apply V4.ext4 <;> unfold prefixCoords rootImage rawBox <;> dsimp <;> ring

theorem rootImage_add (x y : Box) : rootImage (x+y)=rootImage x+rootImage y := by
  apply V4.ext4 <;> simp only [rootImage,V4.add_a,V4.add_b,V4.add_c,V4.add_d,Nat.cast_add] <;> ring

theorem rootImage_sub {x y : Box} (h : y ≤ x) : rootImage (x-y)=rootImage x-rootImage y := by
  rcases (V4.le_def y x).1 h with ⟨ha,hb,hc,hd⟩
  apply V4.ext4 <;>
    simp only [rootImage,V4.sub_a,V4.sub_b,V4.sub_c,V4.sub_d,Nat.cast_sub ha,Nat.cast_sub hb,
      Nat.cast_sub hc,Nat.cast_sub hd] <;> ring

theorem rootImage_injective : Function.Injective rootImage := by
  intro x y h
  have he := congrArg prefixCoords h
  rw [prefix_rootImage,prefix_rootImage] at he
  have ha : (x.a:ℤ)=y.a := congrArg V4.a he
  have hb : (x.b:ℤ)=y.b := congrArg V4.b he
  have hc : (x.c:ℤ)=y.c := congrArg V4.c he
  have hd : 2*(x.d:ℤ)=2*(y.d:ℤ) := congrArg V4.d he
  exact V4.ext4 (by omega) (by omega) (by omega) (by omega)

theorem extract_rootImage (d : Box) : extract (rootImage d)=some d := by
  unfold extract
  rw [prefix_rootImage]
  have hn : (0:Weight) ≤ rawBox d := by
    rw [V4.le_def]
    change 0 ≤ (d.a:ℤ) ∧ 0 ≤ (d.b:ℤ) ∧ 0 ≤ (d.c:ℤ) ∧ 0 ≤ (2*(d.d:ℤ))
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  rw [if_pos ⟨hn,by change (2*(d.d:ℤ))%2=0; omega⟩]
  congr 1
  apply V4.ext4 <;> unfold rawBox <;> dsimp <;> omega

theorem rootImage_extract {x : Weight} {d : Box} (h : extract x=some d) : rootImage d=x := by
  have hn : (0:Weight) ≤ prefixCoords x ∧ (prefixCoords x).d % 2=0 := by
    by_contra hn
    unfold extract at h
    rw [if_neg hn] at h
    cases h
  unfold extract at h
  rw [if_pos hn] at h
  injection h with he
  subst d
  apply prefix_injective
  rw [prefix_rootImage]
  rcases (V4.le_def (0:Weight) (prefixCoords x)).1 hn.1 with ⟨ha,hb,hc,hd⟩
  have ha' : 0 ≤ (prefixCoords x).a := ha
  have hb' : 0 ≤ (prefixCoords x).b := hb
  have hc' : 0 ≤ (prefixCoords x).c := hc
  have hd' : 0 ≤ (prefixCoords x).d := hd
  have he := hn.2
  apply V4.ext4 <;> unfold rawBox <;> dsimp <;> omega

theorem extract_eq_some {x : Weight} {d : Box} : extract x=some d ↔ rootImage d=x := by
  refine ⟨rootImage_extract,?_⟩
  rintro rfl
  exact extract_rootImage _

theorem sub_twice_fit {D a b : Box} (h : a+b ≤ D) :
    extract (rootImage D-rootImage a-rootImage b)=some (D-a-b) := by
  have ha : a≤D := by
    rcases (V4.le_def _ _).1 h with ⟨h₁,h₂,h₃,h₄⟩
    rw [V4.le_def]
    simp only [V4.add_a,V4.add_b,V4.add_c,V4.add_d] at h₁ h₂ h₃ h₄
    omega
  have hb : b≤D-a := by
    rcases (V4.le_def _ _).1 h with ⟨h₁,h₂,h₃,h₄⟩
    rw [V4.le_def]
    simp only [V4.add_a,V4.add_b,V4.add_c,V4.add_d] at h₁ h₂ h₃ h₄
    simp only [V4.sub_a,V4.sub_b,V4.sub_c,V4.sub_d]
    omega
  rw [←rootImage_sub ha,←rootImage_sub hb,extract_rootImage]

theorem sub_twice_notfit {D a b : Box} (h : ¬a+b ≤ D) :
    extract (rootImage D-rootImage a-rootImage b)=none := by
  cases ht : extract (rootImage D-rootImage a-rootImage b) with
  | none => rfl
  | some e =>
    have he := rootImage_extract ht
    have hp := congrArg prefixCoords he
    have hd : a+b≤D := by
      rw [V4.le_def]
      have h₁ := congrArg V4.a hp
      have h₂ := congrArg V4.b hp
      have h₃ := congrArg V4.c hp
      have h₄ := congrArg V4.d hp
      -- The prefixCoords map is linear and rawBox embeds the nonnegative orthant.
      change (prefixCoords (rootImage e)).a =
        (prefixCoords (rootImage D-rootImage a-rootImage b)).a at h₁
      have hSub (x y : Weight) : prefixCoords (x-y)=prefixCoords x-prefixCoords y := by
        apply V4.ext4 <;> simp only [prefixCoords,V4.sub_a,V4.sub_b,V4.sub_c,V4.sub_d] <;> ring
      rw [hSub,hSub,prefix_rootImage,prefix_rootImage,prefix_rootImage,prefix_rootImage] at hp
      have e₁ := congrArg V4.a hp
      have e₂ := congrArg V4.b hp
      have e₃ := congrArg V4.c hp
      have e₄ := congrArg V4.d hp
      simp only [rawBox,V4.sub_a,V4.sub_b,V4.sub_c,V4.sub_d] at e₁ e₂ e₃ e₄
      simp only [V4.add_a,V4.add_b,V4.add_c,V4.add_d]
      omega
    exact (h hd).elim

def displacementsFit (a : Weight) : Bool :=
  weylTerms.all (fun w => (extract (displacement a w)).isSome)

theorem displacementsFit_has {a : Weight} (h : displacementsFit a = true)
    {w : List Nat × Nat} (hw : w∈weylTerms) :
    ∃ d, extract (displacement a w)=some d := by
  have h' := List.all_eq_true.mp h w hw
  cases he : extract (displacement a w) with
  | none => simp [he] at h'
  | some d => exact ⟨d,rfl⟩

theorem le_of_add_le_left {a b D : Box} (h : a+b ≤ D) : a≤D := by
  rcases (V4.le_def _ _).1 h with ⟨ha,hb,hc,hd⟩
  rw [V4.le_def]
  simp only [V4.add_a,V4.add_b,V4.add_c,V4.add_d] at ha hb hc hd
  omega

theorem le_of_add_le_right {a b D : Box} (h : a+b ≤ D) : b≤D := by
  rcases (V4.le_def _ _).1 h with ⟨ha,hb,hc,hd⟩
  rw [V4.le_def]
  simp only [V4.add_a,V4.add_b,V4.add_c,V4.add_d] at ha hb hc hd
  omega

def listSum {A : Type*} (L : List A) (f : A→ℤ) : ℤ := (L.map f).sum

theorem listSum_congr {A : Type*} (L : List A) {f g : A→ℤ}
    (h : ∀ a∈L, f a=g a) : listSum L f=listSum L g := by
  unfold listSum
  rw [List.map_congr_left h]

theorem listSum_pairs {A B : Type*} (L : List A) (R : List B) (f : A→B→ℤ) :
    (L.flatMap (fun a => R.map (f a))).sum = listSum L (fun a => listSum R (f a)) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [listSum,ih,List.sum_append]

theorem listSum_filter {A B : Type*} (L : List A) (cl : A→Option B) (f : B→ℤ) :
    listSum (L.filterMap cl) f = listSum L (fun a => (cl a).elim 0 f) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold listSum at ih
    cases he : cl a <;> simp [listSum,he,ih]

def clipTerm (a : Weight) (D : Box) (w : List Nat × Nat) : Option (Box×ℤ) :=
  match extract (displacement a w) with
  | none => none
  | some d => if d ≤ D then some (d,weylSign w.1 w.2) else none

theorem exact_clipped_eq {a b c : Weight} {D : Box} (h : extract (a+b-c)=some D)
    (ha : displacementsFit a=true) (hb : displacementsFit b=true) :
    direct a b c=evalBox a b D := by
  unfold direct evalBox
  rw [listSum_pairs,listSum_pairs]
  change _ = listSum (weylTerms.filterMap (clipTerm a D)) (fun u =>
    listSum (weylTerms.filterMap (clipTerm b D)) (fun v =>
      if u.1+v.1≤D then u.2*v.2*(partition otherRoots (D-u.1-v.1):ℤ) else 0))
  rw [listSum_filter]
  apply listSum_congr
  intro w hw
  obtain ⟨u,hu⟩ := displacementsFit_has ha hw
  have he := rootImage_extract h
  have heu := rootImage_extract hu
  by_cases hUD : u≤D
  · simp only [clipTerm,hu,if_pos hUD,Option.elim]
    rw [listSum_filter]
    apply listSum_congr
    intro v hv
    obtain ⟨b₀,hv₀⟩ := displacementsFit_has hb hv
    have hev := rootImage_extract hv₀
    by_cases hFit : u+b₀ ≤ D
    · have hBD := le_of_add_le_right hFit
      rw [←he,←heu,←hev]
      simp [clipTerm,extract_rootImage,hBD,hFit,kostant,sub_twice_fit hFit]
    · have hNot := sub_twice_notfit hFit
      rw [←he,←heu,←hev]
      by_cases hbD : b₀≤D <;> simp [clipTerm,extract_rootImage,hbD,hFit,kostant,hNot]
  · simp only [clipTerm,hu,if_neg hUD,Option.elim]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hz
    obtain ⟨b₀,hv₀⟩ := displacementsFit_has hb hv
    have hev := rootImage_extract hv₀
    have hNot : ¬u+b₀≤D := fun hFit => hUD (le_of_add_le_left hFit)
    rw [←he,←heu,←hev]
    simp [kostant,sub_twice_notfit hNot]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem direct_one : direct mu nu lambda=0 := by
  rw [exact_clipped_eq (D := ⟨4,6,4,1⟩) (by decide) (by decide) (by decide)]
  exact box_one

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem direct_two : direct (mu.times 2) (nu.times 2) (lambda.times 2)=1 := by
  rw [exact_clipped_eq (D := ⟨8,12,8,2⟩) (by decide) (by decide) (by decide)]
  exact box_two

#print axioms direct_one
#print axioms direct_two
end KTSymplectic
