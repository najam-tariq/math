import NT.AlgebraicGeometry.CechCohomology.Augmentation

open Set
open scoped Classical BigOperators

namespace SerreFAC.Cech
noncomputable section

variable {J X : Type*} [LinearOrder J] [TopologicalSpace X]

def liftOrdinary {U : J → Set X} {E A : Set X} {n : ℕ} (c : cochains U A n) :
    cochains (added U E) A n := fun t =>
  if h : ∀ i, t.val i≠⊤ then
    pull (show domain (added U E) t∩A ⊆ domain U (withoutTop t h)∩A by
      rw [← old_domain U E,old_withoutTop]) (c (withoutTop t h))
  else 0

@[simp] theorem forget_liftOrdinary {U : J → Set X} {E A : Set X} {n : ℕ} (c : cochains U A n) :
    forget U E A n (liftOrdinary c)=c := by
  apply cochain_ext
  intro t x
  let h : ∀ i, (oldTuple t).val i≠⊤ := fun _ => WithTop.coe_ne_top
  change liftOrdinary c (oldTuple t) x = c t x
  simp only [liftOrdinary,dif_pos h,pull_apply]
  exact eval_tuple_eq c (withoutTop_old t) rfl

theorem ordinary_vanishes {U : J → Set X} {E A : Set X} {n : ℕ} (c : cochains U A n)
    (t : Tuple (WithTop J) n) (h : ∃ i, t.val i=⊤) :
    liftOrdinary (E := E) c t=0 := by
  obtain ⟨i,hi⟩ := h
  have hn : ¬∀ i, t.val i≠⊤ := fun hf => hf i hi
  simp [liftOrdinary,hn]

def readHom (U : J → Set X) (E A : Set X) (n : ℕ) :
    cochains (added U E) A (n+1) →+ cochains U (A∩E) n where
  toFun := kernelReading
  map_zero' := rfl
  map_add' := by intros; rfl

theorem combined_inj {U : J → Set X} {E A : Set X} {n : ℕ}
    {c d : cochains (added U E) A (n+1)} (h₁ : forget U E A (n+1) c=forget U E A (n+1) d)
    (h₂ : kernelReading c=kernelReading d) : c=d := by
  apply sub_eq_zero.mp
  apply kernel_reading_injective (d := 0)
  · rw [map_sub,h₁,sub_self]
  · exact map_zero _
  · change readHom U E A n (c-d)=readHom U E A n 0
    rw [map_sub,map_zero,sub_eq_zero]
    exact h₂

theorem read_d_formula {U : J → Set X} {E A : Set X} {n : ℕ}
    (c : cochains (added U E) A (n+1)) :
    kernelReading (δ c) = δ (kernelReading c) +
      ((-1:ℤ)^(n+2)) • restrict (inter_subset_left : A∩E ⊆ A) (forget U E A (n+1) c) := by
  apply cochain_ext
  intro t x
  simp only [kernel_value,δ_value,Pi.add_apply,LocallyConstant.add_apply,zsmul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_castSucc]
    congr 1
    exact eval_tuple_eq c (append_face t i) rfl
  · change (-1:ℤ)^(n+2) * c (face (appendTop t) (Fin.last (n+2))) _ =
      (-1:ℤ)^(n+2) * c (oldTuple t) _
    congr 1
    exact eval_tuple_eq c (append_last_face t) rfl

omit [TopologicalSpace X] in
theorem face_app_contains_top {n : ℕ} (t : Tuple J n) (i : Fin (n+1)) :
    ∃ k, (face (appendTop t) i.castSucc).val k=⊤ := by
  refine ⟨Fin.last n,?_⟩
  have h : i.castSucc ≤ (Fin.last n).castSucc :=
    Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)
  simp only [face,appendTop,Function.comp_apply,Fin.succAbove_of_le_castSucc _ _ h,
    Fin.succ_last,Fin.snoc_last]

theorem read_d_liftOrdinary {U : J → Set X} {E A : Set X} {n : ℕ} (c : cochains U A n) :
    kernelReading (δ (liftOrdinary c)) =
      ((-1:ℤ)^(n+1)) • restrict (inter_subset_left : A∩E ⊆ A) c := by
  apply cochain_ext
  intro t x
  simp only [kernel_value,δ_value,Pi.smul_apply,zsmul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  -- State the vanishing of each early term on its exact domain.
  have H : ∀ i : Fin (n+1), ∀ y, liftOrdinary (E := E) c
      (face (appendTop t) i.castSucc) y=0 := by
    intro i y
    rw [ordinary_vanishes c _ (face_app_contains_top t i)]
    rfl
  simp only [H,mul_zero,Finset.sum_const_zero,zero_add]
  congr 1
  have he : liftOrdinary (E := E) c (oldTuple t) ⟨x.val,x.property.1,x.property.2.1⟩ =
      c t ⟨x.val,x.property.1,x.property.2.1⟩ :=
    DFunLike.congr_fun (congrFun (forget_liftOrdinary (E := E) c) t) _
  exact (eval_tuple_eq (liftOrdinary (E := E) c) (append_last_face t) rfl).trans he

theorem sign_squared (n : ℕ) : ((-1:ℤ)^n)*((-1:ℤ)^n)=1 := by
  rw [← mul_pow]
  norm_num

def rToSame {U : J → Set X} {A : Set X} {n : ℕ} (c : cochains U A n) : cochains U (A∩A) n :=
  restrict inter_subset_left c

def rFromSame {U : J → Set X} {A : Set X} {n : ℕ} (c : cochains U (A∩A) n) : cochains U A n :=
  restrict (subset_inter subset_rfl subset_rfl) c

theorem rToFromSame {U : J → Set X} {A : Set X} {n : ℕ} (c : cochains U (A∩A) n) :
    rToSame (rFromSame c)=c := rfl
theorem rFromToSame {U : J → Set X} {A : Set X} {n : ℕ} (c : cochains U A n) :
    rFromSame (rToSame c)=c := rfl

theorem added_full_exact {U : J → Set X} {A : Set X} (n : ℕ) :
    AllExact (added U A) A n := by
  intro c hc
  let r := rFromSame (kernelReading c)
  let ε : ℤ := (-1)^(n+1)
  let u : cochains (added U A) A n := ε • liftOrdinary r
  have hform := read_d_formula c
  rw [hc] at hform
  have hold : δ r = ε • forget U A A (n+1) c := by
    apply cochain_ext
    intro t x
    have h := congrArg (fun f : cochains U (A∩A) (n+1) =>
      f t ⟨x.val,x.property.1,x.property.2,x.property.2⟩) hform
    change (0:ℤ) = δ (kernelReading c) t ⟨x.val,x.property.1,x.property.2,x.property.2⟩ +
      ((-1:ℤ)^(n+2)) • (forget U A A (n+1) c) t x at h
    change δ (restrict (subset_inter subset_rfl subset_rfl) (kernelReading c)) t x =
      ε • (forget U A A (n+1) c) t x
    rw [← restrict_δ,restrict_value]
    rw [zsmul_eq_mul,pow_succ] at h
    simp only [Int.cast_id] at h
    rw [zsmul_eq_mul]
    dsimp [ε]
    linarith only [h]
  have hu : δ u = ε • δ (liftOrdinary r) := map_zsmul (dHom (added U A) A n) _ _
  refine ⟨u, combined_inj ?_ ?_⟩
  · rw [hu, map_zsmul,forget_commutes,forget_liftOrdinary,hold,smul_smul,sign_squared,one_smul]
  · change readHom U A A n (δ u)=_
    rw [hu,map_zsmul]
    change ε • kernelReading (δ (liftOrdinary r))=_
    rw [read_d_liftOrdinary,smul_smul,sign_squared,one_smul]
    exact rToFromSame _

#print axioms read_d_formula
#print axioms added_full_exact

end
end SerreFAC.Cech
