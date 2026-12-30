import Mathlib

open Real Set
open scoped Matrix

namespace GromovVisual
noncomputable section

abbrev Vec := Fin 4 → ℝ

def dot (x y : Vec) : ℝ := -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

theorem dot_comm (x y : Vec) : dot x y = dot y x := by unfold dot; ring

theorem dot_add (x y z : Vec) : dot (x+y) z = dot x z+dot y z := by
  simp [dot,Pi.add_apply]; ring

theorem dot_sub (x y z : Vec) : dot (x-y) z = dot x z-dot y z := by
  simp [dot,Pi.sub_apply]; ring

theorem dot_smul (a : ℝ) (x y : Vec) : dot (a • x) y = a*dot x y := by
  simp [dot,Pi.smul_apply]; ring

theorem dot_add_right (x y z : Vec) : dot x (y+z) = dot x y+dot x z := by
  rw [dot_comm x, dot_add,dot_comm y,dot_comm z]

theorem dot_sub_right (x y z : Vec) : dot x (y-z) = dot x y-dot x z := by
  rw [dot_comm x, dot_sub,dot_comm y,dot_comm z]

theorem dot_smul_right (a : ℝ) (x y : Vec) : dot x (a • y) = a*dot x y := by
  rw [dot_comm x,dot_smul,dot_comm y]

def Future (x : Vec) : Prop := 0 < x 0

def H3 : Set Vec := {x | Future x ∧ dot x x = -1}

def Null : Set Vec := {x | Future x ∧ dot x x = 0}

def X (r z θ : ℝ) : Vec :=
  ![cosh r*cosh z,sinh r*cos θ,sinh r*sin θ,cosh r*sinh z]

def Xr (r z θ : ℝ) : Vec :=
  ![sinh r*cosh z,cosh r*cos θ,cosh r*sin θ,sinh r*sinh z]

def Xz (r z : ℝ) : Vec := ![cosh r*sinh z,0,0,cosh r*cosh z]

def Xθ (r θ : ℝ) : Vec := ![0,-sinh r*sin θ,sinh r*cos θ,0]

def E (L : ℝ) : Vec := ![sinh L,cosh L,0,0]

def N (s : ℝ) : Vec := ![sinh s,0,0,cosh s]

def J (e x : Vec) : Vec := x - (2*dot x e) • e

theorem J_preserves_dot {e : Vec} (he : dot e e=1) (x y : Vec) :
    dot (J e x) (J e y) = dot x y := by
  simp [J,dot_sub,dot_sub_right,dot_smul,dot_smul_right,he,dot_comm e y]
  ring

theorem J_flips_dot {e : Vec} (he : dot e e=1) (x : Vec) :
    dot (J e x) e = - dot x e := by
  simp [J,dot_sub,dot_smul,he]; ring

theorem J_twice {e : Vec} (he : dot e e=1) (x : Vec) : J e (J e x) = x := by
  rw [show J e (J e x) = J e x - (2*dot (J e x) e) • e by rfl,J_flips_dot he]
  ext i
  simp [J,Pi.sub_apply]

theorem J_fixed {e x : Vec} (hx : dot x e=0) : J e x = x := by simp [J,hx]

theorem E_unit (L : ℝ) : dot (E L) (E L) = 1 := by
  simp [dot,E]; nlinarith only [cosh_sq_sub_sinh_sq L]

theorem N_unit (s : ℝ) : dot (N s) (N s) = 1 := by
  simp [dot,N]; nlinarith only [cosh_sq_sub_sinh_sq s]

theorem E_perp_N0 (L : ℝ) : dot (N 0) (E L) = 0 := by simp [dot,E,N]

theorem X_in_H3 (r z θ : ℝ) : X r z θ ∈ H3 := by
  refine ⟨mul_pos (cosh_pos _) (cosh_pos _),?_⟩
  have h1 := congrArg (fun u : ℝ => cosh r ^ 2*u) (cosh_sq_sub_sinh_sq z)
  have h2 := congrArg (fun u : ℝ => sinh r ^ 2*u) (sin_sq_add_cos_sq θ)
  simp [X,dot]
  nlinarith only [cosh_sq_sub_sinh_sq r,h1,h2]

theorem dot_plane (r z θ s : ℝ) : dot (X r z θ) (N s) = cosh r*sinh (z-s) := by
  simp [dot,X,N,sinh_sub]; ring

theorem dot_mirror (r z θ L : ℝ) :
    dot (X r z θ) (E L) = sinh r*cos θ*cosh L - cosh r*cosh z*sinh L := by
  simp [X,E,dot]; ring

theorem zero_plane (x : Vec) : dot x (N 0) = x 3 := by simp [N,dot]

theorem J_coord3 (L : ℝ) (x : Vec) : J (E L) x 3 = x 3 := by simp [E,J,Pi.sub_apply]

theorem coord1_le_time {x : Vec} (x0 : Future x) (h : dot x x ≤ 0) : x 1 ≤ x 0 := by
  change 0 < x 0 at x0
  by_contra! he
  have hi := mul_pos (sub_pos.mpr he) (show 0 < x 1 + x 0 by linarith)
  simp only [dot] at h
  nlinarith only [h,hi,sq_nonneg (x 2),sq_nonneg (x 3)]

theorem cosh_sub_sinh_pos (L : ℝ) : 0 < cosh L - sinh L := by
  rw [cosh_eq,sinh_eq]
  linarith only [exp_pos (-L)]

theorem J_future {x : Vec} {L : ℝ} (hL : 0 ≤ L) (x0 : Future x) (h : dot x x ≤ 0) :
    Future (J (E L) x) := by
  have hx := coord1_le_time x0 h
  change 0 < x 0 at x0
  have hle := mul_nonneg (sub_nonneg.mpr hx) (mul_nonneg (cosh_pos L).le (sinh_nonneg_iff.mpr hL))
  have hp := mul_pos x0 (sq_pos_of_pos (cosh_sub_sinh_pos L))
  have hh := congrArg (fun u : ℝ => x 0*u) (cosh_sq_sub_sinh_sq L)
  change 0 < J (E L) x 0
  simp [J,E,dot,Pi.sub_apply]
  nlinarith only [hle,hp,hh]

theorem J_on_H3 {L : ℝ} (hL : 0 ≤ L) {x : Vec} (hx : x ∈ H3) :
    J (E L) x ∈ H3 := by
  exact ⟨J_future hL hx.1 (by rw [hx.2]; norm_num),
    (J_preserves_dot (E_unit L) x x).trans hx.2⟩

theorem J_on_Null {L : ℝ} (hL : 0 ≤ L) {x : Vec} (hx : x ∈ Null) :
    J (E L) x ∈ Null := by
  exact ⟨J_future hL hx.1 (le_of_eq hx.2),(J_preserves_dot (E_unit L) x x).trans hx.2⟩

def plane (n : Vec) : Set Vec := {x ∈ H3 | dot x n=0}

def idealCircle (n : Vec) : Set Vec := {x ∈ Null | dot x n=0}

theorem reflected_plane {L : ℝ} (hL : 0 ≤ L) (n : Vec) :
    J (E L) '' plane n = plane (J (E L) n) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨J_on_H3 hL hy.1,(J_preserves_dot (E_unit L) y n).trans hy.2⟩
  · intro hx
    have h := J_preserves_dot (E_unit L) x (J (E L) n)
    rw [J_twice (E_unit L)] at h
    exact ⟨J (E L) x,⟨J_on_H3 hL hx.1,h.trans hx.2⟩,J_twice (E_unit L) x⟩

theorem reflected_ideal {L : ℝ} (hL : 0 ≤ L) (n : Vec) :
    J (E L) '' idealCircle n = idealCircle (J (E L) n) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨J_on_Null hL hy.1,(J_preserves_dot (E_unit L) y n).trans hy.2⟩
  · intro hx
    have h := J_preserves_dot (E_unit L) x (J (E L) n)
    rw [J_twice (E_unit L)] at h
    exact ⟨J (E L) x,⟨J_on_Null hL hx.1,h.trans hx.2⟩,J_twice (E_unit L) x⟩

end
end GromovVisual
