/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFlow
public import PlasmaLean.Theory.Contract.StellaratorContract
public import PlasmaLean.Theory.Fields.PlaneAngleLift

/-! # Determining poloidal winding and removing toroidal winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}


open Contract Forms

private theorem zero_degree {F : ℝ → ℝ} (c : Continuous F) {n : ℤ} {s : ℝ}
    (endpt : F (2*π) = F 0 + n*(2*π)) (pos : ∀ t, 0 < s*cos (F t)) : n = 0 := by
  have no (x y : ℝ) (le : F x + π ≤ F y) : False := by
    obtain ⟨t,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y)
      c.continuousOn (show F x + π ∈ Icc (F x) (F y) from ⟨by linarith [pi_pos],le⟩)
    have h := pos t
    rw [e,cos_add_pi] at h
    linarith [pos x]
  by_contra ne
  rcases lt_or_gt_of_ne ne with neg|pos
  · have hn : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    exact no (2*π) 0 (by nlinarith [pi_pos])
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact no 0 (2*π) (by nlinarith [pi_pos])

/-- A clockwise section and an integral toroidal shift give a positively
oriented poloidal angle with no winding along the second parameter. -/
theorem physical_angle {Y : ℝ → ℝ → Plane} (cy : Continuous (Function.uncurry Y))
    (px : ∀ x φ, Y (x+2*π) φ = Y x φ) (py : ∀ x φ, Y x (φ+2*π) = Y x φ)
    (nz : ∀ x φ, Y x φ ≠ 0) {H : ℝ → ℝ} (ch : Continuous H)
    (per : ∀ t, H (t+2*π) = H t + 2*π) {s : ℝ}
    (dir : ∀ t, 0 < s*((Y t 0).1*cos (H t) - (Y t 0).2*sin (H t))) :
    ∃ (k : ℤ) (Θ : ℝ → ℝ → ℝ),
      PoloidalAngle (fun x φ => 1+(Y (k*φ-x) φ).1) (fun x φ => (Y (k*φ-x) φ).2)
        (fun _ => 1) (fun _ => 0) Θ := by
  let g : ℝ × ℝ → ℂ := fun p => ⟨(Y p.1 p.2).1,(Y p.1 p.2).2⟩
  have cg : Continuous g := Complex.continuous_ofReal.comp cy.fst |>.add
    ((Complex.continuous_ofReal.comp cy.snd).mul continuous_const) |>.congr
      (fun p => Complex.re_add_im (g p))
  have ne (p) : g p ≠ 0 := by
    intro e
    exact nz p.1 p.2 (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e))
  obtain ⟨A,ca,polar⟩ := exists_angle_lift cg ne
  have coordinates (x φ : ℝ) :
      (Y x φ).1 = ‖g (x,φ)‖ * cos (A (x,φ)) ∧
      (Y x φ).2 = ‖g (x,φ)‖ * sin (A (x,φ)) := by
    have e := polar (x,φ)
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at e
    constructor
    · simpa [-Complex.ofReal_cos,-Complex.ofReal_sin] using congrArg Complex.re e
    · simpa [-Complex.ofReal_cos,-Complex.ofReal_sin] using congrArg Complex.im e
  obtain ⟨n,shift⟩ := exists_int_shift ca ne polar (2*π,0)
    (by rintro ⟨x,y⟩; simp [g,px])
  obtain ⟨k,tor⟩ := exists_int_shift ca ne polar (0,2*π)
    (by rintro ⟨x,y⟩; simp [g,py])
  have deg : n+1 = 0 := by
    apply zero_degree (F := fun t => A (t,0) + H t) (s := s) (by fun_prop)
    · have e := shift (0,0)
      simp at e
      have hh := per 0
      rw [zero_add] at hh
      rw [hh,e]
      push_cast
      ring
    intro t
    have h := dir t
    rw [(coordinates t 0).1,(coordinates t 0).2] at h
    apply pos_of_mul_pos_right _ (norm_nonneg (g (t,0)))
    rw [cos_add]
    linarith
  have ax (x φ : ℝ) : A (x+2*π,φ) = A (x,φ)-2*π := by
    have e := shift (x,φ)
    rw [show n = -1 by omega] at e
    simpa [sub_eq_add_neg] using e
  have ay (x φ : ℝ) : A (x,φ+2*π) = A (x,φ)+k*(2*π) := by
    simpa using tor (x,φ)
  refine ⟨k,fun x φ => A (k*φ-x,φ),PoloidalAngle.ofConst (by fun_prop) ?_ ?_ ?_⟩
  · intro x φ
    refine ⟨_,norm_pos_iff.mpr (ne (k*φ-x,φ)),?_⟩
    simpa using coordinates (k*φ-x) φ
  · intro x φ
    have e := ax (k*φ-(x+2*π)) φ
    rw [show k*φ-(x+2*π)+2*π = k*φ-x by ring] at e
    linarith
  · intro x φ
    have periodic : Function.Periodic (fun u : ℝ => A (u,φ)+u) (2*π) := by
      intro u
      dsimp only
      rw [ax]
      ring
    have e := periodic.zsmul k (k*φ-x)
    rw [zsmul_eq_mul,show k*φ-x+k*(2*π) = k*(φ+2*π)-x by ring] at e
    rw [ay]
    linarith

end PlasmaLean.Circular.Construction.Flow
