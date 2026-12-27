/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCompensated
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotation

/-! # Angular action of the corrected inverse-square weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Compensated
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel

variable {ε : ℝ} {H : ℝ → ℝ} {p E : Space}

/-- Rotation only sees the linear factor of the first harmonic. -/
theorem rot_correction (ε : ℝ) (H : ℝ → ℝ) (E p : Space) (i : Fin 3) :
    rot i (g ε H E) p = k ε H ‖p‖ * ⟪axisVelocity i p,E⟫ := by
  have a : AngleTest.curve (g ε H E) i p =
      fun s => k ε H ‖p‖ * ⟪AngleTest.orbit i p s,E⟫ := by
    funext s
    have h : ‖AngleTest.orbit i p s‖ = ‖p‖ := (axisRotation i s).norm_map _
    simp only [AngleTest.curve,Function.comp_apply,g,h,k]
  unfold rot
  rw [a,(((orbit_tangent i p).inner ℝ (hasDerivAt_const _ E)).const_mul _).deriv]
  simp

/-- The exact angular generator has eigenvalue minus two on the correction.
Freezing the radial factors on each orbit avoids smoothness at zero. -/
theorem lap_test (ε : ℝ) (H : ℝ → ℝ) (E p : Space) :
    AngleTest.lap (test ε H E) p = -2 * (w ε ‖p‖ * g ε H E p) := by
  let f (x : Space) := w ε ‖p‖ * (1 + k ε H ‖p‖ * ⟪x,E⟫)
  have c : ContDiff ℝ 2 f :=
    contDiff_const.mul (contDiff_const.add (contDiff_const.mul
      (contDiff_id.inner ℝ contDiff_const)))
  have a (x : Space) (h : ‖x‖ = ‖p‖) : test ε H E x = f x := by
    simp only [test,g,h,f,k,w]
  have eq : AngleTest.lap (test ε H E) p = AngleTest.lap f p := by
    have d (i : Fin 3) : AngleTest.curve (test ε H E) i p = AngleTest.curve f i p :=
      funext fun s => a _ ((axisRotation i s).norm_map _)
    simp only [AngleTest.lap,d]
  have b : jump 1 ε H E p = AngleTest.operator f p 1 := by
    have e (s : ℝ) (i : Turn) : test ε H E (Bath.turn s i p) = f (Bath.turn s i p) :=
      a _ ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (turn_norm_sq _ _ _))
    funext h
    simp only [jump,e,a p rfl,AngleTest.operator]
  have lim := jump_limit (ν := 1) zero_le_one ε H E p
  rw [b] at lim
  rw [eq]
  simpa only [mul_one,one_mul] using tendsto_nhds_unique
    (AngleTest.pointwise c p (r := 1) zero_le_one) lim

/-- Chain rule for the correction along simultaneous field and momentum changes. -/
theorem g_deriv {X Y : ℝ → Space} {V A : Space} {t : ℝ}
    (x : HasDerivAt X V t) (y : HasDerivAt Y A t) (u : 0 < ‖X t‖)
    (d : DifferentiableAt ℝ (k ε H) ‖X t‖) :
    HasDerivAt (fun s => g ε H (Y s) (X s)) (dg ε H (Y t) (X t) A V) t := by
  have a := (d.hasDerivAt.comp t (norm_rate x u)).mul (x.inner ℝ y)
  convert a using 1
  · rfl
  simp only [dg,Function.comp_apply,mul_comm,add_comm]

/-- The correction is smooth jointly in the field and the nonzero momentum. -/
theorem g_smooth (c : ContDiff ℝ ∞ H) (ε : ℝ) (E : Space) (n : 0 < ‖p‖) :
    ContDiffAt ℝ ∞ (fun z : Space × Space => g ε H z.1 z.2) (E,p) := by
  have a : ContDiffAt ℝ ∞ (fun z : Space × Space => ‖z.2‖) (E,p) :=
    contDiffAt_snd.norm ℝ (norm_pos_iff.mp n)
  exact ((c.contDiffAt.comp _ a).mul
    ((contDiffAt_const.add (a.pow 2)).inv (show ε^2+‖p‖^2 ≠ 0 by positivity))).mul
    (contDiffAt_snd.inner ℝ contDiffAt_fst)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
