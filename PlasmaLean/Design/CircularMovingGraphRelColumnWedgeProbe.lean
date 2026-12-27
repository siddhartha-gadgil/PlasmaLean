/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeSmooth

/-! # Corrected probes with a differentiable or a smooth electric field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge

variable {α B ε : ℝ} {p : Space} {x : ℝ × ℝ} {F : ℝ × ℝ → Space}
    (a : Corrector α B)

/-- Formula M22 uses the already charged field. The angular cutoff
in the supplied corrector is independent of both smoothing scales. -/
def probe (ε : ℝ) (F : ℝ × ℝ → Space) (z : (ℝ × ℝ) × Space) :=
  Compensated.test ε a.H (F z.1) z.2

theorem probe_bounds (e : ‖F x‖ ≤ B) (ε : ℝ) (p : Space) :
    3/4 * w ε ‖p‖ ≤ probe a ε F (x,p) ∧ probe a ε F (x,p) ≤ 5/4 * w ε ‖p‖ :=
  Compensated.equivalent p (a.small_g ε e p)

theorem probe_smooth (f : ContDiff ℝ ∞ F) (l : 0 < ‖p‖) (x : ℝ × ℝ) (ε : ℝ) :
    ContDiffAt ℝ ∞ (probe a ε F) (x,p) := by
  have h : probe a ε F = a.weighted ε (fun _ => 1) F :=
    funext fun _ => (one_mul _).symm
  rw [h]
  exact a.weighted_smooth contDiff_const f l x ε

theorem probe_diff (f : DifferentiableAt ℝ F x) (l : 0 < ‖p‖) (ε : ℝ) :
    DifferentiableAt ℝ (probe a ε F) (x,p) := by
  have n : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × Space => ‖z.2‖) (x,p) :=
    differentiableAt_snd.norm ℝ (norm_pos_iff.mp l)
  have m : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × Space => w ε ‖z.2‖) (x,p) :=
    ((n.pow 2).const_add (ε^2)).inv (show ε^2+‖p‖^2 ≠ 0 by positivity)
  have t : DifferentiableAt ℝ
      (fun z : (ℝ × ℝ) × Space => Compensated.g ε a.H (F z.1) z.2) (x,p) :=
    ((g_smooth a.regular ε (F x) l).differentiableAt (by simp)).comp (x,p)
      (f:=fun z : (ℝ × ℝ) × Space => (F z.1,z.2))
      ((f.comp (x,p) differentiableAt_fst).prodMk differentiableAt_snd)
  exact m.mul (t.const_add (1:ℝ))

theorem probe_deriv (f : DifferentiableAt ℝ F x) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B)
    (ε : ℝ) (v : ℝ × ℝ) (V : Space) :
    fderiv ℝ (probe a ε F) (x,p) (v,V) =
      Compensated.drift ε a.H (F x) p (fderiv ℝ F x v) V := by
  let z (t : ℝ) := (x,p) + t • (v,V)
  have zp : z 0 = (x,p) := by simp [z]
  have dz : HasDerivAt z (v,V) 0 := by
    simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const (v,V)).const_add (x,p))
  have dw := (probe_diff a f l ε).hasFDerivAt
  rw [← zp] at dw
  have m : DifferentiableAt ℝ F (z 0).1 := by rwa [zp]
  have d := m.hasFDerivAt.comp_hasDerivAt 0 dz.fst
  have j := Compensated.drift_eq (H:=a.H) (ε:=ε) dz.snd d (by rwa [zp])
    (by rw [zp]; exact (a.coeff ε l u).1)
  have e := (dw.comp_hasDerivAt 0 dz).unique j
  simpa only [zp,Function.comp_apply] using e

/-- The angular diffusion cancels the first radial derivative of the
electric part. An error bounded by Bε in the field is admissible. -/
theorem transport (f : DifferentiableAt ℝ F x) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B)
    (q : 0 < ε) (v : ℝ × ℝ) (V : Space) (e : ‖F x‖ ≤ B) (b : ‖V‖ ≤ B)
    (d : ‖fderiv ℝ F x v‖ ≤ B)
    (j : |⟪p,V⟫-⟪p,F x⟫| ≤ ‖p‖ * (B*ε)) :
    |fderiv ℝ (probe a ε F) (x,p) (v,V) +
      α/‖p‖^3 * AngleTest.lap (fun y => probe a ε F (x,y)) p| ≤ 2 * a.bound * w ε ‖p‖ := by
  rw [probe_deriv a f l u]
  have g : ‖fderiv ℝ F x v‖ ≤ B * (1+ε/ε) := by
    rw [div_self q.ne']
    linarith [a.big]
  apply (a.generator e l u q le_rfl q.le b g j).trans_eq
  rw [div_self q.ne']
  ring

end Wedge
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
