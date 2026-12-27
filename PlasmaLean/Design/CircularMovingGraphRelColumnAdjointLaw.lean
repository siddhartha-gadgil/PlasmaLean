/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointGenerator

/-! # The weighted transport and angular adjoint estimate at a moving electric front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Compensated
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel

namespace Corrector
variable {α B ε : ℝ} {p E V A : Space} (a : Corrector α B)

/-- The corrected test, including the integrable weight on the normal line. -/
def weighted (ε : ℝ) (β : ℝ → ℝ) (F : ℝ × ℝ → Space)
    (z : (ℝ × ℝ) × Space) := β z.1.2 * test ε a.H (F z.1) z.2

variable {β : ℝ → ℝ} {F : ℝ × ℝ → Space} {x : ℝ × ℝ} {v η I : ℝ}

theorem weighted_smooth (b : ContDiff ℝ ∞ β) (f : ContDiff ℝ ∞ F)
    (l : 0 < ‖p‖) (x : ℝ × ℝ) (ε : ℝ) :
    ContDiffAt ℝ ∞ (a.weighted ε β F) (x,p) := by
  have n : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space => ‖z.2‖) (x,p) :=
    contDiffAt_snd.norm ℝ (norm_pos_iff.mp l)
  have m : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space => w ε ‖z.2‖) (x,p) :=
    (contDiffAt_const.add (n.pow 2)).inv (show ε^2+‖p‖^2 ≠ 0 by positivity)
  have h : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space => g ε a.H (F z.1) z.2) (x,p) :=
    (g_smooth a.regular ε (F x) l).comp (x,p) (f := fun z : (ℝ × ℝ) × Space => (F z.1,z.2)) ((f.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
  exact (b.comp (contDiff_snd.comp contDiff_fst)).contDiffAt.mul
    (m.mul (contDiffAt_const.add h))

theorem weighted_lap (ε : ℝ) (β : ℝ → ℝ) (F : ℝ × ℝ → Space) (x : ℝ × ℝ) (p : Space) :
    AngleTest.lap (fun q => a.weighted ε β F (x,q)) p =
      β x.2 * AngleTest.lap (test ε a.H (F x)) p := by
  simp only [AngleTest.lap,AngleTest.curve,Function.comp_def,weighted,
    deriv_const_mul_field',Finset.mul_sum]

theorem weighted_deriv (b : ContDiff ℝ ∞ β) (f : ContDiff ℝ ∞ F)
    (l : 0 < ‖p‖) (u : ‖p‖ ≤ B) (x : ℝ × ℝ) (ε v : ℝ) (V : Space) :
    fderiv ℝ (a.weighted ε β F) (x,p) ((1,v),V) =
      deriv β x.2 * v * test ε a.H (F x) p +
      β x.2 * Compensated.drift ε a.H (F x) p (fderiv ℝ F x (1,v)) V := by
  let z (t : ℝ) := (x,p) + t • (((1,v),V) : (ℝ × ℝ) × Space)
  have zp : z 0 = (x,p) := by simp [z]
  have dz : HasDerivAt z ((1,v),V) 0 := by
    simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const (((1,v),V) : (ℝ × ℝ) × Space)).const_add (x,p))
  have dw := ((a.weighted_smooth b f l x ε).differentiableAt (by simp)).hasFDerivAt
  rw [← zp] at dw
  have dd := (dw.comp_hasDerivAt 0 dz).deriv
  have df := ((f.differentiable (by simp) (z 0).1).hasFDerivAt.comp_hasDerivAt 0 dz.fst)
  have dh := drift_eq (H:=a.H) (ε:=ε) dz.snd df (by rwa [zp])
    (by rw [zp]; exact (a.coeff ε l u).1)
  have db := ((b.differentiable (by simp) (z 0).1.2).hasDerivAt.comp 0 dz.fst.snd)
  have m := dd.symm.trans (db.mul dh).deriv
  simp only [zp,Function.comp_apply] at m
  exact m

/-- Version of (10) with strip majorant I. Only the radial projection of
the force mismatch affects the singular weight. -/
theorem law (b : ContDiff ℝ ∞ β) (f : ContDiff ℝ ∞ F)
    (db : |deriv β x.2| ≤ β x.2) (hv : |v| ≤ 1)
    (e : ‖F x‖ ≤ B) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B)
    (pe : 0 < η) (h : η ≤ ε) (n : 0 ≤ I) (j : ‖V‖ ≤ B)
    (d : ‖fderiv ℝ F x (1,v)‖ ≤ B * (1 + I/η))
    (err : |⟪p,V⟫ - ⟪p,F x⟫| ≤ ‖p‖ * (B*I)) :
    |fderiv ℝ (a.weighted ε β F) (x,p) ((1,v),V) +
      α/‖p‖^3 * AngleTest.lap (fun q => a.weighted ε β F (x,q)) p| ≤
      β x.2 * w ε ‖p‖ * ((a.bound + 2) * (1 + I/η)) := by
  rw [a.weighted_deriv b f l u,a.weighted_lap,add_assoc,mul_left_comm (α/‖p‖^3),← mul_add]
  have t := equivalent p (a.small_g ε e p)
  have m : 0 ≤ w ε ‖p‖ := wp _ _
  have pb := (abs_nonneg _).trans db
  have ht : |test ε a.H (F x) p| ≤ 2*w ε ‖p‖ := by
    rw [abs_of_nonneg (le_trans (by positivity) t.1)]
    exact t.2.trans (mul_le_mul_of_nonneg_right (by norm_num) m)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg pb]
  refine (add_le_add (mul_le_mul (mul_le_mul db hv (abs_nonneg _) pb) ht
    (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left
      (a.generator e l u pe h n j d err) pb)).trans ?_
  linarith only [show 0 ≤ β x.2*w ε ‖p‖*(I/η) by positivity]

end Corrector
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
