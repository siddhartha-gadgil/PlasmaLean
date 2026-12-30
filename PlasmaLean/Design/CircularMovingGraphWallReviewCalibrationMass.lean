/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationInvariant

/-! # Exact flux and pressure contributions on a single moving cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {D W : Set Space} {A B V X : Space → Space} {Φ : Space ≃ₜ Space}
    {η h γ p : ℝ} {n : Space → ℝ}

theorem push_square (w : Chart W V Φ) (s : Side D B) (x : NullFlux D X) :
    MemLp (pushField Φ (B+X)) 2 (volume.restrict (Φ '' D)) := by
  have c : ContDiff ℝ 2 (fun z : ℝ × Space => Φ z.2) := w.smooth.comp contDiff_snd
  apply Material.push_mem (R := fun _ => Φ) (t := 0) c s.cp s.md _ ((side_mem s).add x.mem)
  intro y _
  change 0 < (fderiv ℝ Φ y).det
  rw [w.jac]
  exact w.pos y

theorem unit_mass (s : Side D B) (γ : ℝ) : Mass D γ (fun _ => 1) :=
  ⟨ae_of_all _ fun _ => zero_le_one,side_const s 1,side_const s _,by simp⟩

theorem magnetic_pull (w : Chart W V Φ) (cv : ContDiff ℝ 2 V) (size : Size V h)
    (s : Side D B) (x : NullFlux D X) (m : Mass D γ n) :
    Load.energy (Φ '' D) (pushField Φ (B+X)) = ∫ z in D, stored V B X n 0 γ z := by
  apply (moved_integral w s.md (stored_int s m cv size x (fun _ _ => w.pos _) 0)
    (b := fun z => ‖pushField Φ (B+X) z‖^2) _).2
  filter_upwards with z
  simpa using energy_law w B X n 0 γ z

theorem change (w : Chart W V Φ) (cv : ContDiff ℝ 2 V) (size : Size V h)
    (s : Side D B) (x : NullFlux D X) (m : Mass D γ n) (pg : 1 < γ) (p : ℝ) :
    excess D V B X n p γ =
      Load.energy (Φ '' D) (pushField Φ (B+X)) - Load.energy D B +
        (∫ z in D, compression V n p γ z) - 2*p*(volume.real (Φ '' D) - volume.real D) := by
  have k := side_int s (cj cv).continuousOn
  have t := side_const s 1
  have e := (moved_integral w s.md k (b := fun _ => 1) (ae_of_all _ fun _ => mul_one _)).2
  rw [setIntegral_const,smul_eq_mul,mul_one] at e
  have r := stored_int s m cv size x (fun _ _ => w.pos _) 0
  have a := square_int (side_mem s)
  have b := compression_int s m cv w.pos p
  have d := (k.sub t).const_mul (2*p)
  have g := (m.mem.sub t).const_mul (2*p*γ/(γ-1))
  have j := ((r.sub a).add b).sub d
  have eq (z : Space) : stored V B X n p γ z - initial B p γ z =
      stored V B X n 0 γ z - ‖B z‖^2 + compression V n p γ z -
        2*p*(pathJac V 1 z-1) + 2*p*γ/(γ-1)*(n z-1) := by
    simp only [stored,initial,compression,mul_zero,zero_mul,zero_div,add_zero]
    linarith only [thermal_identity (J := pathJac V 1 z) (n := n z) pg p]
  rw [excess,← integral_sub (stored_int s m cv size x (fun _ _ => w.pos _) p) (initial_int s p γ)]
  simp_rw [eq]
  erw [integral_add j g,integral_sub ((r.sub a).add b) d,integral_add (r.sub a) b,integral_sub r a]
  simp only [Pi.sub_apply,integral_const_mul,m.conserved,mul_zero,add_zero]
  rw [integral_sub k t,
    setIntegral_const,smul_eq_mul,mul_one,e,magnetic_pull w cv size s x m]
  rfl

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
