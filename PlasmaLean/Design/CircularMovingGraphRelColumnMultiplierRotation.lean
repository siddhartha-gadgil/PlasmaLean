/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierIssued

/-! # Rotation of the combined cutoff and two-point kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T η Z P L : ℝ} {v ψ : ℝ → ℝ} {G : (ℝ × ℝ) × Space → ℝ}

theorem pair_angular {F : Y → ℝ} (η : ℝ) (c : ContDiff ℝ ∞ F) (x : Y × Y) :
    pairedAngular (fun y => rectangle η η (y.2-y.1) * F y.1) x =
      rectangle η η (x.2-x.1) * angular F x.1 := by
  erw [(rectangle_fixed η η).pass_twice (c.comp contDiff_fst)]
  congr 1
  rw [pairedAngular,angular]
  apply Finset.sum_congr rfl
  intro i _
  erw [show pairedRotation i (fun y : Y × Y => F y.1) = fun y => rotation i F y.1 from
    funext (paired_fst i (c.differentiable (by simp)))]
  exact paired_fst i ((rotation_smooth c i).differentiable (by simp)) x

theorem cut_lap (η Z P : ℝ) (ψ : ℝ → ℝ) (G : (ℝ × ℝ) × Space → ℝ) (t : ℝ) (y : Y) :
    AngleTest.lap (fun q => cut η Z P ψ G t (y.1,q)) y.2 =
      ψ t * Radial.ringCut Z P (2*η) y * AngleTest.lap (fun q => G ((t,y.1),q)) y.2 := by
  rw [AngleTest.lap,AngleTest.lap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have k : AngleTest.curve (fun q => cut η Z P ψ G t (y.1,q)) i y.2 =
      fun s => ψ t * Radial.ringCut Z P (2*η) y *
        AngleTest.curve (fun q => G ((t,y.1),q)) i y.2 s := by
    funext s
    have m : ‖AngleTest.orbit i y.2 s‖ = ‖y.2‖ := (axisRotation i s).norm_map _
    simp only [AngleTest.curve,Function.comp_def,cut,Radial.ringCut,Radial.rad,Radial.line,m]
  rw [k]
  rw [show deriv (fun s => ψ t * Radial.ringCut Z P (2*η) y *
        AngleTest.curve (fun q => G ((t,y.1),q)) i y.2 s) =
    fun s => ψ t * Radial.ringCut Z P (2*η) y *
        deriv (AngleTest.curve (fun q => G ((t,y.1),q)) i y.2) s from
    funext (fun _ => deriv_const_mul_field _)]
  rw [deriv_const_mul_field]

theorem probe_angular (a : Factor T (2*P) L v G) (j : Terminal T ψ)
    (p : 0 < η) (z : 0 < Z) (r : 0 < P) (t : ℝ) (x : Y × Y) :
    pairedAngular (probe η Z P ψ G t) x = rectangle η η (x.2-x.1) *
      (ψ t * Radial.ringCut Z P (2*η) x.1 *
        AngleTest.lap (fun q => G ((t,x.1.1),q)) x.1.2) := by
  have c : ContDiff ℝ ∞ (cut η Z P ψ G t) :=
    (cut_smooth a j p z r).comp (contDiff_const.prodMk contDiff_id)
  unfold probe pair
  rw [pair_angular _ c,angular_eq c,cut_lap]

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
