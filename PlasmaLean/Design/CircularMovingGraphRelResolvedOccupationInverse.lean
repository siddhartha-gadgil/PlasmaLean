/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationMoment

/-! # The singular inverse moments needed for angular diffusion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
namespace Occupation
variable {k : Preparation} {c : ℝ} {x : Zone k c 1}
    {i : Fin 4} {G : Space → ℝ≥0∞} {g : Space → ℝ}

/-- Inverse powers take the same assigned value at zero as the
collision frequency for positive exponents. Exponent zero means one. -/
def power (n : ℕ) (p : Space) := (‖p‖^n)⁻¹

theorem measurable (n : ℕ) : Measurable (power n) := by
  unfold power
  fun_prop

theorem nonneg (n : ℕ) (p : Space) : 0 ≤ power n p := by
  unfold power
  positivity

theorem local_power {n : ℕ} (h : n < 3) (R : ℝ) :
    IntegrableOn (power n) (ball (0:Space) R) := by
  apply integrableOn_ball_of_norm_le_rpow (C:=1) (α:=(n:ℝ)) (by simp [Space])
    (by norm_num [Space]; exact_mod_cast h)
  · filter_upwards with p
    rw [Real.norm_of_nonneg (nonneg _ _),one_mul,
      Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,power]
  exact (measurable n).aestronglyMeasurable

theorem finite_power (x : Zone k c 1) (i : Fin 4) {n : ℕ} (h : n < 3) :
    moment x i (ofReal (power n)) < ⊤ :=
  finite_real x i (measurable n) (local_power h)

theorem finite_inv (x : Zone k c 1) (i : Fin 4) :
    moment x i (fun p => ENNReal.ofReal ‖p‖⁻¹) < ⊤ := by
  rw [show (fun p : Space => ENNReal.ofReal ‖p‖⁻¹) = ofReal (power 1) by
    funext p; simp [ofReal,power] ]
  exact finite_power x i (by decide)

theorem finite_inv_sq (x : Zone k c 1) (i : Fin 4) :
    moment x i (fun p => ENNReal.ofReal ((‖p‖^2)⁻¹)) < ⊤ :=
  finite_power x i (n:=2) (by decide)

end Occupation

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
