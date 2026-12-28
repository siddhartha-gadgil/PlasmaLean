/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticTube

/-! # An SI magnetic lower bound throughout the protected axis tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

/-- A fixed magnetic field target stays strictly exceeded on this same
open tube throughout the pulse of every undisturbed realization. -/
theorem MagneticTube.high (tube : MagneticTube d r Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (target : A < magneticUnit ε * (d.l/2)) (h : run.Undisturbed)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) (z : Space) (hz : z ∈ axisTube r Λ) :
    A < ‖run.system.B t z‖ := by
  rw [(h.2 t ht z (tube.quiet hz).2).2,norm_smul,Real.norm_of_nonneg (magnetic_positive he).le]
  exact target.trans (mul_lt_mul_of_pos_left (tube.lower z hz) (magnetic_positive he))

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
