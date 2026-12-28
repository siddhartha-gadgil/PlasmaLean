/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticRMS

/-! # The magnetic cost of the sufficient amplitude criterion -/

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

variable {κ : ℝ≥0} {ρ : ℝ}

/-- Dimensioned field coefficient for the high-amplitude tuning
criterion. It is independent of the tolerance and physical size. -/
def fieldCost (τ ε ρ : ℝ) :=
  magneticUnit ε * τ / (2 * (2 * Real.pi * ρ * ρ / pulsePermeability))

theorem fieldCost_pos (pt : 0 < τ) (he : 0 < ε) (pρ : 0 < ρ) :
    0 < fieldCost τ ε ρ := by
  unfold fieldCost
  have := magnetic_positive he
  have := pulsePermeability_pos
  positivity

/-- A quantitative implication of the sufficient threshold, without
assuming that every relative design must use the same criterion. -/
theorem fieldCost_lt (d : Device τ b) (he : 0 < ε) (pη : 0 < η) (pρ : 0 < ρ)
    (large : threshold τ ε η h ρ κ < d.l) :
    fieldCost τ ε ρ < η * (magneticUnit ε * (d.l/2)) := by
  have pk : 0 < 2*Real.pi*ρ*ρ / pulsePermeability := by
    have := pulsePermeability_pos
    positivity
  unfold threshold at large
  have low := (div_lt_iff₀ pη).mp (max_lt_iff.mp ((div_lt_iff₀ pk).mp large)).1
  rw [fieldCost,div_lt_iff₀ (mul_pos (by norm_num) pk)]
  exact (mul_lt_mul_of_pos_left low (magnetic_positive he)).trans_eq (by ring)

/-- The field-tolerance product stays bounded below throughout the
tube and pulse. This applies to every realization on the tuned device. -/
theorem MagneticTube.cost (tube : MagneticTube d r Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (pη : 0 < η) (pρ : 0 < ρ) (large : threshold τ ε η h ρ κ < d.l)
    (u : run.Undisturbed) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) (z : Space) (hz : z ∈ axisTube r Λ) :
    fieldCost τ ε ρ < η * ‖run.system.B t z‖ := by
  have target := (div_lt_iff₀ pη).mpr ((fieldCost_lt d he pη pρ large).trans_eq (mul_comm _ _))
  exact (div_lt_iff₀ pη).mp (tube.high run he target u t ht z hz) |>.trans_eq (mul_comm _ _)

/-- A uniform magnetic ceiling imposes a nonzero tolerance floor for
this tuning route. It suffices to have the ceiling at a single time. -/
theorem MagneticTube.cost_ceiling (tube : MagneticTube d r Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (pη : 0 < η) (pρ : 0 < ρ) (large : threshold τ ε η h ρ κ < d.l)
    (u : run.Undisturbed) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10)
    (pa : 0 < A) (ceiling : ∀ z ∈ axisTube r Λ, ‖run.system.B t z‖ ≤ A) :
    fieldCost τ ε ρ / A < η := by
  have z := axis_mem tube.radius tube.scale
  exact (div_lt_iff₀ pa).mpr ((tube.cost run he pη pρ large u t ht _ z).trans_le
    (mul_le_mul_of_nonneg_left (ceiling _ z) pη.le))

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
