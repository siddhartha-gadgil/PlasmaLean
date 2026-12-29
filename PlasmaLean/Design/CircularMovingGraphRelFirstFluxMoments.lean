/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionSample
public import PlasmaLean.Design.CircularMovingGraphRelSharp

/-! # Radial number and kinetic-energy moments for initial transport -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

variable {μ : Measure Space} {m U C : ℝ}

/-- Lab-frame speed in units of the speed of light. -/
def speed (m : ℝ) (x : Space) := ‖Profile.speedVector m x‖

def number (μ : Measure Space) (m : ℝ) := ∫ x, speed m x ∂μ

def power (μ : Measure Space) (m : ℝ) := ∫ x, shellK m x * speed m x ∂μ

theorem speed_sq (x : Space) : m * speed m x ^ 2 / 2 = velocityAt m (shellK m x) :=
  (Profile.physical_pair m x).2.symm

theorem shell_id (x : Space) : ‖x‖^2 = shellK m x * (2*m + shellK m x) := by
  have v : (m+shellK m x)^2 = m^2+‖x‖^2 := by
    unfold shellK
    rw [add_sub_cancel, Real.sq_sqrt (by positivity)]
  linarith only [v]

theorem pressure_speed (p : 0 < m) (x : Space) :
    2 * pressureAt m (shellK m x) = ‖x‖ * speed m x := by
  rw [speed,Profile.speedVector,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr (add_nonneg p.le (shellK_nonneg m x)))]
  calc
    _ = (m+shellK m x)⁻¹ * (shellK m x * (2*m+shellK m x)) := by
      rw [pressureAt,div_eq_mul_inv,mul_inv]
      ring
    _ = _ := by rw [← shell_id]; ring

theorem pressure_int (w : MomentumLaw μ m U) (p : 0 < m)
    (h : ∀ᵐ x ∂μ, shellK m x ≤ C) :
    Integrable (fun x => pressureAt m (shellK m x)) μ := by
  let : IsFiniteMeasure μ := w.finite
  apply Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold pressureAt shellK; fun_prop) C
  filter_upwards [h] with x k
  obtain ⟨v,a,b,_⟩ := velocity_bounds p le_rfl (show shellK m x ∈ Icc 0 C from
    ⟨shellK_nonneg _ _,k⟩)
  rw [Real.norm_of_nonneg (v.trans a)]
  exact b.trans k

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
