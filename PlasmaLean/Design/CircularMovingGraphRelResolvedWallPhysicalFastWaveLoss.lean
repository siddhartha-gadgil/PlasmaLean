/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveGraph

/-! # Radial loss as a bounded momentum weight -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Relaxation
namespace Moment
variable {X : Species.Phase → ℝ} {G : Species.Momentum → Space}

/-- The loss factor alone is discontinuous at zero momentum when s>0.
Its product with velocity is continuous there. -/
def base (q : ℝ) (p : Species.Momentum) :=
  readE (Species.weight masses (charges q) p)

def masked (q : ℝ) (i : Fin 6) (s : ℝ) (p : Species.Momentum) :=
  (unitRate i p.1 * lost s ‖p.2‖) • base q p

theorem base_cont (q : ℝ) : Continuous (base q) :=
  readE.continuous.comp (Species.weight_cont _ _ masses_pos)

theorem base_zero (q : ℝ) (i : Fin 6) : base q (i,0) = 0 := by
  have j : Species.electric (0:Space) = 0 :=
    show injection (0:Space) = 0 from map_zero _
  simp [base,Species.weight,Average.V,j]

theorem base_eq (q : ℝ) (p : Species.Momentum) :
    injection (base q p) = Species.weight masses (charges q) p := by
  change Onset.select (Species.weight masses (charges q) p) = _
  rw [Species.weight,map_smul,select_electric]

theorem masked_le (q : ℝ) (i : Fin 6) (h : 0 ≤ s) (p : Species.Momentum) :
    ‖masked q i s p‖ ≤ ‖base q p‖ := by
  have m : |unitRate i p.1| ≤ 1 := by unfold unitRate; split <;> simp
  rw [masked,norm_smul,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) m).trans (lost_bound h (norm_nonneg _)))

theorem masked_cont (q : ℝ) (i : Fin 6) (h : 0 ≤ s) : Continuous (masked q i s) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨j,p⟩
  by_cases z : p = 0
  · subst p
    change Tendsto _ _ (𝓝 (masked q i s (j,0)))
    rw [masked,base_zero,smul_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have b := (base_cont q).norm.tendsto (j,0)
    rw [base_zero,norm_zero] at b
    exact squeeze_zero (fun _ => norm_nonneg _) (masked_le q i h) b
  have a : Continuous (unitRate i) := continuous_of_discreteTopology
  have r : ContinuousAt (fun y : Species.Momentum => lost s ‖y.2‖) (j,p) := by
    unfold Relaxation.lost
    have n : ‖((j,p) : Species.Momentum).2‖^3 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr z)
    fun_prop
  exact ((a.comp continuous_fst).continuousAt.mul r).smul (base_cont q).continuousAt

theorem masked_bound (q : ℝ) (i : Fin 6) (h : 0 ≤ s) (p : Species.Momentum) :
    ‖masked q i s p‖ ≤ ‖charges q‖ := by
  refine (masked_le q i h p).trans ?_
  rw [← Species.electric_norm,show Species.electric (base q p) = _ from base_eq q p]
  exact Species.weight_norm _ _ masses_pos _

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
