/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionMixed

/-! # Electromagnetic self-energy loss as a triangular integral -/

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

open Onset.Exposure
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

variable (d : Loaded b W S w Λ)

def overlap (A : Fin 6 → ℝ≥0∞) (s : ℝ) :=
  ⟪entry d - exchange d.profile.data A s, accumulated d.profile.data A s⟫

theorem overlap_cont (A : Fin 6 → ℝ≥0∞) : Continuous (overlap d A) :=
  (continuous_const.sub (exchange_cont _ _)).inner (accumulated_cont _ _)

def exchangePrimitive (A : Fin 6 → ℝ≥0∞) (s : ℝ) :=
  (1-s) * ⟪entry d,accumulated d.profile.data A s⟫ +
    ⟪accumulated d.profile.data A s,accumulated d.profile.data A s⟫ / 2

theorem exchange_deriv (A : Fin 6 → ℝ≥0∞) (s : ℝ) :
    HasDerivAt (exchangePrimitive d A) (delayed d A s - overlap d A s) s := by
  have a := accumulated_deriv d.profile.data A s
  have b := (hasDerivAt_const s (entry d)).inner ℝ a
  have h := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s)).mul b).add
    ((a.inner ℝ a).div_const 2)
  have e : ⟪entry d,exchange d.profile.data A s⟫ =
      pairing d 0 (Spectral.Full.stage (Spectral.Full.decode A) s 0) +
      pairing d 2 (Spectral.Full.stage (Spectral.Full.decode A) s 2) := by
    rw [exchange,released,inner_add_right,pairing,pairing]
  refine h.congr_deriv ?_
  rw [Pi.sub_apply,inner_zero_left,overlap,delayed,e,inner_sub_left,real_inner_comm (exchange d.profile.data A s)]
  ring

/-- Dimensionless coefficient of the loss of electric plus magnetic
self-energy. The initial static coil energy and its cross term are excluded. -/
def retainedLoss (A : Fin 6 → ℝ≥0∞) :=
  crossLoss d A - ‖endpoint d.profile.data A‖^2/2

theorem retainedLoss_formula (A : Fin 6 → ℝ≥0∞) :
    retainedLoss d A = ∫ s in (0:ℝ)..1, overlap d A s := by
  have m := (delayed_cont d A).intervalIntegrable (0:ℝ) 1 (μ:=volume)
  have n := (overlap_cont d A).intervalIntegrable (0:ℝ) 1 (μ:=volume)
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => exchange_deriv d A s) (m.sub n)
  have z : accumulated d.profile.data A 0 = 0 := by simp [accumulated]
  rw [intervalIntegral.integral_sub m n,exchangePrimitive,exchangePrimitive,sub_self,
    zero_mul,zero_add,real_inner_self_eq_norm_sq,z] at k
  simp only [inner_zero_right,mul_zero,zero_div,add_zero,sub_zero] at k
  rw [retainedLoss,crossLoss_formula,← intervalIntegral.integral_of_le zero_le_one,endpoint]
  linarith only [k]

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
