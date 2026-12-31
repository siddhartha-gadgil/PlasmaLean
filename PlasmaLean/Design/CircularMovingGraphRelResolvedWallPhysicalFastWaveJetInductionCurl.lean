/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionSymbol

/-! # Joint continuity of the Maxwell curl through the exposed dipole -/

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

theorem speed_fixed (q : ℝ) (i : Fin 6) (u : ℝ≥0∞) : Continuous (speed q i u) :=
  (speed_cont q i).comp (continuous_const.prodMk continuous_id)

theorem derivative_joint (a : TestProfile X) (q : ℝ) (i : Fin 6) :
    Continuous (fun v : ℝ≥0∞ × Space => fderiv ℝ (Velocity.moment X (speed q i v.1)) v.2) := by
  simp_rw [moment_deriv a (speed_fixed q i _)]
  apply continuous_parametric_integral_of_continuous _
    (a.derivative_compact.isCompact.image continuous_snd)
  let Y := (ℝ≥0∞ × Space) × Species.Momentum
  have k : Continuous (fun z : Y => Angular.derivative X (z.1.2,z.2)) :=
    a.derivative_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have j : Continuous (fun z : Y => speed q i z.1.1 z.2) :=
    (speed_cont q i).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space).continuous.comp
    (k.clm_comp continuous_const)).clm_apply j

def impressed (X : Species.Phase → ℝ) (q : ℝ) (i : Fin 6) (u : ℝ≥0∞) :=
  injection ∘ Velocity.moment X (speed q i u)

theorem impressed_support (a : TestProfile X) (q : ℝ) (i : Fin 6) (u : ℝ≥0∞) :
    tsupport (impressed X q i u) ⊆ Prod.fst '' tsupport X := by
  refine Subset.trans (closure_mono ?_) (moment_support a (speed q i u))
  intro x hx j
  exact hx (by simp [impressed,j])

theorem impressed_diff (a : TestProfile X) (q : ℝ) (i : Fin 6) (u : ℝ≥0∞) :
    ContDiff ℝ 1 (impressed X q i u) :=
  injection.contDiff.comp (moment_smooth a (speed_fixed q i u))

theorem impressed_deriv (a : TestProfile X) (q : ℝ) (i : Fin 6) (u : ℝ≥0∞) (x : Space) :
    fderiv ℝ (impressed X q i u) x =
      injection.comp (fderiv ℝ (Velocity.moment X (speed q i u)) x) := by
  rw [impressed,fderiv_comp x injection.differentiableAt
    ((moment_smooth a (speed_fixed q i u)).differentiable one_ne_zero x),injection.fderiv]

theorem curl_joint (a : TestProfile X) (q : ℝ) (i : Fin 6) :
    Continuous (fun v : ℝ≥0∞ × Space => curlFull (impressed X q i v.1) v.2) := by
  have k (j : Fin 3) :
      Continuous (fun v : ℝ≥0∞ × Space => curlPart j (impressed X q i v.1) v.2) := by
    simp_rw [curlPart,impressed_deriv a,ContinuousLinearMap.comp_apply]
    exact ((MaxwellGroup.blockL (coord j)).toContinuousLinearMap.continuous.comp
      (injection.continuous.comp ((derivative_joint a q i).clm_apply continuous_const)))
  exact ((k 0).add (k 1)).add (k 2)

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
