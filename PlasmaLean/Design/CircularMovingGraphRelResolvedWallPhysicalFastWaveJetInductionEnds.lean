/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionClosed

/-! # Endpoint coefficients at zero and complete active exposure -/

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

variable {A : Fin 6 → ℝ≥0∞}

theorem induction_zero (z : A 0 = 0) (j : A 2 = 0) : induction l A = 0 := by
  simp [induction,lag,dipoleCurl,Spectral.Full.stage,Spectral.Full.decode,z,j,induced_zero]

theorem induction_top (z : A 0 = ⊤) (j : A 2 = ⊤) :
    induction l A = (1/2:ℝ) • (induced l 0 ⊤ + induced l 2 ⊤) := by
  simp only [induction,lag,dipoleCurl,Spectral.Full.stage,Spectral.Full.decode,
    mem_ofPred_eq,z,j,ite_true]
  rw [integral_smul_const,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const]
  norm_num

theorem summed (d : Loaded b W S w Λ) {V : MaxwellGroup.State} (g : Graph (entry d) V) :
    induced d.profile.data 0 ⊤ + induced d.profile.data 2 ⊤ = V := by
  have a := ((relaxed_graph d.profile.data 0 ⊤).derivative 0).add
    ((relaxed_graph d.profile.data 2 ⊤).derivative 0)
  simp only [Pi.add_def,relaxed,ite_true,← map_add,launch_current,free_zero] at a
  have h := g.derivative 0
  rw [free_zero] at h
  exact a.unique h

theorem graph_pair {U V X Y : MaxwellGroup.State} (a : Graph U V) (b : Graph X Y) :
    ⟪U,Y⟫ = -⟪V,X⟫ := by
  have k := (a.derivative 0).inner ℝ (b.derivative 0)
  have z : (fun t : ℝ => ⟪MaxwellGroup.free t U, MaxwellGroup.free t X⟫) =
      fun _ => ⟪U,X⟫ := by
    funext t
    let m : MaxwellGroup.State →ₗᵢ[ℝ] MaxwellGroup.State :=
      ⟨(MaxwellGroup.free t).toLinearMap.restrictScalars ℝ,(MaxwellGroup.free t).norm_map⟩
    exact m.inner_map_map _ _
  rw [free_zero,free_zero,free_zero,free_zero,z] at k
  exact eq_neg_of_add_eq_zero_left (k.unique (hasDerivAt_const _ _))

theorem pair_induced (d : Loaded b W S w Λ) (i : Fin 6) (u : ℝ≥0∞) :
    ⟪field v d.width d.length,induced d.profile.data i u⟫ =
      -⟪entry d,relaxed d.profile.data i u⟫ :=
  graph_pair (launch_graph d).choose_spec.1 (relaxed_graph d.profile.data i u)

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
