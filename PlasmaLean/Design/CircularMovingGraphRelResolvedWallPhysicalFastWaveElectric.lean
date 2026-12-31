/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveMatched
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetProjection

/-! # The finite-exposure correction is purely electric -/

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

theorem project_current {f : Species.Phase → ℝ} (q R : ℝ) (m : MemLp f 2 Species.ν) :
    Onset.project (toCurrent q R f) = toCurrent q R f := by
  apply Lp.ext
  filter_upwards [Onset.select.coeFn_compLpL (toCurrent q R f),toCurrent_eq q R m,
    Onset.sections m] with z j a k
  rw [Onset.project,j,a,currentPart,← Onset.select.integral_comp_comm
    (section_bound q R k).1]
  apply integral_congr_ae
  filter_upwards with p
  rw [map_smul,cutoffWeight]
  by_cases h : p ∈ CapLocal.slab R
  · rw [indicator_of_mem h,Species.weight,map_smul,select_electric]
  rw [indicator_of_notMem h,map_zero]

theorem project_average (d : Loaded b W S w Λ) (i : Fin 6) (p : 0 ≤ s) :
    Onset.project (Relaxation.average d.profile.data i s) =
      Relaxation.average d.profile.data i s := by
  rw [Relaxation.average,← Onset.project.intervalIntegral_comp_comm
    (Relaxation.interval d.profile.data i p zero_le_one)]
  apply intervalIntegral.integral_congr
  intro y a
  rw [uIcc_of_le zero_le_one] at a
  exact project_current _ _ (lost_mem d.profile.data i (mul_nonneg p a.1))

theorem project_entry (d : Loaded b W S w Λ) :
    Onset.project (entry d) = entry d := by
  apply Lp.ext
  filter_upwards [Onset.select.coeFn_compLpL (entry d),entry_ae d] with x i j
  exact i.trans ((congrArg Onset.select j).trans ((select_electric _).trans j.symm))

theorem magnetic_free (d : Loaded b W S w Λ) (p : ∀ i, 0 ≤ α i) (q : 0 ≤ t) :
    ∀ᵐ z, readB (composite d α t z) = readB (freeState d t z) := by
  let A := t • (Relaxation.profile d.profile.data (α 0*t) (α 2*t) - entry d)
  have e : Onset.project A = A := by
    unfold A Relaxation.profile
    rw [map_smul,map_sub,map_add,project_entry,project_average _ _ (mul_nonneg (p 0) q),
      project_average _ _ (mul_nonneg (p 2) q)]
  have v := Onset.select.coeFn_compLpL A
  rw [show Onset.select.compLpL 2 volume A = A from e] at v
  filter_upwards [Lp.coeFn_add (freeState d t) A,v] with z a i
  change readB ((freeState d t + A) z) = _
  rw [a,Pi.add_apply,map_add,add_eq_left]
  rw [show A z = Onset.select (A z) from i,Onset.select,ContinuousLinearMap.comp_apply]
  ext j
  fin_cases j <;> simp [readB,injection]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
