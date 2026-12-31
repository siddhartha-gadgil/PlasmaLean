/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetSaturated
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationCompare

/-! # Every projected dipole response is bounded by the projected launch current -/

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

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Onset.Relaxation
variable {i : Fin 6}

theorem dominated_response (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2) (p : 0 ≤ s) :
    Forward (entry d) (Relaxation.share d.profile.data i -
      Relaxation.response d.profile.data i s) := by
  let Y := J.state w Λ (S (w/Λ))
  have eq : Relaxation.radial x (chargeUnit ε) Y i (fun _ => 1) -
      Relaxation.radial x (chargeUnit ε) Y i (Relaxation.lost s) =
      Relaxation.radial x (chargeUnit ε) Y i (fun t => 1 - Relaxation.lost s t) := by
    funext z
    simp only [Pi.sub_apply,Relaxation.radial]
    ring
  have g := full_mem d.profile.data i
  have j := lost_mem d.profile.data i p
  have k := g.sub j
  change MemLp (Relaxation.radial x (chargeUnit ε) Y i (fun _ => 1) -
      Relaxation.radial x (chargeUnit ε) Y i (Relaxation.lost s)) 2 Species.ν at k
  rw [eq] at k
  rw [Relaxation.share,Relaxation.response,subtract _ _ g j,add_sub_cancel_left,eq]
  filter_upwards [current_value d,radial_slice d.profile.data k] with z e h
  rw [e,h.2]
  exact weighted_local d.profile.data r z (initial_scale d z).1.le
    (fun y _ => sub_pos.mpr (lost_gap s y)) h.1

theorem dominated_average (d : Loaded b W S w Λ) (r : i = 0 ∨ i = 2) (p : 0 ≤ s) :
    Along (entry d) (Relaxation.average d.profile.data i s) ∧
    Along (entry d) (Relaxation.share d.profile.data i - Relaxation.average d.profile.data i s) := by
  have j := interval d.profile.data i p zero_le_one
  constructor
  · rcases p.eq_or_lt with e|e
    · rw [← e,Relaxation.average_zero]
      exact along_zero _
    exact along_average j (fun _ z => (forward_response d r (mul_pos e z.1)).along)
  have e : (∫ _ in (0:ℝ)..1, Relaxation.share d.profile.data i) =
      Relaxation.share d.profile.data i := by simp
  rw [← e,Relaxation.average,← intervalIntegral.integral_sub intervalIntegrable_const j]
  exact along_average (intervalIntegrable_const.sub j)
    (fun _ z => (dominated_response d r (mul_nonneg p z.1.le)).along)

theorem dominated_profile (d : Loaded b W S w Λ) (p : 0 ≤ s) (q : 0 ≤ t) :
    ‖Sensor.probe D e (Relaxation.profile d.profile.data s t)‖ ≤
      ‖Sensor.probe D e (entry d)‖ := by
  obtain ⟨u,v⟩ := dominated_average d (.inl rfl) p
  obtain ⟨k,l⟩ := dominated_average d (.inr rfl) q
  have g := v.add l
  rw [sub_add_sub_comm,launch_current] at g
  by_cases j : Sensor.probe D e (entry d) = 0
  · rw [Relaxation.profile,probe_vanishes (u.add k) j,norm_zero]
    exact norm_nonneg _
  exact (visible_probe j).norm_le (u.add k) g

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
