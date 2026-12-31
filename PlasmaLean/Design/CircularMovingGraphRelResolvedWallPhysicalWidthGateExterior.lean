/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthGatePressure

/-! # Excluding the exterior from the local reaction bill -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

variable {R : ℝ}

theorem exterior_quiet (d : Loaded b W S w Λ) (e : M * (w / Λ) ≤ 1 / 128)
    (a : Apart v (w / Λ))
    (k : JumpBudget (outsideRegion v) J.G (w / Λ) 5.9)
    (g : Rolling (outsideRegion v) R) (q : 200 * (w / Λ) ≤ R) :
    Quiet d (outsideRegion v)ᶜ := by
  have p := div_pos d.width d.length
  apply charge_gate d e (fun _ hz => exterior_fraction g p q hz)
  intro z hz
  apply outer_cost p k
  rcases a.split p z with j|j
  · exact j
  linarith only [exterior_fraction g p q hz,j]

theorem full_fuel (d : Loaded b W S w Λ) (e : M * (w / Λ) ≤ 1 / 128)
    (a : Apart v (w / Λ))
    (j : JumpBudget (inside v) J.F (w / Λ) 6.4)
    (k : JumpBudget (outsideRegion v) J.G (w / Λ) 5.9) :
    FuelLimit d (129/128) := by
  rw [show (129 / 128 : ℝ) = 129 * 32 / 4096 by norm_num]
  exact fuel_bound d e (by norm_num) (pressure_cap (div_pos d.width d.length) a j k)

/-- The face inequalities suffice. No quantitative neighbourhood is
needed when working in the small relative radius limit. -/
theorem gate_eventually (J : Gaps u) (M : ℝ)
    (j : ∀ z ∈ frontier (inside v), ‖v.v.F z - v.v.G z‖ ^ 2 < 6.4)
    (k : ∀ z ∈ frontier (outsideRegion v),
      ‖v.v.G z - (v.H z + v.v.correction.Y z)‖ ^ 2 < 5.9) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {ε w Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField}
      {b : Family J x (Spatial.chargeUnit ε) M 10}
      (d : Loaded b W S w Λ), w / Λ = r →
      Quiet d (outsideRegion v)ᶜ ∧ FuelLimit d (129/128) := by
  obtain ⟨R,g⟩ := u.last.rolling
  have hin : ∀ᶠ r in 𝓝[>] (0 : ℝ), JumpBudget (inside v) J.F r 6.4 :=
    jump_budget J.first v.v.dom.ci (fun z hz => by rw [J.first_trace hz]; exact j z hz)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), JumpBudget (outsideRegion v) J.G r 5.9 :=
    jump_budget J.last v.v.dom.co (fun z hz => by rw [J.last_trace hz]; exact k z hz)
  have m : Tendsto (fun r => M * r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      (continuous_const.mul continuous_id).continuousAt : Tendsto (fun r => M*r) _ (𝓝 (M*0)))
  filter_upwards [hin,hout,apart_eventually v,
    Ioo_mem_nhdsGT (div_pos g.positive (by norm_num : (0:ℝ) < 200)),
    m.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/128))] with r i o a l f ε w Λ W S b d e
  subst r
  exact ⟨exterior_quiet d f.le a o g (by linarith only [l.2]),full_fuel d f.le a i o⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
