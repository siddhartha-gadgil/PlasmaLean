/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLimit

/-! # One aperture for the strong limit and Brownian observations -/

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
variable {d : Loaded b W S w Λ}

structure Chamber (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) : Prop where
  room : b.Q < L
  controlled : Controlled d L hi
  laws : ∃ H > (0:ℝ), ∃ K ≥ (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, charges (Spatial.chargeUnit ε) i ≠ 0 → H ≤ α i) →
      ∃ r : Physical d L hi α K, ∃ Q : Fin 4 → Measure Book,
        ∀ i, ∃ B, WeakSDE (domain b.R Λ) r.system i (Q i) B

theorem Chamber.populated (h : Chamber d L hi) : Populated d L hi := by
  obtain ⟨H,u,K,_,q⟩ := h.laws
  filter_upwards [eventually_ge_atTop (fun _ : Fin 6 => H)] with α a
  obtain ⟨r,_⟩ := q α (fun i => u.le.trans (a i)) (fun i _ => a i)
  exact ⟨r.evolution⟩

end Fast

theorem fixed_chamber (b : Family J x (Spatial.chargeUnit ε) M 10) (pw : 0 < w) :
    ∃ L₀ > b.Q+2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
      Fast.Chamber d L hi := by
  obtain ⟨L₀,z,m⟩ := fixed_laws b pw
  obtain ⟨L₁,_,g⟩ := fixed_controlled b pw
  refine ⟨max L₀ L₁,z.trans_le (le_max_left ..),?_⟩
  intro L l F f hi Λ W S d
  have y := max_le_iff.mp l
  exact ⟨(lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 2)).trans (z.trans_le y.1),
    g L y.2 F f hi d,m L y.1 F f hi d⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
