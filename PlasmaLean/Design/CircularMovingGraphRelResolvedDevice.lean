/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBalancedTen
public import PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds

/-! # One device supports both the sharp and the resolved launch -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Mild.Pulse.Spatial

/-- A single reference winding works for all the reaction coefficients.
Each coefficient has a pair of calibrated homogeneous preparations. -/
def SmoothExperiment (v : Device τ β) (W : Set Space) : Prop :=
  ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
    Fitted J W M S ∧
    ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone v.a c 1, ∃ y : Zone v.a c 0.9,
      Homogeneous x ∧ Homogeneous y ∧ Reacting x y pulsePermeability v.v v.H ∧
      ∀ ε : ℝ, 0 < ε → ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
        ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
          Nonempty (BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3))

theorem smooth_experiment (v : Device τ β) (o : IsOpen W) (i : faces v ⊆ W) :
    SmoothExperiment v W := by
  obtain ⟨u,J,M,S,d,f⟩ := ten_second_balanced v o i
  refine ⟨u,J,M,S,d,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy⟩ := v.zones c hc
  exact ⟨x,y,hx,hy,(v.trials x y).1,fun _ pe => f x y pe⟩

end Resolved
end Matched

/-- The same geometry and wall serve throughout. The sharp and smooth
launches have separate distributions and evolutions. In particular the
sharp pulse's transport bounds are not asserted here for the smooth one. -/
theorem smooth_current_device (τ β : ℝ) (pt : 0 < τ) (pb : 0 < β) :
    ∃ v : Device τ β, CompleteWall v.a pulsePermeability β v.v v.H ∧
      v.TenSeconds ∧ ∀ W : Set Space, IsOpen W → Matched.Mollifier.faces v ⊆ W →
        Matched.Resolved.SmoothExperiment v W := by
  obtain ⟨v,h⟩ := device_with_transport τ β pt pb
  exact ⟨v,h,v.ten_seconds,fun _ => Matched.Resolved.smooth_experiment v⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
