/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredFields
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltObserved

/-! # Exact measurements uniform over angular strengths in a box -/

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


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}

theorem exact_measurements_on (b : Family J x (chargeUnit ε) M 10)
    (cover : Covers b y) {rates : RateSet} (safe : ∀ α, rates α → ∀ i, 0 ≤ α i)
    (bd : LaunchCap.Bounds v.v v.H C₀) (budget : UniformBudget v (chargeUnit ε) 10 (by norm_num)
      b.P b.P₀ b.R b.N b.Q b.box rates C₀)
    (ql : b.Q < L) (hi : Rel.Collision.A+7000 ≤ F) :
    ∃ K ≥ (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {α : Fin 6 → ℝ}, rates α →
    ∀ {w : ℝ} {W S}
      (d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)),
      ∀ z, d.evolution.Traced z → ∃ r : Measurement d, r.cells = z ∧ ExactFields r K := by
  obtain ⟨_,_,cost⟩ := budget
  obtain ⟨cut,p,prior⟩ := cost L ql F hi
  obtain ⟨K,kn,k⟩ := prior.observed bd p
  obtain ⟨G,D,_,_,pd,j⟩ := Spatial.profiles v.a.p b.P L b.box
  refine ⟨max K (‖readB‖ * C₀ + C₀),kn.trans (le_max_left _ _),?_⟩
  filter_upwards [k] with Λ g α ha w W S d
  have n := safe α ha
  obtain ⟨_,_,sg⟩ := SheetRun.cube_rates n rfl L
  obtain ⟨_,_,sd⟩ := SheetRun.cube_rates n rfl D
  intro z t
  obtain ⟨f⟩ := j t
  obtain ⟨o,ho⟩ := g ha d.evolution (Dilation.back (SI.light*Λ) ⁻¹' v.W)
  obtain ⟨m,hm,eq⟩ := tracked d cover t sg bd o ho
  exact exact_fields d t m hm f pd sd eq

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
