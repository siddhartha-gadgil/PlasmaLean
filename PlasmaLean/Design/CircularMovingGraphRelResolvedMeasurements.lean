/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasurement

/-! # SI measurements exist on the same ten-second solutions -/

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


/-- At any fixed stopping radius the representatives can be obtained
for every large device length. This threshold does not depend on the
regularization width, sensor aperture or chosen weak limit. -/
theorem measurements (b : Family J x (chargeUnit ε) M 10)
    (ha : ∀ i, 0 ≤ α i) (ql : b.Q < L) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {w F : ℝ} {hi : Rel.Collision.A+7000 ≤ F} {W S}
      (d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)),
      Nonempty (Measurement d) := by
  let rate (i : Fin 6) (t : ℝ) := α i/t^3
  have h (i : Fin 6) : Measurable (rate i) := by unfold rate; fun_prop
  obtain ⟨_,_,sg⟩ := SheetRun.cube_rates ha (show rate = _ from rfl) L
  obtain ⟨K,_,k⟩ := si_observed v ql h sg b.P b.N (chargeUnit ε)
  obtain ⟨G,D,_,_,pd,j⟩ := Spatial.profiles v.a.p b.P L b.box
  obtain ⟨_,_,sd⟩ := SheetRun.cube_rates ha (show rate = _ from rfl) D
  filter_upwards [k] with Λ g w F hi W S d
  obtain ⟨z,t⟩ := d.evolution.every b.box sg
  obtain ⟨f⟩ := j t
  obtain ⟨o,ho⟩ := g d.evolution (Dilation.back (SI.light*Λ) ⁻¹' v.W)
  obtain ⟨m,_⟩ := measurement d t o ho f pd sd
  exact ⟨m⟩

theorem Fitted.measured (d : Fitted J W M S) (b : Family J x (chargeUnit ε) M 10)
    (pe : 0 < ε) (ha : ∀ i, 0 ≤ α i) :
    ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
        ∃ r : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3), Nonempty (Measurement r) := by
  obtain ⟨L₀,k,t⟩ := d.ten_seconds b (charge_pos pe) ha
  refine ⟨L₀,k,?_⟩
  intro L l F f hi
  filter_upwards [t L l F f hi] with w j
  filter_upwards [j,measurements b ha (k.trans_le l)] with Λ s u
  obtain ⟨r⟩ := s
  exact ⟨r,u r⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
