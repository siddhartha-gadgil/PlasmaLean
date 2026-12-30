/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedForces
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedJump

/-! # A single tritium trial works on a sublinear band -/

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
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Discrepancy.Comparison

theorem sublinear (R : ℝ) (q : Tendsto (fun y => Q y / y) atTop (𝓝 0)) (h : Trial X)
    (a : Consistent d₀ X T η) (p : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ {α}, Band R Q y α → Plan d₀ T η y α X := by
  obtain ⟨τ,j,u⟩ := trial_near d₀ h.toProfile T p
  have l : Tendsto (fun y : ℝ => T/y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [scaled_jump (R:=R) h.toProfile T q p,u,l.eventually (gt_mem_nhds j.1)]
    with y f g k α z
  refine ⟨h.toProfile,?_,?_,?_⟩
  · rw [show X 0 = 0 from funext h.init]
    exact zero_bound p.le
  · filter_upwards [f α z] with δ d s m
    exact ((a s m).add (d s m)).mono (two_mul _).symm.le
  intro d
  filter_upwards [g α d] with n b s v
  exact b s ⟨v.1,v.2.trans k.le⟩

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
