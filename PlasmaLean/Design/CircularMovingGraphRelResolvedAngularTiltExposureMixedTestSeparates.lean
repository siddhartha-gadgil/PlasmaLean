/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedTestRobust

/-! # A detectable linear coefficient precludes all pure quartic fits -/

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

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {slow : P →L[ℝ] MaxwellGroup.State} {fast : ℝ → P →L[ℝ] MaxwellGroup.State}
  {G : ℝ → P} {X : P} {a A B : ℝ} {U : Set Space}

theorem separates (h : Damped fast G X a A B) (g : Detected U (bias slow fast G X)) :
    Separates U (response slow fast G) := by
  obtain ⟨m,l,j,u⟩ := g
  intro R
  filter_upwards [shift_gap h slow l R] with t b
  obtain ⟨z,p,w⟩ := b
  let F := response slow fast G
  obtain ⟨η,e,f⟩ := five_relative (sq_nonneg (‖F t‖+R)) p
  choose ρ k n using fun s => stable_norm (F s) R (show 0 < z/4 by positivity)
  refine ⟨η,e,ρ,k,?_⟩
  intro J v Y y
  have a := fun s x => n s J v (Y s) (y s x)
  have c := (norm_add_le (F t) J).trans (add_le_add le_rfl v)
  have i : ‖ContinuousLinearMap.id ℝ MaxwellGroup.State‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact le_rfl
  refine ⟨f (pow_le_pow_left₀ (norm_nonneg _) c 2) (w J v _ i j) (fun s x => (a s x).1),?_⟩
  intro D d E q
  have r := Relaxation.probe_cap D q
  exact f (pow_le_pow_left₀ (norm_nonneg _) ((clm_norm r _).trans c) 2)
    (w J v _ r (u _ d _ q)) (fun s x => (a s x).2 D E q)

end Mixed

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
