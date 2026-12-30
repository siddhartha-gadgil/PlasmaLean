/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialConvex

/-! # Positivity, support and the thermal tritium contribution on the resting branch -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem resting_bound (z : Species.Phase) :
    resting d₀ z ∈ Icc 0 (b.C*b.K) ∧
      launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) z ≤ 48 * resting d₀ z := by
  rcases z with ⟨z,i,p⟩
  by_cases a : i = 1
  · subst i
    exact scalar_cap (launch_split x _ _ z 1) (Tritium.even_T x _ _ z)
      (fun q => d₀.initial.cap (z,1,q)) p
  simp only [resting,a,ite_false]
  have j := d₀.initial.cap (z,i,p)
  exact ⟨j,by linarith only [j.1]⟩

theorem resting_support (z : Species.Phase) (a : resting d₀ z ≠ 0) :
    z.1 ∈ gas v w Λ ∧ ‖z.2.2‖ ≤ b.Rₘ := by
  rcases z with ⟨z,i,p⟩
  by_cases h : i = 1
  · subst i
    by_contra n
    apply a
    change Angular.part .scalar _ p = 0
    refine Angular.part_zero ?_ _
    intro u m
    by_contra h
    have w := d₀.initial.support (z,1,u) h
    exact n ⟨w.1,m.ge.trans w.2⟩
  simp only [resting,h,ite_false] at a
  exact d₀.initial.support (z,i,p) a

include d₀ in
theorem strict_radius : b.Rₘ < L :=
  b.compatible.2.1.trans_lt (b.compatible.2.2.2.2.2.2.2.1.trans_lt d₀.room)

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
