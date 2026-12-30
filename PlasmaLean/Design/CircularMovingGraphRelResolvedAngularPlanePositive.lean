/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlaneBound
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressRows
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneExclude

/-! # Every directional current response is nonzero arbitrarily close to the vacuum -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


variable {η κ : ℝ} {h g : ℝ → ℝ}



set_option maxHeartbeats 600000 in
theorem cold_positive
    (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {e : Space} (n : ‖e‖ = 1) (d : 0 < δ) :
    ∃ᵐ z ∂volume, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc 0 δ ∧
      ⟪e,readE (affine dc s t z)⟫ ≠ 0 := by
  intro f
  obtain ⟨o,y,j⟩ := plane_region v dc.length
  obtain ⟨η,q,l,m⟩ := plane_gate b dc d
  obtain ⟨h,g,κ,a,k⟩ := Reciprocal.test_weights x s t hs ht q.1 q.2
  obtain ⟨C,u,A,i,D,b,v₁⟩ := vacuum_stress dc n
  obtain ⟨cj,kj,dj,zj⟩ := launch_current (d:=dc) (κ/chargeUnit ε)
  rw [pRow_eq dc] at v₁
  have eq := plane_balance s t r p k e m (by
    filter_upwards [f] with z w₁ m₁
    exact by_contra fun u => w₁ ⟨⟨m₁.1,m₁.2.trans l⟩,u⟩)
  refine exclude w dc.width _ o y j e n a (row_smooth (d:=dc) e) (stress_smooth dc e)
    cj kj dj zj i u (lt_min b q.1) ?_ eq
  intro z h
  obtain ⟨r,s,t⟩ := v₁ z (h.trans (min_le_left _ _))
  have g := (Mollifier.range dc.width (expand Λ (outsideRegion v)) z).1
  have b := h.trans (min_le_right _ _)
  exact ⟨r,s,weighted_row g b a r s t (fun x => (k _ ⟨x,b⟩).2)⟩

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
