/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseAlgebra

/-! # Uniform approximation on a compact phase subset -/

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

namespace PolynomialPackets


variable (K : Set Species.Phase) [CompactSpace K]

theorem dense_span (f : C(K,ℝ)) : f ∈ limits K := by
  have h : (multipliers K : Set C(K,ℝ)) ⊆ (limits K : Set C(K,ℝ)) := by
    intro g e
    change g ∈ limits K
    simpa only [mul_one] using (show ∀ v ∈ limits K, g*v ∈ limits K from e) 1 (one_mem K)
  have v : f ∈ (multipliers K).topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (separates K)]
    exact Algebra.mem_top
  exact closure_minimal h (span K).isClosed_topologicalClosure v

theorem uniform (a : Continuous H) {η : ℝ} (p : 0 < η) :
    ∃ g ∈ span K, ∀ z : K, |H z.val - g z| ≤ η := by
  let f : C(K,ℝ) := ⟨fun z => H z.val,a.comp continuous_subtypeVal⟩
  have q : f ∈ closure (span K : Set C(K,ℝ)) := dense_span K f
  obtain ⟨g,j,k⟩ := Metric.mem_closure_iff.mp q η p
  refine ⟨g,j,fun z => ?_⟩
  rw [← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) z).trans k.le

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
