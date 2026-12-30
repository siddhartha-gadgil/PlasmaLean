/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSlope
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneWeights

/-! # Construction of the cold supporting-plane test weights from the measured rates -/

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

variable {D : Matched.Seed} {j y : Space} {m l a : ℝ}

namespace Reciprocal

variable {a : Preparation} (Z : Zone a c 1) (s t : ℝ)


theorem test_weights (hs : 0 ≤ s) (ht : 0 ≤ t) {η : ℝ} (p : 0 < η) (q : η ≤ 1) :
    ∃ (h g : ℝ → ℝ) (κ : ℝ), Weights h g η ∧
      ∀ y ∈ Ioc (0:ℝ) η, h y * dragSum Z s t (cold y) = κ ∧
        g y = h y * Velocity.ZB (calibrated Z) (cold y) := by
  obtain ⟨n,f,κ,c,i,e⟩ := normalizer Z s t hs ht
  let j := f * Velocity.ZB (calibrated Z)
  have d : ContDiff ℝ ∞ j := c.mul (Velocity.smooth_ZB _)
  have a : Ioc (0:ℝ) η ⊆ Ioc 0 1 := Ioc_subset_Ioc_right q
  have b : Icc (0:ℝ) η ⊆ Icc 0 1 := Icc_subset_Icc_right q
  refine ⟨slowWeight n f,slowWeight n j,κ,⟨p,(weight_cont n c).mono b,(weight_cont n d).mono b,
    fun _ v => mul_pos (pow_pos (ice_pos (a v)) n) (i _),
    fun _ v => weight_smooth n c (a v),fun _ v => weight_smooth n d (a v),
    weight_limit n c c i,weight_limit n d c i⟩,?_⟩
  intro y v
  simp only [slowWeight,← ice_pos_eq v.1,j,Pi.mul_apply,mul_assoc]
  exact ⟨by rw [← mul_assoc]; exact e _ (ice_pos (a v)),trivial⟩

end Reciprocal

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
