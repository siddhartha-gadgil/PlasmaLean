/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewBalance

/-! # The independent angular defect is excluded by the supporting-plane balance -/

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


namespace Sensor

variable (D : Set Space) (e : Space)


open Onset.Skew

variable {σ : ℝ}


variable {η κ : ℝ} {h g : ℝ → ℝ}



set_option maxHeartbeats 600000 in
theorem skew_nonzero (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (d : 0 < δ) (n : ‖e‖ = 1) (hp : pair dc (rim v w Λ δ) e = 0)
    (f : Space) (i : σ ∈ Icc (0:ℝ) 1) :
    stationary dc (rim v w Λ δ) e +
      Onset.Skew.blend σ (pair dc (rim v w Λ δ) f) ≠ 0 := by
  intro hz
  obtain ⟨o,y,j⟩ := plane_region v dc.length
  obtain ⟨η,q,l,m⟩ := plane_gate b dc d
  obtain ⟨h,g,κ,a,k⟩ := Reciprocal.test_weights x σ (1-σ) i.1 (sub_nonneg.mpr i.2) q.1 q.2
  obtain ⟨C,u,A,i,D,b,v₁⟩ := vacuum_stress dc n
  obtain ⟨cj,kj,dj,zj⟩ := launch_current (d:=dc) (κ/chargeUnit ε)
  rw [pRow_eq dc] at v₁
  have eq := skew_balance e r p k f m l hp hz
  refine exclude_skew w dc.width _ o y j e f n a (row_smooth (d:=dc) e) (stress_smooth dc e)
    cj kj dj zj i u (lt_min b q.1) ?_ eq
  intro z h
  obtain ⟨r,s,t⟩ := v₁ z (h.trans (min_le_left _ _))
  have g := (Mollifier.range dc.width (expand Λ (outsideRegion v)) z).1
  have b := h.trans (min_le_right _ _)
  exact ⟨r,s,weighted_row g b a r s t (fun x => (k _ ⟨x,b⟩).2)⟩

theorem separated (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) :
    Onset.Skew.Separated (stationary dc (rim v w Λ δ)) (pair dc (rim v w Λ δ)) := by
  refine ⟨?_,fun f _ i h => pair_pure dc _ f i h,fun e n h f _ i =>
    skew_nonzero e r p a n h f i⟩
  intro e n s j t k
  rw [affine_probe]
  exact probe_strict e r p a n j k

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
