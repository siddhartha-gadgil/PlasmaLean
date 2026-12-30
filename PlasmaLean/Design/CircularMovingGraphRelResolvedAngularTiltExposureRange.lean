/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureCover
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureReach

/-! # Uniform approximation by the angular equation on a compact exposure range -/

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


variable {Y : ℝ → PhaseHilbert} {K : Set ℝ} {η : ℝ}

theorem difference_bound {X Y : PhaseHilbert} (h : dist X Y ≤ η) :
    Angular.Bound (⇑X - ⇑Y) η := by
  rw [dist_eq_norm,Lp.norm_def] at h
  exact ((self_bound (Lp.memLp (X - Y))).mono h).congr (Lp.coeFn_sub ..)

theorem SpatialDensity.uniform (a : SpatialDensity) (k : IsCompact K) (c : ContinuousOn Y K)
    (p : 0 < η) :
    ∃ X, Trial X ∧ Profile (forced X) ∧
      ∀ s ∈ K, Angular.Bound (⇑(Y s) - forced X s) η := by
  obtain ⟨r,q,u⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous c) _ (half_pos p)
  have b (t : ℝ) (m : t ∈ K) :
      ∃ X, Flexible X ∧ ∀ z ∈ K, dist z t < r → Angular.Bound (⇑(Y z) - X z) η := by
    obtain ⟨X,h,b⟩ := a (Lp.memLp (Y t)) (half_pos p)
    refine ⟨fun _ => X,h,fun z e v => ?_⟩
    have j := (difference_bound (u z e t m v).le).add b
    rwa [sub_add_sub_cancel,add_halves] at j
  obtain ⟨D,d,m⟩ := k.elim_nhds_subcover (fun t => ball t (r/2))
    (fun _ _ => ball_mem_nhds _ (half_pos q))
  obtain ⟨G,h,f⟩ := finite_glue q b D d
  obtain ⟨j,X,l,e⟩ := h.reachable
  refine ⟨X,l,e.symm ▸ j,?_⟩
  intro s hs
  rw [e]
  obtain ⟨t,g,w⟩ := mem_iUnion₂.mp (m hs)
  exact f s hs ⟨t,g,mem_ball.mp w⟩


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
