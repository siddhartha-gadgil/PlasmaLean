/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationShare

/-! # At complete relaxation the deficit is the entire launch current -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

theorem launch_current (d : BalancedPulse b W S w Λ L F hi rate) :
    share d.profile.data 0 + share d.profile.data 2 = current₀ d := by
  rw [share_sum]
  apply Lp.ext
  let l := d.profile.data
  filter_upwards [toCurrent_eq (chargeUnit ε) b.Rₘ (launch_test l).mem,carries d,
    Species.current_eq masses (charges (chargeUnit ε)) masses_pos l.total,
    Measure.ae_ae_of_ae_prod l.law] with z a f h g
  rw [a,f,h,currentPart]
  apply integral_congr_ae
  filter_upwards [g] with m r
  rw [r,cutoffWeight]
  by_cases k : m ∈ CapLocal.slab b.Rₘ
  · rw [indicator_of_mem k]
  have e : launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,m) = 0 :=
    not_ne_iff.mp fun a => k ⟨trivial,mem_closedBall_zero_iff.mpr (l.support _ a).2⟩
  rw [e,zero_smul,zero_smul]

theorem limit_full (d : BalancedPulse b W S w Λ L F hi rate)
    {ι : Type} {u : Filter ι} {g h : ι → ℝ} (a : Tendsto g u atTop) (b : Tendsto h u atTop) :
    Tendsto (fun z => response d.profile.data 0 (g z) + response d.profile.data 2 (h z))
      u (𝓝 (current₀ d)) := by
  rw [← launch_current d]
  exact ((saturation d.profile.data 0).comp a).add ((saturation d.profile.data 2).comp b)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
