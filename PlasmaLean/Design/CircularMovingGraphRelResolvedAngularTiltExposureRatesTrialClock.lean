/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTrialResidual

/-! # Splitting retained species by attenuation -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Rates
variable {a : Rates} {Y : ℝ → Species.Phase → ℝ} {r : ℝ}

theorem read_tilted (a : Rates) (h : Profile X)
    (d : ∀ t z, X t z ≠ 0 → r ≤ ‖z.2.2‖)
    (p : 0 < r) (q L : ℝ) (l : t ≤ s) :
    a.slow q L (pack (X t)) + a.fast q L (s-t) (pack (X t)) =
      current q L (pack (a.tilted r s X t)) := by
  let U := pack (X t)
  let A := a.slow_mask.transform U
  let B := (a.rate_mask L (le_max_left (0:ℝ) (s-t))).transform U
  have j : ⇑B =ᵐ[Species.ν] (fun z => a.rateMask L (s-t) z.2 * U z) := by
    refine ((a.rate_mask L (le_max_left (0:ℝ) (s-t))).ae U).trans ?_
    rw [max_eq_right (sub_nonneg.mpr l)]
  change current q L A + current q L B = _
  rw [← map_add]
  apply Trial.same_on_slab
  filter_upwards [Lp.coeFn_add A B,a.slow_mask.ae U,j,
    pack_ae (Trial.profile_mem h t),pack_ae (a.weight_mem h p s t)] with z j k l g y
  intro m
  change U z = X t z at g
  rw [j,Pi.add_apply,show A z = _ from k,show B z = _ from l,g,y]
  by_cases e : X t z = 0
  · simp only [tilted,e,mul_zero,add_zero]
  have w := d t z e
  have b := mem_closedBall_zero_iff.mp m.2
  by_cases u : z.2.1 ∈ a.lost
  · simp [u,a.zero _ u,slowMask,rateMask,tilted,tilt,keepMask]
  rcases (a.pos z.2.1).eq_or_lt with v|v
  · simp [u,v.symm,slowMask,rateMask,tilted,tilt,keepMask,trialDecay]
  simp [u,v,v.ne',p.trans_le w,b,slowMask,rateMask,tilted,tilt,trialDecay,keepMask,max_eq_right w]

end Rates

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
