/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialRegular

/-! # The two current operators on an annular source -/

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

namespace Trial
variable {r : ℝ}

theorem same_on_slab (q L : ℝ) {U V : PhaseHilbert} (d :
    ∀ᵐ z ∂Species.ν, z.2 ∈ CapLocal.slab L → U z = V z) :
    current q L U = current q L V := by
  refine Lp.ext ((toCurrent_eq _ _ (Lp.memLp U)).trans (EventuallyEq.trans ?_
    (toCurrent_eq _ _ (Lp.memLp V)).symm))
  filter_upwards [Measure.ae_ae_of_ae_prod d] with x j
  apply integral_congr_ae
  filter_upwards [j] with p y
  by_cases m : p ∈ CapLocal.slab L
  · rw [y m]
  simp only [cutoffWeight,indicator_of_notMem m,smul_zero]

theorem read_tilted (h : Profile X)
    (d : ∀ t z, X t z ≠ 0 → r ≤ ‖z.2.2‖)
    (p : 0 < r) (q L : ℝ) (a : t ≤ s) :
    slow q L (pack (X t)) + fast q L (s-t) (pack (X t)) =
      current q L (pack (tilted r s X t)) := by
  let U := pack (X t)
  let A := slow_mask.transform U
  let B := attenuation L (s-t) U
  change current q L A + current q L B = _
  rw [← map_add]
  apply same_on_slab
  filter_upwards [Lp.coeFn_add A B,slow_mask.ae U,attenuation_ae L U (sub_nonneg.mpr a),
    pack_ae (profile_mem h t),pack_ae (weight_mem h p s t)] with z j k l g y
  intro m
  change U z = X t z at g
  rw [j,Pi.add_apply,show A z = _ from k,show B z = _ from l,g,y]
  by_cases e : X t z = 0
  · simp only [tilted,e,mul_zero,add_zero]
  have w := d t z e
  have b := mem_closedBall_zero_iff.mp m.2
  by_cases u : z.2.1 = 1
  · simp [u,slowMask,rateMask,p.trans_le w,b,tilted,tilt,decay,max_eq_right w]
  simp [slowMask,rateMask,tilted,tilt,decay,u]

end Trial

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
