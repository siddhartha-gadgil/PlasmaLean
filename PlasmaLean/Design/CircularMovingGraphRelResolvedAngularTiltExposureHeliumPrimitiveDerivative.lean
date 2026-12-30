/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumPrimitivePacket

/-! # Strong differentiability at positive time via bounded products -/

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

namespace Helium

variable {q F G H : ℝ} {r f g h : Species.Momentum → ℝ}
  {X : PhaseHilbert} {S : PhaseHilbert →L[ℝ] MaxwellGroup.State}
  {A : ℝ → PhaseHilbert →L[ℝ] MaxwellGroup.State}

theorem packet_deriv (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (v : Mask g G) (i : ∀ y, f y * r y = g y)
    (X : PhaseHilbert) (p : 0 < t) :
    HasDerivAt (packet r f X) (-packet r g X t) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine mask_tendsto (m:=fun s y => _root_.slope (fun b => amplitude r f b y) t s)
    (f:=fun y => -amplitude r g t y) (F:=G) X ?_ ?_ ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds p),
      self_mem_nhdsWithin] with s k l
    refine ⟨amplitude_slope m n u v i p.le k.le l,?_⟩
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (packet r f X s - packet r f X t),
      Lp.coeFn_sub (packet r f X s) (packet r f X t),packet_ae m n u X k.le,
      packet_ae m n u X p.le] with z j a b c
    rw [j,Pi.smul_apply,a,Pi.sub_apply,b,c,slope_def_module,smul_eq_mul,smul_eq_mul]
    ring

  · refine ⟨(amplitude_mask m n v p.le).meas.neg,fun y => ?_⟩
    rw [abs_neg]
    exact (amplitude_mask m n v p.le).bd y
  · filter_upwards [Lp.coeFn_neg (packet r g X t),packet_ae m n v X p.le] with z a b
    rw [a,Pi.neg_apply,b,neg_mul]
  intro y
  exact hasDerivAt_iff_tendsto_slope.mp (derivative i y t)

theorem packet_read (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (X : PhaseHilbert) (p : 0 ≤ t) :
    current q L (packet r f X t) = read q L (amplitude r f t) X :=
  (amplitude_mask m n u p).read q L X

theorem read_cont (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (X : PhaseHilbert) :
    ContinuousOn (fun t => read q L (amplitude r f t) X) (Ici 0) :=
  ((current q L).continuous.comp_continuousOn (packet_cont m n u X)).congr
    (fun _ p => (packet_read m n u X p).symm)

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
