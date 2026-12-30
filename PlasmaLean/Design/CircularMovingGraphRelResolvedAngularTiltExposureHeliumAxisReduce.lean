/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAxisSwap

/-! # The polarized integral at a general detector -/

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

open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)

variable {p q j e l : Space} {κ : ℝ} {f : ℝ → ℝ}
  {D T g : Space → ℝ} {P : Parameters} {u : Cell}

namespace Axis

def linear (P : Parameters) (g T : Space → ℝ) (j e : Space)
    (f : ℝ → ℝ) (z : Space × Space) :=
  scaledRate P.c P.q z * g z.1 * T z.2 * (⟪z.1,j⟫ * beam f e z)

def polar (P : Parameters) (g T : Space → ℝ) (j e : Space)
    (f : ℝ → ℝ) (z : Space × Space) :=
  scaledRate P.c P.q z * g z.1 * T z.2 *
    ((paired f (j+e) z.1 z.2 - paired f (j-e) z.1 z.2)/4)

theorem signed_int (a : Fuel D T g j) (w : Weight f) (P : Parameters) (e : Space) :
    Integrable (signed P D T e f) incidentVolume := by
  obtain ⟨_,h⟩ := w.beam_bound e
  exact ((scaledRate_bound P.hc P.q).test (w.beam_meas e) h).integrable a.dInt a.tInt

theorem first (a : Fuel D T g j) (P : Parameters) (e : Space) (f : ℝ → ℝ)
    (z : Space × Space) :
    linear P g T j e f z = (signed P D T e f z + signed P D T e f (invert z))/2 := by
  obtain ⟨p,q⟩ := z
  have r : scaledRate P.c P.q (-p,-q) = scaledRate P.c P.q (p,q) :=
    Mild.Column.Sheet.rate (LinearIsometryEquiv.neg ℝ) P.c P.q (p,q)
  simp only [linear,signed,pairDensity,invert,Pi.mul_apply,r,beam_neg,a.tEven]
  rw [show D (-p) = D p - 2 * (g p * ⟪p,j⟫) by linarith only [a.dOdd p] ]
  ring

theorem second (a : Fuel D T g j) (w : Weight f) (P : Parameters) (e : Space)
    (z : Space × Space) :
    polar P g T j e f z = (linear P g T j e f z + linear P g T j e f (twist z))/2 := by
  obtain ⟨p,q⟩ := z
  have r := Mild.Column.Sheet.rate (turn q) P.c P.q (p,q)
  change scaledRate _ _ (turn q p,turn q q) = _ at r
  rw [turn_fixed] at r
  simp only [polar,linear,twist,r,w.difference,a.gRad (turn q p) p ((turn q).norm_map _)]
  ring

theorem reduction (a : Fuel D T g j) (w : Weight f) (P : Parameters) (e : Space) :
    Integrable (polar P g T j e f) incidentVolume ∧
    (∫ z, signed P D T e f z ∂incidentVolume) =
      ∫ z, polar P g T j e f z ∂incidentVolume := by
  obtain ⟨h,b⟩ := average invert_volume (signed_int a w P e) (first a P e f)
  obtain ⟨k,c⟩ := average twist_volume h (second a w P e)
  exact ⟨k,b.trans c⟩

end Axis

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
