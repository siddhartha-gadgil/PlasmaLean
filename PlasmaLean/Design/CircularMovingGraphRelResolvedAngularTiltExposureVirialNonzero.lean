/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialOpen

/-! # Every electric direction detects the tritium inverse-rate moment on the rim -/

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

/-- Every direction has nonzero electric signal on every positive-depth rim.
The cold subregion used in this proof is chosen uniformly in the rates. -/
theorem static_nonzero (d : BalancedPulse b W S w Λ L F hi rate)
    (p : 0 < ε) {E : Space} (n : ‖E‖ = 1) (q : 0 < δ) :
    Sensor.probe (Sensor.rim v w Λ δ) E (static (chargeUnit ε) L (finalSource d)) ≠ 0 := by
  obtain ⟨η,k,g⟩ := cold_all b
  obtain ⟨U,o,u,f⟩ := pressure_patch d p n (lt_min k q)
  let Y := static (chargeUnit ε) L (finalSource d)
  intro h
  have j : ∀ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ), Sensor.direction E (Y z) = 0 := by
    have r := Sensor.probe_ae (Sensor.rim v w Λ δ) E Y
    change Sensor.probe _ E Y = _ at h
    rw [h] at r
    filter_upwards [r,Lp.coeFn_zero ℝ 2 (volume.restrict (Sensor.rim v w Λ δ))] with z l m
    exact l.symm.trans m
  have a := (ae_restrict_iff' (Sensor.measurable_rim (d:=d) δ)).mp j
  have y : ∀ᵐ z, z ∉ U := by
    filter_upwards [a,(g d).divergence E] with z c b r
    obtain ⟨⟨t,l⟩,m⟩ := f z r
    have i := c ⟨t,(l.trans_le (min_le_right _ _)).le⟩
    have j : Sensor.direction E (Y z) = -fieldDiv (row d E) z :=
      b (l.trans_le (min_le_left _ _)).le
    exact (neg_pos.mpr m).ne (i.symm.trans j)
  exact (o.measure_pos volume u).ne' (by simpa using ae_iff.mp y)

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
