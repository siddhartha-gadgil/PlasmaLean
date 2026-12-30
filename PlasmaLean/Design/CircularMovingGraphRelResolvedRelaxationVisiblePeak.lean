/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationAbove

/-! # An observed peak detects the original current -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}
variable {m : ℝ → ℝ} {C j k U : ℝ}
open Sensor

theorem tangent_along (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    Along (current₀ d) (tangent d.profile.data x₁ x₂) := by
  apply (along_closed _).mem_of_tendsto (secant_zero d.profile.data p q)
  filter_upwards [self_mem_nhdsWithin] with s i
  exact secant_along d p q (le_of_lt i)

theorem probe_vanishes {e : Space} (a : Along V A) (h : Sensor.probe D e V = 0) :
    Sensor.probe D e A = 0 := by
  apply Lp.ext
  filter_upwards [probe_ae D e A, probe_ae D e V, ae_restrict_of_ae a,
    Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z u b w v
  obtain ⟨r,_,k⟩ := w
  rw [h,v,Pi.zero_apply] at b
  rw [u,k,map_smul,real_inner_smul_right,← b,mul_zero,v,Pi.zero_apply]

theorem visible_peak {e : Space} (p : 0 ≤ x₁) (q : 0 ≤ x₂)
    (l : 0 < peak d.profile.data (Sensor.probe D e) x₁ x₂) :
    Visible (current₀ d) (Sensor.probe D e) := by
  apply visible_probe
  intro h
  rw [peak,probe_vanishes (tangent_along d p q) h,norm_zero,energyRate,zero_pow
    (by decide : 2 ≠ 0),mul_zero] at l
  exact lt_irrefl _ l

theorem Estimate.peak_floor {Y : ℝ → ℝ} {H₀ ρ : ℝ}
    (p : 0 < intensity α) (g : ρ ≤ U/2) (e : Estimate d α P Y H₀ ρ)
    (m : U * (intensity α)^2 ≤ H₀) :
    U/2 ≤ peak d.profile.data P (shares α 0) (shares α 2) := by
  linarith only [(abs_le.mp e.launch).2,g,(le_div_iff₀ (pow_pos p 2)).mpr m]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
