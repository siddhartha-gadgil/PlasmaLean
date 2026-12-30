/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedMaxwell
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesPath

/-! # An electric profile for each compactified set of angular rates -/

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

namespace Rates

variable {a : Rates} {α : ℕ → Fin 6 → ℝ} {R η y : ℝ}
variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem electric_profile (a : Rates) (q L : ℝ) (G : ℝ → PhaseHilbert) (s : ℝ) :
    project (response (a.slow q L) (a.fast q L) G s) =
      response (a.slow q L) (a.fast q L) G s := by
  rw [response,map_smul]
  congr 1
  apply fixed_integral
  intro t
  unfold correction
  apply fixed_integral
  intro u
  rw [map_add,slow,fast,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    electric_current,electric_current]

theorem add_linear {G : ℝ → MaxwellGroup.State} (B : MaxwellGroup.State)
    (p : 0 < s) (c : ContinuousOn G (Icc 0 s)) :
    (2/s^2) • ∫ u in Ioc (0:ℝ) s, (G u + u • B) =
      (2/s^2) • (∫ u in Ioc (0:ℝ) s, G u) + B := by
  have b : IntegrableOn (fun u : ℝ => u • B) (Ioc 0 s) :=
    (continuous_id'.smul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_add (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) b,
    integral_smul_const,smul_add,smul_smul]
  have j : (∫ u in Ioc (0:ℝ) s, u) = s^2/2 := by
    rw [← intervalIntegral.integral_of_le p.le,integral_id]
    simp
  rw [j,show 2/s^2 * (s^2/2) = 1 by field_simp,one_smul]

end Rates

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
