/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialMaxwell
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialElectric
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureContinuity
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerElectric
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearPhysical

/-! # The electric response and exact mixed-profile integral -/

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

namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
variable {R y η : ℝ} {Q : ℝ → ℝ}

theorem electric_scatter (i : Fin 6) :
    project (scatter d₀.profile.data i) = scatter d₀.profile.data i := by
  apply Lp.ext
  filter_upwards [select.coeFn_compLpL (scatter d₀.profile.data i),
    scatter_ae d₀.profile.data i] with z j k
  rw [project,j,k]
  unfold dipoleSlope
  apply fixed_integral
  intro p
  rw [map_smul,Species.weight,map_smul,select_electric]

theorem electric_slope (α : Fin 6 → ℝ) :
    project (pulseSlope d₀.profile.data α 0) = pulseSlope d₀.profile.data α 0 := by
  rw [pulseSlope_zero,map_add,map_smul,map_smul,electric_scatter,electric_scatter]

def combinedSlope (α : Fin 6 → ℝ) (s : ℝ) :=
  slopeAt d₀ s + s • pulseSlope d₀.profile.data α 0

theorem combined_cont (α : Fin 6 → ℝ) (s : ℝ) :
    ContinuousOn (combinedSlope d₀ α) (Icc 0 s) :=
  ((slope_cont d₀).mono Icc_subset_Ici_self).add (continuous_id.smul continuous_const).continuousOn

theorem combined_integral (α : Fin 6 → ℝ) (p : 0 < s) :
    (2/s^2) • ∫ u in Ioc (0:ℝ) s, combinedSlope d₀ α u =
      response (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) s +
        pulseSlope d₀.profile.data α 0 := by
  have a : IntegrableOn (slopeAt d₀) (Ioc 0 s) :=
    ((slope_cont d₀).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have b : IntegrableOn (fun u : ℝ => u • pulseSlope d₀.profile.data α 0) (Ioc 0 s) :=
    (continuous_id'.smul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold combinedSlope
  rw [integral_add a b,integral_smul_const,smul_add,smul_smul]
  have j : (∫ u in Ioc (0:ℝ) s, u) = s^2/2 := by
    rw [← intervalIntegral.integral_of_le p.le,integral_id]
    simp
  rw [j,show 2/s^2 * (s^2/2) = 1 by field_simp,one_smul]
  rfl

end Mixed

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
