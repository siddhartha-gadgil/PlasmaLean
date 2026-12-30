/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureAngular
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerMaxwell

/-! # Normalized Maxwell change as a retarded integral of the current increment -/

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

variable {Y : ℝ → MaxwellGroup.State} {ρ : ℝ}

theorem retarded_int (i : IntervalIntegrable Y volume 0 t) (p : 0 ≤ t) :
    IntegrableOn (fun u => free (t-u) (Y u)) (Ioc 0 t) := by
  have b := (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mp (back_int i)
  simp only [sub_eq_add_neg,MaxwellGroup.group]
  exact (free t).toContinuousLinearMap.integrable_comp b

theorem retarded_eq (i : IntervalIntegrable Y volume 0 t) (p : 0 ≤ t) :
    MaxwellGroup.forced 0 (fun s => -Y s) t = -(∫ u in Ioc 0 t, free (t-u) (Y u)) := by
  have b := (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mp (back_int i)
  rw [MaxwellGroup.forced,interaction,zero_add,intervalIntegral.integral_of_le p]
  simp only [map_neg,integral_neg]
  change -((free t).toContinuousLinearMap (∫ u in Ioc 0 t, free (-u) (Y u))) = _
  rw [← (free t).toContinuousLinearMap.integral_comp_comm b]
  simp only [LinearIsometry.coe_toContinuousLinearMap,← MaxwellGroup.group,sub_eq_add_neg]

theorem change_eq (d : BalancedPulse b W S w Λ L F hi rate) (p : 0 ≤ t) :
    normalizedChange d t =
      (2/t^2) • ∫ u in Ioc 0 t, free (t-u) (d.evolution.J u - current₀ d) := by
  have i := d.evolution.whole.timeInt
  have a := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (t:=t) (g:=fun s => -d.evolution.J s) (j:=fun _ => -current₀ d)
    i.neg.intervalIntegrable intervalIntegrable_const
  rw [fixed d p,sub_self] at a
  have j := retarded_eq (Y:=fun u => d.evolution.J u - current₀ d)
    (i.intervalIntegrable.sub intervalIntegrable_const) p
  simp only [normalizedChange,a,← neg_sub',j,smul_neg,neg_mul,neg_smul,neg_neg,smul_smul,div_eq_mul_inv]

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
