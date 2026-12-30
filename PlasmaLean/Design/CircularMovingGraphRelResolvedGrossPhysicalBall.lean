/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossSimultaneous

/-! # Physical-radius cuts in the quiet core -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

namespace Measurement
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

theorem physical_ball (k : v.Fits U δ) (j : ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ)) :
    closure (ball ((SI.light*Λ) • U) ρ) ⊆ protectedSI v W w Λ := by
  let D := SI.light*Λ
  have p : 0 < D := mul_pos light_pos d.length
  have e : Gross.region (ball U (ρ/D)) D = ball (D • U) ρ := by
    rw [Gross.region,Dilation.scaled_region p,Gross.scale_ball p,mul_div_cancel₀ _ p.ne']
  have i : closure (ball U (ρ/D)) ⊆ core v.pair.R v.pair.z :=
    (closure_minimal ((ball_subset_ball ((div_le_iff₀ p).mpr (j.2.trans_eq (mul_comm D δ)))).trans ball_subset_closedBall) isClosed_closedBall).trans k.closed
  rw [← e]
  refine ((Homeomorph.smulOfNeZero D p.ne').image_closure _).symm.subset.trans
    (physical_region d.length ?_)
  exact fun _ m => h.clear.inner (subset_closure (v.pair.nest (subset_closure (i m))))

theorem ball_population (k : v.Fits U δ) (j : ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ))
    (i : PulseSpecies) :
    Gross.population r.input.state.signals (ball ((SI.light*Λ) • U) ρ) i =
      ρ^3 * Gross.initial (ball 0 1) i := by
  have z : (0:ℝ) ∈ I := by norm_num [I]
  have eq : r.input.state.signals.count i 0 =ᵐ[volume.restrict (ball ((SI.light*Λ) • U) ρ)]
      fun _ => 10^20*launchShare i := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    have f := r.fixed_quiet h z (r.physical_ball h k j (subset_closure hp))
    change (r.system.u (position i)).number 0 p = _
    rw [f.number,SI.System.launch_number,mul_one]
  rw [Gross.population,Cuts.mass,integral_congr_ae eq,setIntegral_const,smul_eq_mul,
    Gross.initial,Gross.ball_volume _ j.1.le,Gross.ball_volume _ zero_le_one,one_pow,
    one_mul,mul_assoc]

theorem physical_sphere (k : v.Fits U δ) (j : ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ)) :
    range (Gross.sphereChart ((SI.light*Λ) • U) ρ) ⊆ protectedSI v W w Λ :=
  (Gross.sphere_range _ j.1).trans (frontier_subset_closure.trans (r.physical_ball h k j))

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
