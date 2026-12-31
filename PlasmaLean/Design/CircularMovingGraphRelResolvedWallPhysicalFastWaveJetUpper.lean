/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetTiming
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearPrice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceWindow

/-! # Necessary upper time for an electric quartic signal -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)

theorem gap_bound (r : Physical d L hi α K) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10),
      ‖-r.evolution.J s - -entry d‖ ≤ linearBound b w Λ L := by
  filter_upwards [current_cap r] with s n
  refine (norm_sub_le _ _).trans (add_le_add n ?_)
  rw [norm_neg,Lp.norm_def]
  exact (congrArg ENNReal.toReal (eLpNorm_congr_ae (entry_ae d) (p:=2))).le

theorem field_linear (r : Physical d L hi α K) (ht : t ∈ Icc (0:ℝ) 10) :
    let U := field v d.width d.length
    ‖forced U (fun s => -r.evolution.J s) t - U‖ ≤ linearBound b w Λ L * t := by
  have i := r.evolution.whole.timeInt
  have a := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (t:=t) (g:=fun s => -r.evolution.J s) (j:=fun _ => -entry d)
    i.neg.intervalIntegrable intervalIntegrable_const
  rw [hold d ht.1,sub_self] at a
  dsimp only
  rw [a]
  exact forced_bound (gap_bound r) ht

theorem launch_magnetic (d : Loaded b W S w Λ) :
    Onset.project (field v d.width d.length) = 0 := by
  apply Lp.ext
  filter_upwards [Onset.select.coeFn_compLpL (field v d.width d.length),
    field_ae v d.width d.length,Lp.coeFn_zero Fiber 2 volume] with x i j l
  rw [Onset.project,i,j,l,Onset.select,ContinuousLinearMap.comp_apply,read_electric,
    map_zero,Pi.zero_apply]

/-- Uniform in the angular strengths at a common launch. In particular
a growing quartic coefficient cannot persist on a uniform time window. -/
theorem electric_linear (r : Physical d L hi α K) (ht : t ∈ Icc (0:ℝ) 10) :
    totalJoules r t ≤ linearPrice b w Λ L * t^2 := by
  let U := field v d.width d.length
  let A := forced U (fun s => -r.evolution.J s) t
  have m : ‖Onset.project A‖ ≤ ‖Onset.project‖ * (linearBound b w Λ L * t) := by
    have h : ‖Onset.project (A-U)‖ ≤ ‖Onset.project‖ * (linearBound b w Λ L * t) :=
      (Onset.project.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (field_linear r ht) (norm_nonneg _))
    rwa [map_sub,show Onset.project U = 0 from launch_magnetic d,sub_zero] at h
  rw [totalJoules_eq r ht]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) m 2)
    (by norm_num [pressureUnit,Fusion.keV,SI.light] :
      0 ≤ pressureUnit * SI.light^3 / 2)).trans_eq ?_
  unfold linearPrice
  ring

theorem polarized_le (r : Physical d L hi α K) (m : MeasurableSet D) (n : ‖e‖ = 1)
    (p : t ∈ Icc (0:ℝ) 10) : polarized r D e t ≤ totalJoules r t := by
  rw [polarized_eq D e r m p,totalJoules_eq r p]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (Onset.probe_bound D e n _) _) Onset.unit_pos.le

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
