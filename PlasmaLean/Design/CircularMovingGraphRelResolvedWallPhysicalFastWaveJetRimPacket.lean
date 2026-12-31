/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimSeed

/-! # An anisotropic correction to the normal stress -/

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

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
variable (a : Spectrum) (d : Loaded b W S w Λ)
def packetRow (s t : ℝ) (e : Space) :=
  Velocity.moment (seedAt a d s) (a.label t e)

theorem packet_smooth (h : 0 ≤ s) (t : ℝ) (e : Space) :
    ContDiff ℝ 1 (packetRow a d s t e) :=
  Tritium.moment_regular (seed_test a d h) (a.label_cont t e)

theorem packet_bound (h : 0 ≤ s) (t : ℝ) (n : ‖e‖ = 1) (z : Space) :
    1000000 * ‖packetRow a d s t e z‖ ≤ 6 * total d z := by
  have i := seed_test a d h
  have j : Integrable (fun p => seedAt a d s (z,p) • a.label t e p) Species.μ := by
    have c : Continuous (fun p => seedAt a d s (z,p)) :=
      i.continuous.comp (continuous_const.prodMk continuous_id)
    have k : IsCompact (Prod.snd '' tsupport (seedAt a d s)) :=
      i.compact.isCompact.image continuous_snd
    refine (c.smul (a.label_cont t e)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro k ?_)
    intro p m
    have w : (z,p) ∉ tsupport (seedAt a d s) := fun k => m ⟨_,k,rfl⟩
    change seedAt a d s (z,p) • a.label t e p = 0
    rw [image_eq_zero_of_notMem_tsupport w,zero_smul]
  rw [packetRow,Velocity.moment,integral_prod _ j,integral_count,
    Finset.sum_eq_single_of_mem (1:Fin 6) (Finset.mem_univ 1)]
  · refine le_trans ?_ (speed_limit a d h z)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine norm_integral_le_of_norm_le (speed_integrable i z) ?_
    filter_upwards with p
    have b := (seed_cap a d h (z,1,p)).1
    rw [norm_smul,Real.norm_of_nonneg b]
    exact mul_le_mul_of_nonneg_left (a.label_bound t n p) b
  intro j _ m
  simp [label,Tritium.tag,unitRate,m]

def correction (s t : ℝ) (e : Space) : Space → Space :=
  packetRow a d s t e - packetRow Spectrum.base d 0 0 e

theorem correction_smooth (h : 0 ≤ s) (t : ℝ) (e : Space) :
    ContDiff ℝ 1 (correction a d s t e) :=
  (packet_smooth a d h t e).sub (packet_smooth Spectrum.base d le_rfl 0 e)

theorem correction_bound (h : 0 ≤ s) (t : ℝ) (n : ‖e‖ = 1) (z : Space) :
    ‖correction a d s t e z‖ ≤ 0.000012 * total d z := by
  rw [correction,Pi.sub_apply]
  refine (norm_sub_le ..).trans ?_
  linarith only [packet_bound a d h t n z,packet_bound Spectrum.base d le_rfl 0 n z]

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
