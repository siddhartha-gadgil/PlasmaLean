/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelVacuum

/-! # Dropping neutron and thermal-helium scattering at infinite tritium exposure -/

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

variable (r : Physical d L hi α K)
include r in
theorem source_limit (h : b.Q ≤ L) :
    Tendsto (source r) atTop (𝓝 (finalSource r)) := by
  obtain ⟨B,_,v⟩ := source_decay r h
  have w := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (Exposure.gap_pos L)))
  have z : Tendsto (fun s => B*Real.exp (-Exposure.gap L*s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero] using w.const_mul B
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [eventually_ge_atTop 0] with s j
  exact v _ j

theorem kernels (h : b.Q ≤ L) {a₁ a₂ : Spectrum}
    (k : ∀ i : Fin 6, i ≠ 3 → i ≠ 5 →
      a₁.k i = a₂.k i ∧ (i ∈ a₁.lost ↔ i ∈ a₂.lost))
    (a : Spectrum) (s : ℝ) (v : 0 ≤ t) :
    a₁.kernel (chargeUnit ε) L s (orbitDrive r a t) =
      a₂.kernel (chargeUnit ε) L s (orbitDrive r a t) := by
  let F := fun (a : Spectrum) => a.kernel (chargeUnit ε) L s
  have y (u : ℝ) (p : 0 ≤ u) : F a₁ (source r u) = F a₂ (source r u) := by
    unfold F
    rw [Spectrum.kernel,Spectrum.kernel,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      (a₁.mask s).read,(a₂.mask s).read]
    apply read_none (orbit_ash r h p) (a₁.mask s) (a₂.mask s)
    intro z l i _
    simp only [Spectrum.multiplier,(k z.1 l i).1,(k z.1 l i).2]
  unfold orbitDrive
  split
  · have z := source_limit r h
    exact tendsto_nhds_unique_of_eventuallyEq
      ((F a₁).continuous.continuousAt.tendsto.comp z)
      ((F a₂).continuous.continuousAt.tendsto.comp z)
      ((eventually_ge_atTop 0).mono y)
  exact y _ (mul_nonneg (a.pos _) v)
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
