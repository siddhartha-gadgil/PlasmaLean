/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPredictionMeasured

/-! # The endpoints at infinite tritium exposure -/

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

/-- For a stationary limiting drive and purely vanishing or infinite
exposures, only the surviving source currents enter. -/
theorem omit_current (a : Spectrum) (k : ∀ i, a.k i = 0) (q L : ℝ) (U : PhaseHilbert) :
    term a q L (fun _ => U) =
      -(1/2:ℝ) • Exposure.read q L (fun z =>
        if z.1 ∈ a.lost ∨ ‖z.2‖ = 0 then 0 else 1) U := by
  have c (s : ℝ) :
      a.kernel q L s U = Exposure.read q L
        (fun z => if z.1 ∈ a.lost ∨ ‖z.2‖ = 0 then 0 else 1) U := by
    rw [Spectrum.kernel,ContinuousLinearMap.comp_apply,(a.mask s).read]
    congr 2
    funext z
    simp [Spectrum.multiplier,k]
  have z (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      a.applyTo q L (fun _ => U) s = s • Exposure.read q L
        (fun z => if z.1 ∈ a.lost ∨ ‖z.2‖ = 0 then 0 else 1) U := by
    rw [Spectrum.applyTo]
    simp only [c,setIntegral_const,Real.volume_real_Ioc_of_le hs.1.le,sub_zero]
  rw [term,setIntegral_congr_fun measurableSet_Ioc z,integral_smul_const,
    ← intervalIntegral.integral_of_le zero_le_one,integral_id,neg_smul]
  norm_num
end Spectral

open Onset.Exposure

/-- At infinite tritium exposure the source is evaluated at the
angular average in slot one. Its current is discarded. Slot four
is discarded too if its own exposure is infinite. -/
theorem tritium_saturated (r : Physical d L hi α K) (u : ℝ≥0∞) (k : u = 0 ∨ u = ⊤) :
    extended r ⊤ u = -(1/2:ℝ) • Exposure.read (chargeUnit ε) L
      (fun z => if (z.1 = 1 ∨ z.1 = 4 ∧ u = ⊤) ∨ ‖z.2‖ = 0 then 0 else 1)
      (Spectral.finalSource r) := by
  have l : (1:Fin 6) ∈ (exposurePair ⊤ u).lost := by simp [exposurePair,exposures]
  have g (i : Fin 6) : (exposurePair ⊤ u).k i = 0 := by
    rcases k with rfl|rfl <;> by_cases h : i = 1 <;> by_cases j : i = 4 <;>
      simp [exposurePair,exposures,h,j]
  have eq : Spectral.orbitDrive r (exposurePair ⊤ u) = fun _ => Spectral.finalSource r := by
    funext t
    rw [Spectral.orbitDrive,ite_eq_left l]
  rw [extended,Spectral.responseAt,eq,Spectral.omit_current _ g]
  congr 2
  funext z
  by_cases h : z.1 = 1 <;> by_cases j : z.1 = 4 <;>
    simp [exposurePair,exposures,h,j]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
