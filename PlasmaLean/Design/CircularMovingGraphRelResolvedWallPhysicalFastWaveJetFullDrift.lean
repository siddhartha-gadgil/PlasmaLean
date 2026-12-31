/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullInput

/-! # The release Lorentz drift commutes with every radial angular multiplier -/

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

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
open Exposure (line line_derivative factor_derivative orthogonal)

theorem mask_derivative (A : Fin 6 → ℝ≥0∞) (k : Mode) (z : Species.Phase)
    (e : ℝ) (H : Space → Space) (h : z.2.2 ≠ 0) :
    HasDerivAt (fun t => attenuate A k (Exposure.line z (Angular.drift e 0 H z) t).2) 0 0 := by
  by_cases w : k = .scalar
  · simpa only [attenuate,ite_eq_left w] using hasDerivAt_const (0:ℝ) (1:ℝ)
  let D := (Angular.drift e 0 H z).2
  have o : ∀ᶠ t : ℝ in 𝓝 0, z.2.2+t • D ≠ 0 :=
    (continuous_const.add (continuous_id'.smul continuous_const)).continuousAt.eventually
      (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds (by simpa using h))
  let g := level k*(A z.2.1).toReal/6
  by_cases v : A z.2.1 = ⊤
  · refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [o] with t l
    simp [attenuate,decay,Exposure.line,v,w]
  refine (factor_derivative h (orthogonal z e H) g).congr_of_eventuallyEq ?_
  filter_upwards [o] with t l
  change attenuate A k (z.2.1,z.2.2+t • D) = _
  simp only [attenuate,ite_eq_right w,ite_eq_right l,decay,ite_eq_right v]
  congr 1
  unfold g D
  ring

theorem stream (d : Loaded b W S w Λ) (A : Fin 6 → ℝ≥0∞) (z : Species.Phase)
    (h : z.2.2 ≠ 0) :
    transport d (state d A) z = ∑ k, attenuate A k z.2 * transport d (modal d k) z := by
  let D := Angular.drift (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) z
  have i (k : Mode) : HasDerivAt (fun t =>
      attenuate A k (Exposure.line z D t).2 * modal d k (Exposure.line z D t))
      (attenuate A k z.2 * transport d (modal d k) z) 0 := by
    have a := (mask_derivative A k z (chargeUnit ε) (LaunchStress.magnetic v w Λ) h).mul
      (line_derivative z D (modal_test d k))
    simp only [Pi.mul_def,zero_mul,zero_add] at a
    rw [show Exposure.line z (Angular.drift (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) z) 0 = z
      by simp [Exposure.line] ] at a
    exact a
  exact (line_derivative z D (state_test d A)).unique
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => i k))

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
