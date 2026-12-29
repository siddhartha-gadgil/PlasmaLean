/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleSolution

/-! # The total kinetic functional acquires exactly the volume factor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Scale

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F}
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {L : ℝ} (pl : 0 < L) {R : ℝ → Space ≃ₜ Space} {Φ : Space ≃ₜ Space}
    {X Z V B : Space → Space} {m : Paths}

def motionEnergy (L : ℝ) (v : TraceVacuum l j A M G F) (μ ρ σ : ℝ) (m : Paths) (t : ℝ) :=
  kinetic (Dilation.back L ⁻¹' core v.R v.z) m.inner μ ρ t +
  kinetic (Dilation.back L ⁻¹' (core v.S v.w \ core v.R v.z)) m.shell μ σ t

theorem kinetic_eq (md : MeasurableSet D) (R : ℝ → Space ≃ₜ Space) (μ ρ t : ℝ) :
    kinetic (Dilation.back L ⁻¹' D) (path pl R) μ ρ t =
      L^3 * kinetic D R μ ρ (L⁻¹*t) := by
  simp_rw [kinetic,velocity_eq]
  exact Dilation.pull_volume pl md (fun y => μ*ρ*‖Material.velocity R (L⁻¹*t) y‖^2)

theorem energy_eq (v : TraceVacuum l j A M G F) (m : Paths) (μ ρ σ t : ℝ) :
    motionEnergy L v μ ρ σ (paths pl m) t =
      L^3 * Evolution.motionEnergy v μ ρ σ m (L⁻¹*t) := by
  have e := v.dom.oi.measurableSet
  simp only [motionEnergy,paths,Evolution.motionEnergy,kinetic_eq pl e,
    kinetic_eq pl (v.dom.oo.measurableSet.diff e),mul_add]

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
