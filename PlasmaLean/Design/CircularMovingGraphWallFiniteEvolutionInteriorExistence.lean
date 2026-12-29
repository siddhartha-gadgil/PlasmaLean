/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyExistence
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDLaunch

/-! # Local compressive ideal pulses and motion of an axis particle -/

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

namespace Interior

theorem MHD.solver : MHD.Solver :=
  fun a c k => Hyperbolic.solve a c k

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {ρ γ ε : ℝ} {x : Space}

include u

/-- At every interior point we may launch a compact motion with nonzero
velocity and divergence. Its kinetic cost can be as small as desired. -/
theorem exists_motion (gas : MHD.Gas μ p ρ γ) (hx : x ∈ core v.R v.z) (pe : 0 < ε) :
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ core v.R v.z ∧ V x ≠ 0 ∧ fieldDiv V x ≠ 0 ∧
      cost (core v.R v.z) μ ρ V < ε ∧ MovingPulse v H W μ p q ρ γ x ε V :=
  from_solver u MHD.solver gas hx pe

theorem axis_motion (pm : 0 < μ) (pp : 0 < p) (pr : 0 < ρ) (pg : 1 < γ)
    (pe : 0 < ε) :
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ core v.R v.z ∧ V (circle 0) ≠ 0 ∧ fieldDiv V (circle 0) ≠ 0 ∧
      cost (core v.R v.z) μ ρ V < ε ∧ MovingPulse v H W μ p q ρ γ (circle 0) ε V :=
  exists_motion u ⟨pm,pp,pr,pg⟩ u.pressure.2.1 pe

end Interior
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
