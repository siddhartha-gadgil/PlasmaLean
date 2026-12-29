/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyMarked

/-! # The kinetic floor and ceiling for every nonzero radial rate -/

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

open Material WallVacuum Interior
namespace Homology

open Drift

open Stress Hyperbolic

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}

theorem energy_bounds (pr : 0 < ρ) (ps : 0 < σ) (pt : 0 < T)
    (d : Cut φ (core w.v.R w.v.z) (core w.v.S w.v.w))
    (h : ∀ t ∈ Icc 0 T, Slice φ k P t) (n : k ≠ 0)
    (r : RestBound (core w.v.R w.v.z) (core w.v.S w.v.w) w.v.F w.v.G P (Icc 0 T) η) :
    0 < cost w ρ k ∧ ∀ t ∈ Icc 0 T,
      Evolution.motionEnergy w.v pulsePermeability ρ σ (paths P) t ∈
        Icc (cost w ρ k) (fixedMass w ρ σ * η^2) := by
  have j := left_mem_Icc.mpr pt.le
  have m := pulsePermeability_pos
  constructor
  · rw [← core_cost w pt d h j]
    apply kinetic_pos (h 0 j).regular w.v.dom.ci w.v.dom.oi m pr w.wall.pressure.2.1
    rw [core_speed pt d h j w.wall.pressure.2.1]
    intro e
    have y := congrArg (fun x : Space => x 0) e
    simp [circle,coordVec,n] at y
  intro t ht
  have z := (h t ht).regular
  constructor
  · exact (core_cost w pt d h ht).symm.trans_le
      (le_add_of_nonneg_right (kinetic_nonneg P _ m.le ps.le t))
  rw [fixedMass,add_mul]
  exact add_le_add (kinetic_cap z w.v.dom.ci m pr (r.speed t ht))
    (kinetic_cap z (middle_side w.wall).cp m ps (r.speed t ht))

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
