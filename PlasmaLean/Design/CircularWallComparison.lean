/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRegion
public import PlasmaLean.Design.CircularWallSweepWork

/-! # Three-region comparison with the original energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

structure ThreeRegions (γ : ℝ) where
  core : RegionStep γ
  shell : RegionStep γ
  vacuum : RegionStep γ
  zero : vacuum.p = 0

namespace ThreeRegions
variable {γ : ℝ} (u : ThreeRegions γ)

def energy (L μ : ℝ) := ((2*π)⁻¹)^2 *
  (u.core.energy μ + u.shell.energy μ + u.vacuum.energy μ) / L^2

def bulk (L μ : ℝ) := ((2*π)⁻¹)^2 *
  (u.core.bulk μ + u.shell.bulk μ + u.vacuum.bulk μ) / L^2

variable {i o : CurvedFace} (m : i.Motion) (n : o.Motion)

structure Sweeps (L μ s : ℝ) : Prop where
  common : i.Y = o.X
  first : L^2*m.t = μ*(u.core.p-u.shell.p)
  second : L^2*n.t = μ*(u.shell.p-u.vacuum.p)
  a : m.SweepIntegrable (totalPressure L μ u.core.p i.X) s
  b : m.SweepIntegrable (totalPressure L μ u.shell.p i.Y) s
  c : n.SweepIntegrable (totalPressure L μ u.shell.p o.X) s
  d : n.SweepIntegrable (totalPressure L μ u.vacuum.p o.Y) s
  inside : u.core.pressureChange μ = 2*m.swept (totalPressure L μ u.core.p i.X) s
  middle : u.shell.pressureChange μ =
    2*(n.swept (totalPressure L μ u.shell.p o.X) s - m.swept (totalPressure L μ u.shell.p i.Y) s)
  outside : u.vacuum.pressureChange μ = -2*n.swept (totalPressure L μ u.vacuum.p o.Y) s

theorem comparison {L μ s : ℝ} (pl : 0 < L) (h : u.Sweeps m n L μ s) :
    u.energy L μ = u.bulk L μ + m.work s + n.work s := by
  have x := m.sweep_work h.first h.a h.b
  have y := n.sweep_work h.second h.c h.d
  unfold energy bulk
  rw [u.core.subtract,u.shell.subtract,u.vacuum.subtract,h.inside,h.middle,h.outside]
  rw [div_add' _ _ _ (pow_ne_zero 2 pl.ne'),div_add' _ _ _ (pow_ne_zero 2 pl.ne'),
    div_left_inj₀ (pow_ne_zero 2 pl.ne')]
  linear_combination x + y

end ThreeRegions

end Persist

end PlasmaLean.Circular.Construction.Flow
