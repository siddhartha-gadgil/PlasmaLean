/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPressureBend

/-! # Pressure subtraction along the outward normal -/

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

namespace CurvedFace
variable (i : CurvedFace)

def ray (z : Plane) (r : ℝ) := i.toTestFace.map z + r • (-i.N z)

def difference (t : ℝ) (z : Plane) (r : ℝ) :=
  ‖i.Y (i.ray z r)‖^2/2 - ‖i.X (i.ray z r)‖^2/2 - t

theorem pressure_derivative {A B : Set Space} (vx : VacuumField A i.X) (vy : VacuumField B i.Y)
    {z : Plane} (hx : i.toTestFace.map z ∈ A) (hy : i.toTestFace.map z ∈ B) (t : ℝ) :
    HasDerivAt (i.difference t z) (i.jump z) 0 ∧
    ∀ᶠ r in 𝓝 (0:ℝ), ContinuousAt (i.difference t z) r := by
  have dx := pressure_bend i.ak i.frame.choose_spec.choose_spec.1 vx hx i.components.1 (i.normal z)
  have dy := pressure_bend i.ak i.frame.choose_spec.choose_spec.2.1 vy hy i.components.2 (i.normal z)
  constructor
  · unfold jump
    rw [← neg_sub_neg]
    exact (dy.sub dx).sub_const t
  have c : Continuous (i.ray z) := by unfold ray; fun_prop
  have eq : i.ray z 0 = i.toTestFace.map z := by simp [ray]
  filter_upwards [c.continuousAt.preimage_mem_nhds (vx.isOpen.mem_nhds (eq.symm ▸ hx)),
    c.continuousAt.preimage_mem_nhds (vy.isOpen.mem_nhds (eq.symm ▸ hy))] with r hr hs
  have cx := (vx.differentiableAt (x := i.ray z r) hr).continuousAt.comp c.continuousAt
  have cy := (vy.differentiableAt (x := i.ray z r) hs).continuousAt.comp c.continuousAt
  exact (((cy.norm.pow 2).div_const 2).sub ((cx.norm.pow 2).div_const 2)).sub continuousAt_const

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
