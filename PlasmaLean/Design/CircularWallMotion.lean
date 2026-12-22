/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSurfaceMeasure
public import PlasmaLean.Design.CircularWallSlabLimit

/-! # Integration of the moving pressure difference over a period cell -/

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

structure Motion (i : CurvedFace) where
  t : ℝ
  b : i.Balanced t
  a : Plane → ℝ → ℝ
  h : Plane → ℝ → ℝ
  f : Label
  cf : Continuous f
  point : ∀ᵐ z ∂cellMeasure, a z 0 = 1 ∧ (∀ᶠ r in 𝓝 (0:ℝ), ContinuousAt (a z) r) ∧
    h z 0 = 0 ∧ HasDerivAt (h z) (f z) 0
  meas : ∀ᶠ s in 𝓝[≠] (0:ℝ), AEStronglyMeasurable
    (fun z => 2 * i.slab t a h s z / s^2) cellMeasure
  bound : Label
  dom : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂cellMeasure, ‖2 * i.slab t a h s z / s^2‖ ≤ bound z
  ib : Integrable bound cellMeasure

namespace Motion
variable {i : CurvedFace} (m : i.Motion)

def displacement (z : Plane) : ℂ := m.f z

def work (s : ℝ) := ((2*π)⁻¹)^2 * (∫ z, 2 * i.slab m.t m.a m.h s z ∂cellMeasure)

theorem limit : Tendsto (fun s => m.work s / s^2) (𝓝[≠] 0)
    (𝓝 (i.term m.displacement)) := by
  have lim : ∀ᵐ z ∂cellMeasure, Tendsto (fun s => 2 * i.slab m.t m.a m.h s z / s^2)
      (𝓝[≠] 0) (𝓝 (i.area z * i.jump z * (m.f z)^2)) := by
    filter_upwards [m.point] with z p
    exact i.slab_limit m.b p.1 p.2.1 p.2.2.1 p.2.2.2
  unfold displacement work
  rw [i.term_eq m.cf]
  simpa only [integral_div,← mul_div_assoc] using
    (tendsto_integral_filter_of_dominated_convergence m.bound m.meas m.dom m.ib lim).const_mul
      (((2*π)⁻¹)^2)

end Motion
end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
