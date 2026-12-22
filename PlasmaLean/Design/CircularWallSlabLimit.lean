/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPressureDerivative
public import PlasmaLean.Design.CircularWallSlab

/-! # Second-order energy of a moving normal segment -/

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

def slab (t : ℝ) (a h : Plane → ℝ → ℝ) (s : ℝ) (z : Plane) :=
  i.area z * (∫ r in (0:ℝ)..h z s, i.difference t z r * a z r)

def Balanced (t : ℝ) :=
  ∃ A B : Set Space, VacuumField A i.X ∧ VacuumField B i.Y ∧
    ∀ z, i.toTestFace.map z ∈ A ∧ i.toTestFace.map z ∈ B ∧
      ‖i.Y (i.toTestFace.map z)‖^2 - ‖i.X (i.toTestFace.map z)‖^2 = 2*t

theorem slab_limit {t : ℝ} (b : i.Balanced t) {a h : Plane → ℝ → ℝ} {f : ℝ} {z : Plane}
    (za : a z 0 = 1) (ca : ∀ᶠ r in 𝓝 (0:ℝ), ContinuousAt (a z) r)
    (zh : h z 0 = 0) (dh : HasDerivAt (h z) f 0) :
    Tendsto (fun s => 2 * i.slab t a h s z / s^2) (𝓝[≠] 0)
      (𝓝 (i.area z * i.jump z * f^2)) := by
  obtain ⟨A,B,vx,vy,hb⟩ := b
  obtain ⟨hx,hy,bal⟩ := hb z
  obtain ⟨df,cf⟩ := i.pressure_derivative vx vy hx hy t
  have zero : i.difference t z 0 = 0 := by
    simp only [difference,ray,zero_smul,add_zero]
    linarith
  have lim := (normal_slab_local df zero za dh zh cf ca).const_mul (2*i.area z)
  rw [show 2*i.area z * (i.jump z * f^2 / 2) = i.area z * i.jump z * f^2 by ring] at lim
  simpa only [slab,← mul_div_assoc,← mul_assoc] using lim

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
