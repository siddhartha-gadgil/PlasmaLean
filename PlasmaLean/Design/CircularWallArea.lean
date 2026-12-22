/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBend

/-! # The area factor on an immersed face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open scoped RealInnerProductSpace

def faceJac (K : Map3) (z : Plane) : ℝ :=
  let A := fderiv ℝ K z (1,0)
  let B := fderiv ℝ K z (0,1)
  Real.sqrt (⟪A,A⟫ * ⟪B,B⟫ - ⟪A,B⟫^2)

theorem jac_positive (f : ClockFace) (z : Plane) : 0 < faceJac f.toTestFace.map z :=
  Real.sqrt_pos.mpr (surface_gram_pos (f.emb.immersion z))

theorem jac_cont (f : ClockFace) : Continuous (faceJac f.toTestFace.map) := by
  have d : Continuous (fderiv ℝ f.toTestFace.map) := f.ak.fderiv.continuous
  have a := d.clm_apply (continuous_const (y := ((1,0) : Plane)))
  have b := d.clm_apply (continuous_const (y := ((0,1) : Plane)))
  exact (((a.inner a).mul (b.inner b)).sub ((a.inner b).pow 2)).sqrt

theorem jac_per {K : Map3} {d : Plane} (e : ∀ q, K (q+d) = K q) (q : Plane) :
    faceJac K (q+d) = faceJac K q := by
  have eq : fderiv ℝ K (q+d) = fderiv ℝ K q := by
    rw [← fderiv_comp_add_right,funext e]
  unfold faceJac
  rw [eq]

end Persist

end PlasmaLean.Circular.Construction.Flow
