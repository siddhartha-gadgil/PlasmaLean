/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPolynomialCoercivity

/-! # Two independent angular drift loads on a displaced interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Load

variable {h w : Label}

theorem test_sub (ch : ContDiff ℝ 1 h) (cw : Continuous w) (a b : Plane) :
    angularTest h w (a-b) = angularTest h w a - angularTest h w b := by
  have c (d : Plane) := cw.mul ((ch.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := d)))
  unfold angularTest
  erw [cell_eq (c _),cell_eq (c _),cell_eq (c _),
    ← integral_sub (cell_integrable (c _)) (cell_integrable (c _))]
  simp [map_sub,mul_sub]

theorem test_parts (ch : ContDiff ℝ 1 h) (ph : Periodic h)
    (cw : ContDiff ℝ 1 w) (pw : Periodic w) (d : Plane) (hd : d = (1,0) ∨ d = (0,1)) :
    angularTest h w d = -angularTest w h d := by
  have e (x : ℝ) : angularTest h w (x,1) = -angularTest w h (x,1) := by
    have a := SmoothBoundary.parts cw pw ch ph x
    rw [mul_comm (along x w)] at a
    exact a
  rcases hd with rfl|rfl
  · rw [show ((1,0) : Plane) = (1,1) - (0,1) by ext <;> simp,
      test_sub ch cw.continuous,test_sub cw ch.continuous,e,e]
    ring
  exact e 0

def functional (U : Plane → Plane) (h w : Label) :=
  SmoothBoundary.cell (fun q => h q * fderiv ℝ w q (U q))

def rest (i : CurvedFace) (r s : Label) (U V : Plane → Plane) : Label :=
  fun q => (fderiv ℝ r q (U q) + fderiv ℝ s q (V q)) / i.area q

theorem rest_cont (i : CurvedFace) {r s : Label} (cr : ContDiff ℝ 1 r)
    (cs : ContDiff ℝ 1 s) {U V : Plane → Plane} (cu : Continuous U) (cv : Continuous V) :
    Continuous (rest i r s U V) :=
  (((cr.continuous_fderiv one_ne_zero).clm_apply cu).add
    ((cs.continuous_fderiv one_ne_zero).clm_apply cv)).div (jac_cont i.toClockFace)
      fun q => (jac_positive i.toClockFace q).ne'

theorem load_identity (i : CurvedFace) {r s : Label} (cr : ContDiff ℝ 1 r)
    (cs : ContDiff ℝ 1 s) {U V : Plane → Plane} (cu : Continuous U) (cv : Continuous V)
    (ch : Continuous h) (cw : ContDiff ℝ 1 w) {d : Plane}
    (inv : ∀ q, r q • U q + s q • V q = d) :
    functional U h (r*w) + functional V h (s*w) =
      angularTest w h d + weightedRow i h (w * rest i r s U V) := by
  have a := ch.mul (((cr.mul cw).continuous_fderiv one_ne_zero).clm_apply cu)
  have b := ch.mul (((cs.mul cw).continuous_fderiv one_ne_zero).clm_apply cv)
  have c := ch.mul ((cw.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := d)))
  have e := ((jac_cont i.toClockFace).mul ch).mul (cw.continuous.mul (rest_cont i cr cs cu cv))
  erw [functional,functional,angularTest,weightedRow,cell_eq a,cell_eq b,cell_eq c,
    ← integral_add (cell_integrable a) (cell_integrable b),
    ← integral_add (cell_integrable c) (cell_integrable e)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.mul_apply]
  erw [fderiv_mul (cr.differentiable one_ne_zero q) (cw.differentiable one_ne_zero q),
    fderiv_mul (cs.differentiable one_ne_zero q) (cw.differentiable one_ne_zero q),← inv q]
  simp [rest]
  unfold CurvedFace.area
  have ne := (jac_positive i.toClockFace q).ne'
  field_simp
  ring

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow
