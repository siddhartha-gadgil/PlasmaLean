/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedYoung

/-! # Combined angular cost at a pair of phase points -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Absorption

variable {W G ν r δ L : ℝ}

/-- One rotation generator after integration by parts in the angular
error, the difference of rates, and the electric floor. -/
def axisCost (W G ν r δ d X Y Z E : ℝ) :=
  -(W * ν * curvature r d * X^2) -
    δ * ((G * n r d + W * curvature r d * X) * Y) -
    Z * (G * n r d + W * curvature r d * X) -
    (G * m r d + W * dm r d * X) * E / r^2

def remainder (r ν L E Y Z : ℝ) :=
  (14^2 + 1) * (ν/r * Y^2) +
    (E^2/(r^3*ν) + (14*L)^2*(r^3*ν) + L*|E|) +
    (r/ν*Z^2 + L*r^2*|Z|)

theorem axis_bound (h : 0 < r) (p : 0 < ν) (a : 0 ≤ W) (l : 0 ≤ L)
    (k : |G| ≤ W*L*r^2) (b : |δ| ≤ 14*ν/r) (d X Y Z E : ℝ) :
    axisCost W G ν r δ d X Y Z E ≤ W * remainder r ν L E Y Z := by
  have u := absorb h d p b X Y E
  have e := error_hessian h p d X Z
  have t := neg_le_abs (δ * G * n r d * Y)
  have s := neg_le_abs (G * m r d * E / r^2)
  have j := neg_le_abs (Z * G * n r d)
  have g := (add_le_add (neg_le_abs _) (neg_le_abs _)).trans u
  have f := (neg_le_abs _).trans e
  unfold axisCost remainder
  linear_combination W * g + W * f + (t.trans (rate_weight h p d a l k b Y)) +
    (s.trans (floor_weight h d a l k E)) + (j.trans (error_weight h d a l k Z))

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
