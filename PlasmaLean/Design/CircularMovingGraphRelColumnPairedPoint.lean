/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedSum

/-! # Pointwise bound after integration by parts in all angular terms -/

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

variable {W : Y × Y → ℝ} {R ν U : Y → ℝ} {E : ℝ → Space}
    {C : Fin 3 → Y → ℝ} {η L α P B : ℝ} {x : Y × Y}

def rotationEnergy (α : ℝ) (W : Y × Y → ℝ) (U : Y → ℝ) (x : Y × Y) :=
  W x * (α / ‖x.1.2‖^3) / ‖x.1.2‖ * ∑ j, rotation j U x.2 ^ 2

def spinResidual (η : ℝ) (W : Y × Y → ℝ) (C : Fin 3 → Y → ℝ) (x : Y × Y) :=
  W x * ∑ j, increment η (C j) x ^ 2

theorem point (h : R x.1 = ‖x.1.2‖) (a : 0 < α) (l : 0 ≤ L)
    (e : ‖E x.1.1‖ ≤ B) (k : ‖x.1.2‖ ≤ P) (w : 0 ≤ W x)
    (g : ∀ j, |pairedRotation j W x| ≤ W x*L*‖x.1.2‖^2)
    (p : 0 < η) (s : 2*η < ‖x.1.2‖) (d : |‖x.2.2‖ - ‖x.1.2‖| ≤ η)
    (v : ν x.1 = α/‖x.1.2‖^3) (v' : ν x.2 = α/‖x.2.2‖^3)
    (U : Y → ℝ) (C : Fin 3 → Y → ℝ) :
    joint η W R ν U E C x ≤ ν x.1 * phi (R x.1) (increment η U x) * pairedAngular W x +
      (197 * rotationEnergy α W U x + 3 * base α L B P * W x +
        error α L P * spinResidual η W C x) := by
  have pr : 0 < R x.1 := by rw [h]; linarith
  have b : |(ν x.2-ν x.1)/η| ≤ 14*ν x.1/R x.1 := by
    rw [h,v,v']
    exact rate_difference a.le p s d
  have q (j : Fin 3) :=
    cube_axis pr a (show ν x.1 = α/(R x.1)^3 by rw [h,v]) l
      (electric_bound h pr e j) (h.trans_le k) w
      (show |pairedRotation j W x| ≤ W x * L * (R x.1)^2 by rw [h]; exact g j) b
      (increment η U x) (pairedRotation j (increment η U) x)
      (rotation j U x.2) (increment η (C j) x)
  rw [joint_eq _ _ _ _ _ _ _ _ pr]
  apply add_le_add le_rfl
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => q j)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [h,v,rotationEnergy,spinResidual]
  norm_num
  exact le_of_eq (by ring)

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
