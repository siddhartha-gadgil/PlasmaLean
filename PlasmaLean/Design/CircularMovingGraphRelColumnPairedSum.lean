/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedRemainder
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedFloorEnergy

/-! # Summing the three angular inequalities -/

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

def electricPart (R : Y → ℝ) (E : ℝ → Space) (x : Y × Y) (j : Fin 3) :=
  ⟪E x.1.1,axisVelocity j x.1.2⟫ / (2 * R x.1)

def joint (η : ℝ) (W : Y × Y → ℝ) (R ν U : Y → ℝ) (E : ℝ → Space)
    (C : Fin 3 → Y → ℝ) (x : Y × Y) :=
  pairedCost η W R ν U x - spinCost η W R U C x - 1/2 * floorFlux η W R U E x

variable {W : Y × Y → ℝ} {R ν U : Y → ℝ} {E : ℝ → Space}
    {C : Fin 3 → Y → ℝ} {η L α P B : ℝ} {x : Y × Y}

theorem joint_eq (η : ℝ) (W : Y × Y → ℝ) (R ν U : Y → ℝ) (E : ℝ → Space)
    (C : Fin 3 → Y → ℝ) (x : Y × Y) (h : 0 < R x.1) :
    joint η W R ν U E C x = ν x.1 * phi (R x.1) (increment η U x) * pairedAngular W x +
      ∑ j, axisCost (W x) (pairedRotation j W x) (ν x.1) (R x.1)
        ((ν x.2-ν x.1)/η) (increment η U x) (pairedRotation j (increment η U) x)
        (rotation j U x.2) (increment η (C j) x) (electricPart R E x j) := by
  simp only [joint,pairedCost,spinCost,floorFlux,Finset.mul_sum,sub_eq_add_neg,
    ← Finset.sum_neg_distrib,add_assoc,← Finset.sum_add_distrib]
  rw [add_right_inj]
  apply Finset.sum_congr rfl
  intro j _
  rw [axisCost,electricPart]
  field_simp
  ring

theorem electric_bound (h : R x.1 = ‖x.1.2‖) (p : 0 < R x.1)
    (b : ‖E x.1.1‖ ≤ B) (j : Fin 3) : |electricPart R E x j| ≤ B := by
  rw [electricPart,abs_div,abs_of_pos (by positivity : 0 < 2 * R x.1),
    div_le_iff₀ (by positivity)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul b
    ((axisVelocity_le _ _).trans (by linarith)) (norm_nonneg _) ((norm_nonneg _).trans b))

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
