/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxStreaming

/-! # Linear growth of the streaming test in the Maxwell field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {D G : ℝ}

def price (e G : ℝ) (i : Fin 6) := ‖charges e i‖ * (‖readE‖ + ‖readB‖ + G)

theorem price_nonneg (e : ℝ) (i : Fin 6) (pg : 0 ≤ G) :
    0 ≤ price e G i := by unfold price; positivity

theorem accel_le (e : ℝ) (i : Fin 6) (p : Space) {X : Values} (g : ‖X.2‖ ≤ G) :
    ‖accel e i p X‖ ≤ price e G i * (1+‖X.1‖) := by
  have pg := (norm_nonneg _).trans g
  rw [accel,norm_smul,price,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add (readE.le_opNorm _)
    ((norm_cross_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (V_bound (masses_pos i) p)).trans ((norm_add_le _ _).trans
        (add_le_add (readB.le_opNorm _) g))))).trans ?_)
  linarith only [norm_nonneg readE,norm_nonneg readB,mul_nonneg pg (norm_nonneg X.1)]

theorem term_bound (q : Probe a B) (k : Probe h D) (pb : 0 ≤ B) (pd : 0 ≤ D)
    (e : ℝ) (i : Fin 6) (x p : Space) {X : Values} (g : ‖X.2‖ ≤ G) :
    ‖term e i a h x X p‖ ≤ B * D * (price e G i + 1) * (1+‖X.1‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have s : ‖fderiv ℝ h p (accel e i p X)‖ ≤ D * (price e G i * (1+‖X.1‖)) :=
    ((fderiv ℝ h p).le_opNorm _).trans
      (mul_le_mul (k.slope p) (accel_le e i p g) (norm_nonneg _) pd)
  have t : ‖fderiv ℝ a x (V (masses i) p)‖ ≤ B :=
    ((fderiv ℝ a x).le_opNorm _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (V_bound (masses_pos i) p)).trans (q.slope _))
  refine (add_le_add (mul_le_mul (q.value x) s (norm_nonneg _) pb)
    (mul_le_mul (k.value p) t (norm_nonneg _) pd)).trans ?_
  linarith only [mul_nonneg (mul_nonneg pb pd) (norm_nonneg X.1)]

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
