/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxAnnular

/-! # Controlling both tails by the full relativistic energy -/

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

open Rel.Average

def velocity (m : ℝ) (E p : Space) := ⟪V m p,E⟫

theorem velocity_bound {m : ℝ} (pm : 0 < m) (E p : Space) :
    |velocity m E p| ≤ ‖E‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (V_bound pm _))

variable {m η : ℝ}

def Covers (w : Window) (m η : ℝ) : Prop :=
  2*w.a ≤ η * m^2 ∧ 1/η ≤ w.R

theorem choose_window (pm : 0 < m) (p : 0 < η) : ∃ w, Covers w m η := by
  let a := η * m^2 / 2
  have u : 0 < a := by unfold a; positivity
  exact ⟨⟨a,2*a+1/η,u,lt_add_of_pos_right _ (by positivity)⟩,
    by change 2*a ≤ _; unfold a; linarith,
    le_add_of_nonneg_left (by positivity)⟩

theorem Covers.tail {w : Window} (c : Covers w m η) (pm : 0 < m) (p : 0 < η)
    (v : Space) (h : w.gate v ≠ 1) :
    ‖V m v‖ ≤ η * Collision.H m v := by
  have u := Collision.H_pos pm v
  by_cases l : 2*w.a ≤ ‖v‖
  · have j : w.R < ‖v‖ := lt_of_not_ge fun k => h (w.full l k)
    have f : ‖v‖ ≤ Collision.H m v := by
      unfold Collision.H
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    refine (V_bound pm v).trans ?_
    rw [mul_comm,← div_le_iff₀ p]
    exact c.2.trans (j.le.trans f)
  rw [V,norm_smul,Real.norm_of_nonneg (inv_pos.mpr u).le,inv_mul_le_iff₀ u]
  exact ((lt_of_not_ge l).le.trans c.1).trans ((mul_le_mul_of_nonneg_left
    (show m^2 ≤ Collision.H m v ^ 2 from by rw [Collision.H_sq]; nlinarith) p.le).trans_eq
    (by ring))

theorem Covers.approx {w : Window} (c : Covers w m η) (pm : 0 < m) (p : 0 < η)
    (E v : Space) :
    |velocity m E v - w.component 0 m E v| ≤ η * ‖E‖ * Collision.H m v := by
  rw [Window.component,Window.weight,pow_zero,mul_one,velocity,← one_sub_mul,abs_mul]
  by_cases f : w.gate v = 1
  · rw [f,sub_self,abs_zero,zero_mul]
    exact mul_nonneg (by positivity) (Collision.H_pos pm _).le
  have l : |1 - w.gate v| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (w.gate_bounds v).2)]
    exact sub_le_self _ (w.gate_bounds v).1
  exact (mul_le_of_le_one_left (abs_nonneg _) l).trans
    ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (c.tail pm p v f) (norm_nonneg E)).trans_eq (by ring)))

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
