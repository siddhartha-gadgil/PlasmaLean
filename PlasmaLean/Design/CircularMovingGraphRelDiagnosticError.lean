/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticProtected

/-! # Separate relative calibration errors for helium and neutron measurements -/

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
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

/-- The error is relative to the true number, hence at zero reading
this assumption rules out an additive background. -/
structure Relative (e x z : ℝ) : Prop where
  accuracy : e ∈ Ico 0 1
  error : |z - x| ≤ e*x

variable {e d F r X Y k t : ℝ}

theorem Relative.bounds (m : Relative e F X) : X ∈ Icc ((1-e)*F) ((1+e)*F) := by
  obtain ⟨h,g⟩ := abs_le.mp m.error
  constructor <;> linarith only [h,g]

theorem Relative.factors (m : Relative e F X) : 0 < 1-e ∧ 0 < 1+e :=
  ⟨sub_pos.mpr m.accuracy.2,add_pos_of_pos_of_nonneg one_pos m.accuracy.1⟩

theorem Relative.ratio (m : Relative e F X) (n : Relative d r Y) (f : 0 ≤ F) (p : 0 < r) :
    0 < Y ∧ X / Y ∈ Icc ((1-e)/(1+d) * (F/r)) ((1+e)/(1-d) * (F/r)) := by
  have y := mul_pos n.factors.1 p
  have h := y.trans_le n.bounds.1
  have x := (mul_nonneg m.factors.1.le f).trans m.bounds.1
  rw [← mul_div_mul_comm,← mul_div_mul_comm]
  exact ⟨h,div_le_div₀ x m.bounds.1 h n.bounds.2,
    div_le_div₀ (x.trans m.bounds.2) m.bounds.2 y n.bounds.1⟩

theorem Band.nonneg (h : Band k t F r) (p : 0 < k) (a : 0 ≤ t) : 0 ≤ F := by
  have z : 0 ≤ Rel.Diagnostic.span 3 (t/k) := by
    refine div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) (by norm_num)
    exact neg_nonpos.mpr (by positivity)
  exact (mul_nonneg (mul_nonneg p.le z) h.pos.le).trans ((le_div_iff₀ h.pos).mp h.bounds.1)

theorem Band.error (h : Band k t F r) (p : 0 < k) (a : 0 ≤ t)
    (m : Relative e F X) (n : Relative d r Y) :
    0 < Y ∧ X / Y ∈ Icc ((1-e)/(1+d) * (k * Rel.Diagnostic.span 3 (t/k)))
      ((1+e)/(1-d) * (k * Rel.Diagnostic.span 2.957 (t/k))) := by
  obtain ⟨u,v,w⟩ := m.ratio n (h.nonneg p a) h.pos
  exact ⟨u,(mul_le_mul_of_nonneg_left h.bounds.1
      (div_pos m.factors.1 n.factors.2).le).trans v,
    w.trans (mul_le_mul_of_nonneg_left h.bounds.2 (div_pos m.factors.2 n.factors.1).le)⟩

theorem Band.numeric_error (h : Band k t F r) (p : 0 < k) (a : k*2 ≤ t)
    (m : Relative e F X) (n : Relative d r Y) :
    0 < Y ∧ X / Y ∈ Ioo ((1-e)/(1+d) * (k*0.3325)) ((1+e)/(1-d) * (k*0.3382)) := by
  have b := h.numeric p a
  have g : 0 ≤ t := (mul_nonneg p.le (by norm_num : (0:ℝ) ≤ 2)).trans a
  obtain ⟨u,v,w⟩ := m.ratio n (h.nonneg p g) h.pos
  exact ⟨u,(mul_lt_mul_of_pos_left b.1 (div_pos m.factors.1 n.factors.2)).trans_le v,
    w.trans_lt (mul_lt_mul_of_pos_left b.2 (div_pos m.factors.2 n.factors.1))⟩

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
