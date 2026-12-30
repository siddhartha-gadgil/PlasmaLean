/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthSlice

/-! # Local hypotheses for charged production and electron reset balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallBirth
variable {a : Calibrated} {P : Parameters} {C L : ℝ} {u : Cell} {i : Fin 6}


variable {W D : Set Space} {s : SI.System W} {z : ℝ → Space → Cell}
    {T U : ℝ} {R : ℝ} {f : Species.Momentum → ℝ} {g : Space → ℝ}


def Inheritance (s : SI.System W) (K : ℝ) : Prop :=
  ∀ (i : Fin 4) (t : ℝ) (x : Space),
    sourceSlice (s.u i) t x univ ≤ ENNReal.ofReal K * SI.phase (s.u 2) t x univ

def Balance (s : SI.System W) : Prop :=
  ∀ (t : ℝ) (x : Space),
    (∫⁻ p, ENNReal.ofReal ((s.u 2).S t x p) ∂PhaseMoment.cap (s.u 2).R) =
      ∫⁻ p, ENNReal.ofReal (-(s.u 2).S t x p) ∂PhaseMoment.cap (s.u 2).R

theorem inheritance (h : Spatial.Thermal s a P z) (m : Operation.Cells P C L z) :
    Inheritance s (bound P) := by
  intro i t x
  let g := m.packed t (SI.light⁻¹ • x)
  have n : i.castSucc.castSucc ≠ 5 := by fin_cases i <;> decide
  have j := production a g _ n
  rw [sourceSlice,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    integral_slice (h.source i t x) (source_integrable a g _)]
  apply le_trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left j (by positivity : (0:ℝ) ≤ 10^20)))
  rw [mul_left_comm,ENNReal.ofReal_mul (bound_pos P).le]
  apply mul_le_mul_right
  change ENNReal.ofReal (10^20*rawCount (z t (SI.light⁻¹ • x)) (2:Fin 4).castSucc.castSucc) ≤ _
  rw [← Operation.number h,SI.phase_number,Measure.real]
  exact ENNReal.ofReal_toReal_le

theorem balance (h : Spatial.Thermal s a P z) (m : Operation.Cells P C L z) :
    Balance s := by
  intro t x
  let g := m.packed t (SI.light⁻¹ • x)
  exact balanced_slice (h.source 2 t x) (source_integrable a g _) (Operation.counts a g).2.2.1

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
