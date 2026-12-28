/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockDuration

/-! # Vector probes with a quadratic correction for finite displacements -/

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
open scoped ContDiff ENNReal

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


/-- A spatial test of the vector current. The fixed constant is any
Lipschitz bound, so it can be added and scaled with the field. -/
structure Field where
  v : C(Space,Space)
  L : ℝ
  pos : 0 ≤ L
  lip : ∀ x y, ‖v x - v y‖ ≤ L * dist x y

def scale (a : ℝ) (f : Field) : Field where
  v := a • f.v
  L := |a| * f.L
  pos := mul_nonneg (abs_nonneg _) f.pos
  lip x y := by
    simp only [smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (f.lip x y) (abs_nonneg _)

def combine {ι : Type} (T : Finset ι) (f : ι → Field) : Field where
  v := ∑ i ∈ T, (f i).v
  L := ∑ i ∈ T, (f i).L
  pos := Finset.sum_nonneg fun i _ => (f i).pos
  lip x y := by
    rw [sum_apply,sum_apply,← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (f i).lip x y)

def work (f : Field) (x y : ℝ × Space) := ⟪f.v x.2,y.2-x.2⟫

def square (f : Field) (x y : ℝ × Space) := f.L * (SI.light*(y.1-x.1))^2

/-- This payment is bounded above by the sum of the corresponding
payments on two successive causal legs. -/
def cost (f : Field) (x y : ℝ × Space) := work f x y - square f x y

theorem square_pos (f : Field) (x y) : 0 ≤ square f x y :=
  mul_nonneg f.pos (sq_nonneg _)

theorem cost_self (f : Field) (x) : cost f x x = 0 := by
  simp [cost,work,square]

theorem cost_sum {ι : Type} (T : Finset ι) (f : ι → Field) (x y) :
    cost (combine T f) x y = ∑ i ∈ T, cost (f i) x y := by
  simp only [cost,combine,work,square,sum_apply,sum_inner,Finset.sum_mul,
    Finset.sum_sub_distrib]

theorem cost_scale (a : ℝ) (f : Field) (x y) :
    cost (scale a f) x y = a*work f x y - |a| * square f x y := by
  simp only [cost,scale,work,square,smul_apply,real_inner_smul_left,mul_assoc]

theorem work_split (f : Field) (h : Before x y) (z : ℝ × Space) :
    work f x z - work f x y - work f y z ≤ f.L * (SI.light*(y.1-x.1)) * dist y.2 z.2 := by
  unfold work
  rw [← inner_sub_right,sub_sub_sub_cancel_right,← inner_sub_left,dist_comm y.2,dist_eq_norm]
  apply (real_inner_le_norm _ _).trans
  exact mul_le_mul_of_nonneg_right
    ((f.lip _ _).trans (mul_le_mul_of_nonneg_left h f.pos)) (norm_nonneg _)

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
