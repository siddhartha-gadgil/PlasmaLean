/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyAccumulate

/-! # Equal laboratory-time partitions of an arbitrary observation interval -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

def meshWidth (v w : I) (n : ℕ) := (w.val - v.val) / ((n:ℝ)+1)

theorem width_nonnegative (e : v ≤ w) (n : ℕ) : 0 ≤ meshWidth v w n :=
  div_nonneg (sub_nonneg.mpr e) (by positivity)

def point (e : v ≤ w) (n j : ℕ) : I :=
  ⟨min w.val (v.val + (j:ℝ)*meshWidth v w n),le_min w.property.1
    (add_nonneg v.property.1 (mul_nonneg (Nat.cast_nonneg _) (width_nonnegative e _))),
    (min_le_left ..).trans w.property.2⟩

theorem point_lo (e : v ≤ w) (n j : ℕ) : v ≤ point e n j :=
  le_min (show v.val ≤ w.val from e) (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (width_nonnegative e _)))

theorem point_hi (e : v ≤ w) (n j : ℕ) : point e n j ≤ w := min_le_left w.val _

theorem point_mono (e : v ≤ w) (n : ℕ) : Monotone (point e n) := by
  intro j k h
  exact min_le_min le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (width_nonnegative e _)))

theorem mesh_end (v w : I) (n : ℕ) :
    v.val + ((n:ℝ)+1) * meshWidth v w n = w.val := by
  rw [meshWidth,mul_div_cancel₀ _ (by positivity)]
  ring

theorem point_val (e : v ≤ w) (h : j ≤ n+1) :
    (point e n j).val = v.val + (j:ℝ)*meshWidth v w n := by
  apply min_eq_right
  apply le_trans _ (mesh_end v w n).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (width_nonnegative e _))

@[simp] theorem point_start (e : v ≤ w) (n : ℕ) : point e n 0 = v :=
  Subtype.ext (by rw [point_val e (Nat.zero_le (n+1))]; simp)

@[simp] theorem point_end (e : v ≤ w) (n : ℕ) : point e n (n+1) = w :=
  Subtype.ext (by rw [point_val e le_rfl,Nat.cast_add,Nat.cast_one,mesh_end])

theorem point_step (e : v ≤ w) (h : j < n+1) :
    (point e n (j+1)).val - (point e n j).val = meshWidth v w n := by
  rw [point_val e h,point_val e h.le,Nat.cast_succ]
  ring

theorem width_limit (v w : I) : Tendsto (meshWidth v w) atTop (𝓝 0) := by
  unfold meshWidth
  simpa [div_eq_mul_inv] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (w.val - v.val)

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
