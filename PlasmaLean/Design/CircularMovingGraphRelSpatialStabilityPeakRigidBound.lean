/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakVector
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUnique

/-! # Uniform upper bound for every realization of a pressure trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

open PlasmaLean.Circular.Construction.Flow Persist
open scoped RealInnerProductSpace

namespace MetricSheet

variable {t m M β x y δ B : ℝ} {K Y : Map3} {S : MetricSheet t m M β}


theorem exists_small (eq : S.g = induced K Y) (seed : MarkedSeed K Y x β)
    (r : S.g.RealBounds S.F δ B) (pd : 0 < δ) (pb : 0 < B) (ht : t ∈ Icc (0:ℝ) 1)
    (h : Setup.ControlledTilt S.relative y x β) :
    ∃ tr : WindingTrace K Y t y S.r 0,
      ∀ z, ‖tr.X z-Y z‖ ≤ √(2*t) + speedCost δ B m M * |β| := by
  obtain ⟨g,ran,af,aa,small⟩ := h
  have an := S.aff.unshift_analytic (H := S.g.H t) (V := S.g.V t) g af aa
  have ins := S.aff.unshift_inside S.U g ran
  obtain ⟨tr,_,_,e⟩ := S.trace_labels eq seed (S.aff.unshift g) ins an.1 an.2
  have ok : ∃ tr : WindingTrace K Y t y S.r (-β+β),
      ∀ z, ‖tr.X z-Y z‖ ≤ √(2*t) + speedCost δ B m M * |β| := by
    refine ⟨tr,fun z => ?_⟩
    rw [e]
    refine gradient_bound eq seed r pd pb ht (S.aff.unshift g) ins z ?_ ?_
    · erw [S.aff.unshift_mom (H:=S.g.H t) (V:=S.g.V t) g z]
      exact small z
    rw [← e]
    exact tr.jump z
  rwa [neg_add_cancel] at ok

theorem controlled_trace (eq : S.g = induced K Y) (seed : MarkedSeed K Y x β)
    (r : S.g.RealBounds S.F δ B) (pd : 0 < δ) (pb : 0 < B) (ht : t ∈ Icc (0:ℝ) 1)
    (h : Setup.ControlledTilt S.relative y x β)
    {s w : ℝ} (tr : WindingTrace K Y t w s 0) (ps : 0 < s) :
    ∀ z, ‖tr.X z-Y z‖ ≤ √(2*t) + speedCost δ B m M * |β| := by
  obtain ⟨d,c⟩ := exists_small eq seed r pd pb ht h
  rw [TraceRigidity.unique d tr S.pos ps seed.ak]
  exact c

end MetricSheet

end PlasmaLean.Circular.CoilControl.Newton
