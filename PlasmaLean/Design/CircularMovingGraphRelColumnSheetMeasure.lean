/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCoordinates

/-! # Measure preserving sheet coordinates for space, momentum and time -/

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

open Change

namespace Sheet

open Cone

namespace Coordinates

variable (c : Coordinates)

def plane (x : Space) := lateral (c.O (x - c.origin))

def point (v : Tangent) (z : ℝ) := c.O.symm (stack v z) + c.origin

def frame : Space ≃ᵐ Tangent × ℝ where
  toFun x := (c.plane x,c.axial x)
  invFun x := c.point x.1 x.2
  left_inv x := by
    simp only [point,plane,axial,stack_lateral,LinearIsometryEquiv.symm_apply_apply,
      sub_add_cancel]
  right_inv x := by
    simp [point,plane,axial,lateral_stack,stack_axis]
  measurable_toFun := by
    exact (lateral_meas.comp (c.O.continuous.measurable.comp
      (measurable_id.sub measurable_const))).prodMk (by unfold axial; fun_prop)
  measurable_invFun := (c.O.symm.continuous.measurable.comp stack_meas).add measurable_const

theorem frame_preserving : MeasurePreserving c.frame volume volume := by
  have q : MeasurePreserving c.frame.symm volume volume :=
    (measurePreserving_add_right volume c.origin).comp
      (c.O.symm.measurePreserving.comp stack_preserving)
  exact q.symm c.frame.symm

def reduced (x : Point) : Y := (c.axial x.1,c.O x.2)

def chart : Point ≃ᵐ Tangent × Y :=
  (c.frame.prodCongr c.O.toMeasurableEquiv).trans MeasurableEquiv.prodAssoc

theorem chart_preserving : MeasurePreserving c.chart volume volume :=
  (measurePreserving_prodAssoc _ _ _).comp
    (c.frame_preserving.prod c.O.measurePreserving)

theorem chart_apply (x : Point) : c.chart x = (c.plane x.1,c.reduced x) := rfl

def project (z : ℝ × Point) := (z.1,c.reduced z.2)

def pack : (ℝ × Point) ≃ᵐ Tangent × ℝ × Y :=
  ((MeasurableEquiv.refl ℝ).prodCongr c.chart).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Y)).trans
        MeasurableEquiv.prodAssoc))

variable (μ : Measure ℝ) [SFinite μ]

theorem pack_preserving :
    MeasurePreserving c.pack (μ.prod volume) (volume.prod (μ.prod volume)) :=
  (measurePreserving_prodAssoc _ _ _).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
      (((measurePreserving_prodAssoc _ _ _).symm _).comp
        ((MeasurePreserving.id μ).prod c.chart_preserving)))

theorem pack_apply (z : ℝ × Point) :
    c.pack z = (c.plane z.2.1,c.project z) := rfl

theorem unpack_apply (v : Tangent) (t : ℝ) (y : Y) :
    c.pack.symm (v,t,y) = (t,c.point v y.1,c.O.symm y.2) := rfl

end Coordinates

end Sheet

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
