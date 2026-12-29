/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxMoved

/-! # The two geometric pressure faces and their actual chart areas -/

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

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

variable {τ b : ℝ} (d : Device τ b)

def innerFace : Surface (core d.v.R d.v.z) :=
  moved d.wall.reg d.wall.ref.oi d.wall.axis d.wall.ref.dom.ci d.wall.inner
    (Cuts.regular_core d.v.dom.inner d.v.dom.ci) (Prompt.first_frontier d.wall)

def outerFace : Surface (core d.v.S d.v.w) :=
  moved d.wall.reg d.wall.ref.oo (d.wall.ref.dom.nested d.wall.axis)
    d.wall.ref.dom.co d.wall.outer (Cuts.regular_core d.v.dom.outer d.v.dom.co)
    (Prompt.last_frontier d.wall)

theorem inner_area : (innerFace d).area =
    ∫ q, faceJac (Forms.torusMap d.v.R d.v.z) q ∂cellMeasure := by
  rw [← d.wall.first]
  exact integral_congr_ae (ae_of_all _ fun q => (d.wall.reg.face_area d.i q).symm)

theorem outer_area : (outerFace d).area =
    ∫ q, faceJac (Forms.torusMap d.v.S d.v.w) q ∂cellMeasure := by
  rw [← d.wall.last]
  exact integral_congr_ae (ae_of_all _ fun q => (d.wall.reg.face_area d.o q).symm)

theorem Surface.area_pos (b : Surface D) : 0 < b.area := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun q => (b.positive q).le) b.ij).mpr
  have j : Function.support b.jac = univ :=
    Set.eq_univ_of_forall fun q => (b.positive q).ne'
  rw [j,cellMeasure,← univ_prod_univ,Measure.prod_prod]
  simp only [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  positivity

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
