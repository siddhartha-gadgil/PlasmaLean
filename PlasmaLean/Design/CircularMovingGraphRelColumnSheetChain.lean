/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetWindow
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetLap
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemovePhysical
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalApproximation

/-! # Transport of the planar kinetic equation under an oriented change of coordinates -/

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

open Wedge.Remove

def linear : Domain →L[ℝ] ℝ × Y :=
  let t := ContinuousLinearMap.fst ℝ ℝ Point
  let u := ContinuousLinearMap.snd ℝ ℝ Point
  let x := (ContinuousLinearMap.fst ℝ Space Space).comp u
  let p := (ContinuousLinearMap.snd ℝ Space Space).comp u
  let A := c.O.toContinuousLinearEquiv.toContinuousLinearMap
  t.prod (((EuclideanSpace.proj 2).comp (A.comp x)).prod (A.comp p))

theorem linear_apply (z : Domain) : c.linear z = (z.1,c.O z.2.1 2,c.O z.2.2) := rfl

theorem project_eq : c.project = fun z => c.linear z - (0,c.O c.origin 2,0) := by
  ext z
  all_goals simp [project,linear_apply,reduced,axial]

theorem project_deriv (z : Domain) : HasFDerivAt c.project c.linear z := by
  rw [c.project_eq]
  exact c.linear.hasFDerivAt.sub_const _

theorem project_smooth : ContDiff ℝ ∞ c.project := by
  rw [c.project_eq]
  exact c.linear.contDiff.sub contDiff_const

theorem velocity (m : ℝ) (p : Space) :
    c.O (Average.V m p) = Average.V m (c.O p) := by
  simp only [Average.V,Collision.H,map_smul,c.O.norm_map]

def vector (E : ℝ × ℝ → Space) (y : ℝ × Space) :=
  c.O.symm (E (y.1,c.axial y.2))

theorem motion (e : ℝ) (E B : ℝ × ℝ → Space) (i : Fin 6) (z : Domain) :
    c.linear (1,Wedge.Remove.field (masses i) (charges e i) (c.vector E) (c.vector B) z) =
      (1,lineField e E B i z.1 (c.reduced z.2)) := by
  simp only [linear_apply,Wedge.Remove.field,vector,lineField,velocityField,reduced,Change.force,
    map_smul,map_add,c.proper,c.velocity,LinearIsometryEquiv.apply_symm_apply]

theorem split_time {U : ℝ → Y → ℝ} (d : Differentiable ℝ (Function.uncurry U))
    (t : ℝ) (y w : Y) :
    fderiv ℝ (Function.uncurry U) (t,y) (1,w) =
      deriv (fun s => U s y) t + fderiv ℝ (U t) y w := by
  have u := (d (t,y)).hasFDerivAt
  have a := u.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  have b := u.comp y ((hasFDerivAt_const (𝕜:=ℝ) t y).prodMk (hasFDerivAt_id y))
  have e : fderiv ℝ (U t) y w = fderiv ℝ (Function.uncurry U) (t,y) (0,w) := by
    exact DFunLike.congr_fun b.fderiv w
  rw [e,show deriv (fun s => U s y) t = _ from a.deriv,← map_add]
  simp

def lift (U : ℝ → Y → ℝ) (z : Domain) := U z.1 (c.reduced z.2)

theorem smooth {U : ℝ → Y → ℝ} (d : ContDiff ℝ ∞ (Function.uncurry U)) :
    ContDiff ℝ ∞ (c.lift U) := d.comp c.project_smooth

theorem stream {U : ℝ → Y → ℝ} (d : ContDiff ℝ ∞ (Function.uncurry U))
    (e : ℝ) (E B : ℝ × ℝ → Space) (i : Fin 6) (z : Domain) :
    fderiv ℝ (c.lift U) z (1,Wedge.Remove.field (masses i) (charges e i) (c.vector E) (c.vector B) z) =
      deriv (fun s => U s (c.reduced z.2)) z.1 +
        fderiv ℝ (U z.1) (c.reduced z.2) (lineField e E B i z.1 (c.reduced z.2)) := by
  have a := d.differentiable (by simp)
  change fderiv ℝ (Function.uncurry U ∘ c.project) z _ = _
  rw [((a _).hasFDerivAt.comp z (c.project_deriv z)).fderiv,
    ContinuousLinearMap.comp_apply,c.motion,split_time a]
  rfl

theorem lap {U : ℝ → Y → ℝ} (d : ContDiff ℝ ∞ (Function.uncurry U)) (z : Domain) :
    AngleTest.lap (sliceP (c.lift U) z) z.2.2 = angular (U z.1) (c.reduced z.2) :=
  lap_angular c.O c.proper (F:=U z.1) (d.comp (contDiff_const.prodMk contDiff_id))
    (c.axial z.2.1) z.2.2

end Coordinates

end Sheet

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
