/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsAdd

/-! # Cancellation of angular and acceleration transfers under resolution -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

open Bath.AngleTest

theorem Resolution.differential (r : Resolution i δ S h g) (p u : Space) :
    fderiv ℝ h p u = ∑ v ∈ S, fderiv ℝ (g v) p u := by
  have e := fderiv_fun_sum (fun v hv => (r.smooth v hv).differentiable (by simp) p)
  rw [funext r.sum] at e
  rw [e,sum_apply]

theorem Resolution.angular (r : Resolution i δ S h g) (p : Space) :
    Bath.AngleTest.lap h p = ∑ v ∈ S, Bath.AngleTest.lap (g v) p := by
  unfold Bath.AngleTest.lap
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl ?_
  intro j _
  have q (v : Space) (hv : v ∈ S) : ContDiff ℝ (1+1) (curve (g v) j p) :=
    ((r.smooth v hv).comp (smooth_fixed j p)).of_le (by norm_num)
  have e : deriv (curve h j p) = (fun s => ∑ v ∈ S, deriv (curve (g v) j p) s) := by
    funext s
    rw [← deriv_fun_sum (fun v hv => (q v hv).differentiable (by norm_num) s)]
    simp only [curve,Function.comp_def,r.sum]
  rw [e,deriv_fun_sum (fun v hv => (q v hv).deriv'.differentiable (by norm_num) 0)]

theorem Resolution.source (r : Resolution i δ S h g) (y : SI.System W) (t : ℝ) (x : Space) :
    ∑ v ∈ S, transfer y i (g v) t x = transfer y i h t x := by
  unfold transfer PhaseMoment.mean
  rw [← integral_finsetSum _ (fun v hv => ((y.u i).forces (r.smooth v hv)).slice t x)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Cuts.forcing,y.scattering,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,r.sum,r.differential,r.angular]

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
