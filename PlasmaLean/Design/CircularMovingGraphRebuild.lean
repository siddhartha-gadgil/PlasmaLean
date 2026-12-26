/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphDualFrame
public import PlasmaLean.Design.CircularMovingSpectralChart

/-! # Reconstruction of Cartesian traces on normal graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



def rebuild (D E : ScalarModes → VectorModes) (x a b : ScalarModes) : VectorModes :=
  modeScale (s := 18) (by norm_num) a (D x) + modeScale (s := 18) (by norm_num) b (E x)

theorem rebuild_smooth {D E : ScalarModes → VectorModes}
    (cd : ContDiffAt ℝ 1 D 0) (ce : ContDiffAt ℝ 1 E 0)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x a b : X → ScalarModes} (cx : ContDiffAt ℝ 1 x 0) (z : x 0 = 0)
    (ca : ContDiffAt ℝ 1 a 0) (cb : ContDiffAt ℝ 1 b 0) :
    ContDiffAt ℝ 1 (fun t => rebuild D E (x t) (a t) (b t)) 0 := by
  have d : ContDiffAt ℝ 1 D (x 0) := by rwa [z]
  have e : ContDiffAt ℝ 1 E (x 0) := by rwa [z]
  exact (smooth_scale (s := 18) (by norm_num) ca (d.comp 0 cx)).add
    (smooth_scale (s := 18) (by norm_num) cb (e.comp 0 cx))

theorem chart_dual (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b) :
    ∃ D E : ScalarModes → VectorModes, ContDiffAt ℝ 1 D 0 ∧ ContDiffAt ℝ 1 E 0 ∧
    ∀ᶠ x in 𝓝 (0 : ScalarModes), ∀ (Y : Plane → Space) (a b : ScalarModes),
      (∀ q, Y q ∈ range (fderiv ℝ (i.chart (synthesis 19 x)) q)) →
      (∀ q, synthesis 18 a q = ⟪Y q,fderiv ℝ (i.chart (synthesis 19 x)) q (1,0)⟫) →
      (∀ q, synthesis 18 b q = ⟪Y q,fderiv ℝ (i.chart (synthesis 19 x)) q (0,1)⟫) →
      ∀ q, vectorEval (s := 18) (by norm_num) q (rebuild D E x a b) = Y q := by
  obtain ⟨A,ca,ea⟩ := i.chart_tangent pos (1,0)
  obtain ⟨B,cb,eb⟩ := i.chart_tangent pos (0,1)
  obtain ⟨D,E,cd,ce,ev⟩ := dual_frame (s := 18) (by norm_num) i A B ca.contDiffAt cb.contDiffAt
    (fun q => by rw [ea,i.chart_zero (s := 19) (by norm_num)])
    (fun q => by rw [eb,i.chart_zero (s := 19) (by norm_num)])
  refine ⟨D,E,cd,ce,?_⟩
  filter_upwards [ev] with x hx Y a b t ha hb q
  rw [rebuild,map_add,modeScale_eval,modeScale_eval]
  have u : evaluate (s := 18) (by norm_num) q a = _ := ha q
  have w : evaluate (s := 18) (by norm_num) q b = _ := hb q
  rw [u,w]
  obtain ⟨v,hv⟩ := t q
  rw [← hv]
  exact hx q _ (ea x q).symm (eb x q).symm v

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
