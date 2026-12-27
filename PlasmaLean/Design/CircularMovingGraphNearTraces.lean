/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoopPressure

/-! # Open conditions on graph and field traces -/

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



open Stress Fields.CylAlgebra

open TraceProduct

abbrev TraceTuple := SurfacePair × VectorModes × VectorModes × VectorModes × VectorModes

def evaluated (A : VectorModes) : Plane → Space :=
  fun q => vectorEval (s := 18) (by norm_num) q A

def NearTraces (i o : CurvedFace) (E : Set TraceTuple) : Prop :=
  ∀ A B C D : VectorModes,
    (∀ q, evaluated A q = i.X (i.toTestFace.map q)) →
    (∀ q, evaluated B q = i.Y (i.toTestFace.map q)) →
    (∀ q, evaluated C q = o.X (o.toTestFace.map q)) →
    (∀ q, evaluated D q = o.Y (o.toTestFace.map q)) →
    E ∈ 𝓝 (0,A,B,C,D)

theorem NearTraces.pull {i o : CurvedFace} {E : Set TraceTuple} (r : NearTraces i o E)
    {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {h : J}
    {A B C D : (SurfacePair × ℝ) × J → VectorModes}
    (a : ContDiffAt ℝ 1 A (0,h)) (b : ContDiffAt ℝ 1 B (0,h))
    (c : ContDiffAt ℝ 1 C (0,h)) (d : ContDiffAt ℝ 1 D (0,h))
    (ri : (spectralTrace (s := 18) (by norm_num)).Reference i A B (0,h))
    (ro : (spectralTrace (s := 18) (by norm_num)).Reference o C D (0,h)) :
    ∀ᶠ w in 𝓝 ((0,h) : (SurfacePair × ℝ) × J), (w.1.1,A w,B w,C w,D w) ∈ E := by
  have t : ContinuousAt (fun w : (SurfacePair × ℝ) × J => (w.1.1,A w,B w,C w,D w)) (0,h) :=
    continuousAt_fst.fst.prodMk (a.continuousAt.prodMk
      (b.continuousAt.prodMk (c.continuousAt.prodMk d.continuousAt)))
  exact t (r _ _ _ _ (fun q => (ri q).1) (fun q => (ri q).2)
    (fun q => (ro q).1) (fun q => (ro q).2))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
