/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalVary

/-! # Using the same trace operator for coils and arbitrary continuous vacuum fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit
open Stress Fields.CylAlgebra TraceProduct ShapeAudit CircleAudit
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

def combine (h : X K) (A B C E : Pair → VectorModes) (T : Pair → Operator (X K))
    (ha : ContDiffAt ℝ 1 A 0) (hb : ContDiffAt ℝ 1 B 0)
    (hc : ContDiffAt ℝ 1 C 0) (he : ContDiffAt ℝ 1 E 0) (ht : ContDiffAt ℝ 1 T 0)
    (ri : tr.Reference i A B 0) (ro : tr.Reference o C E 0) : Data i o h where
  A w := A (-w.1.1)
  B w := (1+w.1.2) • B (-w.1.1)
  C w := (1+w.1.2) • C (-w.1.1)
  E w := E (-w.1.1) + T (-w.1.1) (w.2-h)
  a := by
    have t : ContDiffAt ℝ 1 (fun w : Parameter K => -w.1.1) (0,h) := by fun_prop
    exact (show ContDiffAt ℝ 1 A (-(0 : Pair)) by simpa using ha).comp (f := fun w : Parameter K => -w.1.1) (0,h) t
  b := by
    have t : ContDiffAt ℝ 1 (fun w : Parameter K => -w.1.1) (0,h) := by fun_prop
    have a : ContDiffAt ℝ 1 (fun w : Parameter K => 1 + w.1.2) (0,h) := by fun_prop
    exact a.smul ((show ContDiffAt ℝ 1 B (-(0 : Pair)) by simpa using hb).comp (f := fun w : Parameter K => -w.1.1) (0,h) t)
  c := by
    have t : ContDiffAt ℝ 1 (fun w : Parameter K => -w.1.1) (0,h) := by fun_prop
    have a : ContDiffAt ℝ 1 (fun w : Parameter K => 1 + w.1.2) (0,h) := by fun_prop
    exact a.smul ((show ContDiffAt ℝ 1 C (-(0 : Pair)) by simpa using hc).comp (f := fun w : Parameter K => -w.1.1) (0,h) t)
  e := by
    have t : ContDiffAt ℝ 1 (fun w : Parameter K => -w.1.1) (0,h) := by fun_prop
    have r : ContDiffAt ℝ 1 (fun w : Parameter K => w.2-h) (0,h) := by fun_prop
    exact ((show ContDiffAt ℝ 1 E (-(0 : Pair)) by simpa using he).comp (f := fun w : Parameter K => -w.1.1) (0,h) t).add
      (((show ContDiffAt ℝ 1 T (-(0 : Pair)) by simpa using ht).comp (f := fun w : Parameter K => -w.1.1) (0,h) t).clm_apply r)
  inner q := by
    simp only [Prod.fst_zero,neg_zero,Prod.snd_zero,add_zero,one_smul]
    exact ri q
  outer q := by
    simp only [Prod.fst_zero,neg_zero,Prod.snd_zero,add_zero,one_smul]
    have zh : h - h = 0 := sub_self h
    rw [zh,map_zero,add_zero]
    exact ro q

theorem narrow {T : Pair → Operator (X K)} (ht : ContDiffAt ℝ 1 T 0)
    (n : ℕ) (μ : ℝ) :
    ContDiffAt ℝ 1 (fun x => (show Operator (loopSpan K n μ) from (T x).comp (restrictJet K n μ))) 0 := by
  exact ht.clm_comp contDiffAt_const

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
