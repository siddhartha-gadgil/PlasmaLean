/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalRestrict

/-! # Precise residual in physical units and a common neighbourhood of differentiability -/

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

variable {h : X K}

namespace Data

theorem physical_row (hp : 0 < μ) (pl : 0 < l) (p q : ℝ)
    (a b : Parameter K → VectorModes) (w : Parameter K) (z : Plane) :
    synthesis 18 ((-(l^2/μ)) • tr.residual (μ*(p-q)/l^2) a b w) z =
      p-q + (‖l • tr.field z (a w)‖^2 - ‖l • tr.field z (b w)‖^2)/(2*μ) := by
  change tr.row z _ = _
  rw [map_smul,tr.eval_residual,smul_eq_mul,norm_smul,norm_smul,Real.norm_of_nonneg pl.le]
  field_simp
  ring


theorem physical_eq (d : Data i o h) (hp : 0 < μ) (pl : 0 < l) (p q : ℝ)
    (w : Parameter K) (z : Plane) :
    synthesis 18 (d.pressure l μ p q w).1 z =
      p-q + (‖l • tr.field z (d.A w)‖^2 - ‖l • tr.field z (d.B w)‖^2)/(2*μ) ∧
    synthesis 18 (d.pressure l μ p q w).2 z =
      q + (‖l • tr.field z (d.C w)‖^2 - ‖l • tr.field z (d.E w)‖^2)/(2*μ) := by
  exact ⟨physical_row hp pl p q d.A d.B w z,
    (physical_row hp pl q 0 d.C d.E w z).trans (by rw [sub_zero])⟩

theorem neighbourhood (d : Data i o h) (l μ p q : ℝ) :
    ∀ᶠ w in 𝓝 (0,h), ContDiffAt ℝ 1 (l • d.A) w ∧ ContDiffAt ℝ 1 (l • d.B) w ∧
      ContDiffAt ℝ 1 (l • d.C) w ∧ ContDiffAt ℝ 1 (l • d.E) w ∧
      ContDiffAt ℝ 1 (d.pressure l μ p q) w := by
  filter_upwards [d.a.eventually (by simp),d.b.eventually (by simp),
    d.c.eventually (by simp),d.e.eventually (by simp),(d.smooth l μ p q).eventually (by simp)]
    with w a b c e r
  exact ⟨a.const_smul l,b.const_smul l,c.const_smul l,e.const_smul l,r⟩

structure Result (d : Data i o h) (l μ p q : ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 (d.pressure l μ p q) (0,h)
  zero : d.pressure l μ p q (0,h) = 0
  elliptic : Shape i o (shapePart (d.pressure l μ p q) h)
  detected : Detect i o μ (d.pressure l μ p q) h

end Data

theorem Shared.result {v : Values i o j} {d : Data i o (restrictJet K n μ j)}
    (s : Shared v d l) (z : v.physical l p q (0,j) = 0)
    (sh : Shape i o (shapePart (v.physical l p q) j))
    (det : Detected i o 1 (v.physical l p q) j) : d.Result l μ p q := by
  rw [s.pressure] at z
  rw [s.shape] at sh
  exact ⟨d.smooth l μ p q,z,sh,s.detect det⟩

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
