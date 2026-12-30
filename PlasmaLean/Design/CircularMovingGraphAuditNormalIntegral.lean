/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalBalance
public import PlasmaLean.Design.CircularMovingGraphMovedGreen

/-! # Zero total flux for the moved exterior boundary -/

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
open Stress Fields.QSRank
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable {Φ : Space ≃ₜ Space} {Ω : Set Space} {μ : ℝ}

theorem moved_div (o : CurvedFace) (oo : IsOpen (core o.R o.z))
    (cp : IsCompact (closure (core o.R o.z))) (r : RegularMove Φ) {Y : Space → Space}
    (c : ContDiff ℝ 1 Y) (k : HasCompactSupport Y)
    (t : ∀ z, ∃ e, fderiv ℝ (movedPoint Φ o) z e = Y (movedPoint Φ o z)) :
    ∫ x in Φ '' core o.R o.z, fieldDiv Y x = 0 := by
  rw [r.div_change oo.measurableSet c]
  apply core_div o.emb oo cp (flux_divergence (r.smooth.of_le (by norm_num)) r.invert c).1
    (fluxPull_compact Φ k)
  intro z
  have j := pull_jump (F := Y) (G := 0) r o z (by simpa using t z)
  simp only [fluxPull,Pi.zero_apply,map_zero,smul_zero,sub_zero] at j
  exact j

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
