/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepGauge

/-! # Transverse rows of the pullback one-form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace BandAction

variable {M : Plane → Cyl} {q : Plane}

def row (f : Cyl → ℝ) (g : Plane → ℝ) (M : Plane → Cyl) (v q : Plane) :=
  f (M q) * fderiv ℝ g q v

theorem row_smooth {f : Cyl → ℝ} {g : Plane → ℝ} (m : ContDiffAt ℝ 2 M q)
    (h : ContDiffAt ℝ 2 f (M q)) (c : ContDiffAt ℝ 2 g q) (v : Plane) :
    ContDiffAt ℝ 1 (row f g M v) q :=
  ((h.comp q m).of_le (by norm_num)).mul
    ((c.fderiv_right le_rfl).clm_apply contDiffAt_const)

theorem row_curl {f : Cyl → ℝ} {g : Plane → ℝ} (m : ContDiffAt ℝ 2 M q)
    (h : ContDiffAt ℝ 2 f (M q)) (c : ContDiffAt ℝ 2 g q) (v u : Plane) :
    fderiv ℝ (row f g M v) q u - fderiv ℝ (row f g M u) q v =
    fderiv ℝ f (M q) (fderiv ℝ M q u) * fderiv ℝ g q v -
    fderiv ℝ f (M q) (fderiv ℝ M q v) * fderiv ℝ g q u := by
  have df := (h.differentiableAt (by norm_num)).hasFDerivAt.comp q
    (m.differentiableAt (by norm_num)).hasFDerivAt
  have dg := (c.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have d (w : Plane) := df.mul (dg.hasFDerivAt.clm_apply (hasFDerivAt_const w q))
  change fderiv ℝ ((f ∘ M) * fun z => fderiv ℝ g z v) q u -
    fderiv ℝ ((f ∘ M) * fun z => fderiv ℝ g z u) q v = _
  rw [(d v).fderiv,(d u).fderiv]
  simp [c.isSymmSndFDerivAt (by simp) u v]
  ring

theorem expand (f : Cyl → ℝ) (p x : Cyl) :
    fderiv ℝ f p x = x.1 * partialAt f (1,0,0) p +
      x.2.1 * partialAt f (0,1,0) p + x.2.2 * partialAt f (0,0,1) p := by
  have e : x = x.1 • ((1,0,0):Cyl) + x.2.1 • ((0,1,0):Cyl) +
      x.2.2 • ((0,0,1):Cyl) := by ext <;> simp
  conv_lhs => rw [e,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow
