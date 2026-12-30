/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepRows

/-! # The flux form is closed along the angular sweep -/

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

variable {a : ℝ} {B : Space → Space} {M : Plane → Cyl} {q : Plane}

def radialCoord (M : Plane → Cyl) (q : Plane) := (M q).2.1
def timeCoord (M : Plane → Cyl) (q : Plane) := (M q).1
def pull (B : Space → Space) (M : Plane → Cyl) (e : Plane) :=
  row (A B) (radialCoord M) M e + row (C B) (timeCoord M) M e

theorem components (m : ContDiffAt ℝ 2 M q) (v : Plane) :
    fderiv ℝ (radialCoord M) q v = (fderiv ℝ M q v).2.1 ∧
    fderiv ℝ (timeCoord M) q v = (fderiv ℝ M q v).1 := by
  have h := (m.differentiableAt (by norm_num)).hasFDerivAt
  exact ⟨congrArg (· v) h.snd.fst.fderiv,
    congrArg (· v) h.fst.fderiv⟩

theorem pull_smooth (d : Window B a) (m : ContDiffAt ℝ 2 M q) (h : M q ∈ tube a)
    (e : Plane) : ContDiffAt ℝ 1 (pull B M e) q :=
  (row_smooth m (d.gauge h).1 m.snd.fst e).add (row_smooth m (d.gauge h).2.1 m.fst e)

theorem pull_curl (d : Window B a) (m : ContDiffAt ℝ 2 M q) (h : M q ∈ tube a)
    {u v : Plane} (dt : (fderiv ℝ M q u).1 = 0)
    (dx : rho B (M q) * (fderiv ℝ M q v).2.1 = jX B (M q) * (fderiv ℝ M q v).1)
    (dy : rho B (M q) * (fderiv ℝ M q v).2.2 = jY B (M q) * (fderiv ℝ M q v).1) :
    fderiv ℝ (pull B M u) q v = fderiv ℝ (pull B M v) q u := by
  obtain ⟨sa,sc,ay,cy,atx⟩ := d.gauge h
  have ca : ContDiffAt ℝ 2 (radialCoord M) q := m.snd.fst
  have ct : ContDiffAt ℝ 2 (timeCoord M) q := m.fst
  have dp (e : Plane) := fderiv_add
    ((row_smooth m sa ca e).differentiableAt one_ne_zero)
    ((row_smooth m sc ct e).differentiableAt one_ne_zero)
  have aa := row_curl m sa ca u v
  have cc := row_curl m sc ct u v
  rw [(components m u).1,(components m v).1,expand (A B),expand (A B) _ (fderiv ℝ M q u),
    dt,ay] at aa
  rw [(components m u).2,(components m v).2,expand (C B),expand (C B) _ (fderiv ℝ M q u),
    dt,cy] at cc
  unfold pull
  rw [dp,dp]
  simp only [add_apply]
  linear_combination aa + cc +
    (fderiv ℝ M q v).1 * (fderiv ℝ M q u).2.1 * atx +
    (fderiv ℝ M q u).2.1 * dy - (fderiv ℝ M q u).2.2 * dx

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow
