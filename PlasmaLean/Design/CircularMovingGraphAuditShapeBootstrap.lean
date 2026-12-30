/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeGalerkin

/-! # Smoothness of weak solutions of the homogeneous shape equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {r : ℕ}
open Frequency

namespace Energy
variable (u : Energy i o r)

def Null (x : Pair) :=
  ∀ y, u.A y x = weightedRow i (synthesis (r+1) y.1) (massShift i (synthesis (r+1) x.1)) +
    weightedRow o (synthesis (r+1) y.2) (massShift o (synthesis (r+1) x.2))

/-- At a homogeneous solution, the load of the shifted problem itself
belongs to the higher space. Solving there gives back the same solution by
positivity and the dense inclusion, with no regularity assumption on it. -/
theorem gain (e : Region i o) {x : Pair} (h : u.Null x) :
    ∃ z, down z = x ∧ u.next.Null z := by
  obtain ⟨a,ha⟩ := product_shift i u.next.high x.1
  obtain ⟨b,hb⟩ := product_shift o u.next.high x.2
  obtain ⟨z,g⟩ := u.next.solve e (a,b)
  have eq (w : Pair) : u.A (down w) (down z) = u.A (down w) x := by
    rw [h,down_one,down_two]
    change u.next.A w z = _
    rw [g,pairing_eq,one_mul]
    simp only [ha,hb]
  have same : u.A (down z) = u.A x := by
    apply DFunLike.ext'
    exact down_dense.equalizer (u.cont _) (u.cont _) (funext fun y =>
      (u.symm _ _).trans ((eq y).trans (u.symm _ _)))
  have back : down z = x := by
    by_contra ne
    have p := u.pos _ (sub_ne_zero.mpr ne)
    rw [map_sub u.A,same,sub_self] at p
    exact lt_irrefl _ p
  refine ⟨z,back,?_⟩
  intro y
  change u.A (down y) (down z) = _
  rw [back,h,← back,down_one,down_two,down_one,down_two]

theorem higher (e : Region i o) {x : Pair} (h : u.Null x) (n : ℕ) :
    ∃ z : Pair, synthesis (r+n+1) z.1 = synthesis (r+1) x.1 ∧
      synthesis (r+n+1) z.2 = synthesis (r+1) x.2 := by
  induction n generalizing r x with
  | zero => exact ⟨x,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,rfl,g⟩ := u.gain e h
    obtain ⟨z,p,q⟩ := ih u.next g
    rw [show r+n.succ+1 = r+1+n+1 by omega,down_one,down_two]
    exact ⟨z,p,q⟩

theorem smooth (e : Region i o) {x : Pair} (h : u.Null x) :
    ContDiff ℝ ∞ (synthesis (r+1) x.1) ∧ ContDiff ℝ ∞ (synthesis (r+1) x.2) := by
  have hs := u.high
  rw [contDiff_infty,contDiff_infty,← forall_and]
  intro n
  obtain ⟨z,p,q⟩ := u.higher e h n
  rw [← p,← q]
  exact ⟨synthesis_smooth (by omega) _,synthesis_smooth (by omega) _⟩

end Energy

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
