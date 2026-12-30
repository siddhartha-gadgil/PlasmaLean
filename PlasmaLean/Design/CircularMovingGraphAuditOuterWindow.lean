/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterInterval

/-! # One analytic window for the Hamiltonians, graphs, and moving secants -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace OuterAudit

open SecantAudit
open PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceAudit

variable {t m M β s C : ℝ} {S : ℝ → MetricSheet t m M β} {W Y : Set ℝ}

/-- Estimates on precisely the same metric sheets. The real control includes
zero relative momentum and every segment between admissible momenta.
The graph label derivatives in Accurate lie in [1/2, 2]. -/
structure Window (S : ℝ → MetricSheet t m M β) (W Y : Set ℝ) (s C : ℝ) : Prop where
  pm : 0 < m
  pM : 0 < M
  strip : Strip S W s C
  real : ∀ x ∈ W, RealControl (S x)
  graph : ∀ x ∈ W, ∀ f ∈ Y, Accurate (S x).relative f (√t) C
  slope : ∀ x ∈ W, ∀ y ∈ W, y < x → ∀ f ∈ Y,
    0 < qmean (S y) ∧
    |(theta (S x) f - theta (S y) f)/(x-y) + 1/qmean (S y)| ≤ C*√t

theorem Window.restrict {W' Y' : Set ℝ} (a : Window S W Y s C) (w : W' ⊆ W) (y : Y' ⊆ Y) :
    Window S W' Y' s C where
  pm := a.pm
  pM := a.pM
  strip := ⟨fun _ hx => a.strip.hol _ (w hx),
    fun _ hx _ hy => a.strip.lip _ (w hx) _ (w hy),fun _ hx => a.strip.center _ (w hx),
    fun _ hx _ hy => a.strip.difference _ (w hx) _ (w hy)⟩
  real _ hx := a.real _ (w hx)
  graph _ hx _ hf := a.graph _ (w hx) _ (y hf)
  slope _ hx _ hy lt _ hf := a.slope _ (w hx) _ (w hy) lt _ (y hf)

/-- Every graph representing the outer field has the same period and the
claimed pointwise momentum, also for isolated slopes in the retained set. -/
theorem Window.absolute (a : Window S W Y s C) {x f : ℝ} (hx : x ∈ W) (hf : f ∈ Y)
    (pt : 0 ≤ t) :
    (S x).absolute.AnalyticPeriod f (theta (S x) f) ∧
    (S x).absolute.period f = theta (S x) f ∧
    ∀ (b : ℝ) (g : TiltGraph ((S x).g.H t) ((S x).g.V t) (1/2) 2 f b),
      (∀ z, (z,g.mom z) ∈ (S x).U.S) → b = theta (S x) f ∧ ∀ z,
        |(g.mom z - fderiv ℝ (S x).F z (1,0)) - (theta (S x) f - β)| ≤ C*t := by
  simpa only [Real.sq_sqrt pt] using relative_momentum (a.graph _ hx _ hf) a.pm a.pM

theorem Window.twist (a : Window S W Y s C) {x : ℝ} (hx : x ∈ W) (z : ℝ × ℝ) :
    realQ (S x) z 0 ∈ Icc m M :=
  ((a.real _ hx).bend _ _ ((a.real _ hx).center z)).2.2.2

end OuterAudit
end PlasmaLean.Circular.CoilControl.Newton
