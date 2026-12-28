/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticComparison

/-! # A comparison of physical squared fields across both pressure faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open CurvedFace Frequency CoilControl.SmoothBoundary AmbientShift TraceProduct
open scoped RealInnerProductSpace ContDiff


/-- At one inner point, the plasma-side trace realizes at least the
entire outer maximum less the pressure cost and chosen allowance. -/
def TraceComparison (μ p δ : ℝ) : CoilRequirement :=
  fun {_} {l} {_} {A _ _ F} _ _ => ∃ u, ∀ z,
    (l*‖F z‖)^2 < (l*‖A u‖)^2 + 2*μ*p + δ

theorem trace_compare {C : CurvedFace → CurvedFace → ℝ → Prop} {req : CoilRequirement}
    {δ μ p q : ℝ} (h : ByTracing μ p q C req) :
    ByTracing μ p q (fun i o l => C i o l ∧ NarrowSquare δ i o l)
      (fun v H => req v H ∧ TraceComparison μ p δ v H) := by
  intro i o l U V D K pl r c cp inside
  obtain ⟨E,near,ok⟩ := h pl r c.1 cp inside
  obtain ⟨u,m⟩ := narrow_traces r c.2
  let T := {t : TraceTuple | ∀ z, (l*‖evaluated t.2.2.2.1 z‖)^2 <
      (l*‖evaluated t.2.2.1 u‖)^2 + δ}
  have e : NearTraces i o T := compare_near m
  refine ⟨E ∩ T,fun a b g d x y z w => inter_mem (near _ _ _ _ x y z w) (e _ _ _ _ x y z w),?_⟩
  intro j x y A B G F v H k i1 i2 a
  refine ⟨ok v H k.1 i1 i2 a,u,?_⟩
  intro z
  have left := a.2.2.2.1 u
  have right := a.2.2.2.2 z
  field_simp at left right
  have gap := k.2 z
  simp only [mul_pow] at gap ⊢
  linarith only [gap,left,right]

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
