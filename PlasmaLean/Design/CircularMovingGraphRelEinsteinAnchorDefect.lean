/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCenter

/-! # An outer Newton comparison using only defects at the actual pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {t m M β : ℝ} {S T : MetricSheet t m M β}
    {q : Plan} {x y D A B J Q : ℝ}

def curvature (S : MetricSheet t m M β) (v : Newton.Angles) :=
  fderiv ℂ (S.V v) (v.1,0) (0,1)

theorem preserve (S : MetricSheet t m M β) {v : Newton.Angles}
    (d : DifferentiableAt ℂ (S.V v) (v.1,0)) (a : ℝ) :
    fderiv ℂ (S.anchorV a v) (v.1,0) (0,1) = curvature S v ∧
    DifferentiableAt ℂ (S.anchorV a v) (v.1,0) := by
  let pr := fun w : Newton.Angles => (w.1,(0:ℂ))
  have dp : HasFDerivAt pr ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0) (v.1,0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
  have e := d.hasFDerivAt.comp (v.1,0) (f := pr) dp
  have k := d.hasFDerivAt.add (e.const_sub (a:ℂ))
  refine ⟨?_,k.differentiableAt⟩
  rw [show S.anchorV a v = S.V v + (fun w => (a:ℂ) - (S.V v ∘ pr) w) from rfl,k.fderiv]
  simp [curvature]
  exact map_zero _

/-- The predictor potential and chart may depend on the surface. The error
tests are on the actual pressure branch. No inequality comparing pressure
with the iteration scale occurs here. -/
structure Defect (S T : MetricSheet t m M β) (q : Plan) (x y D A B J Q : ℝ) : Prop where
  radius : q.ρ = 4
  lt : y < x
  pd : 0 < D
  left : ∀ v ∈ Newton.strip q.s, DifferentiableAt ℂ (S.V v) (v.1,0)
  right : ∀ v ∈ Newton.strip q.s, DifferentiableAt ℂ (T.V v) (v.1,0)
  continuous : Continuous (fun p : Plane => curvature S (p.1,p.2))
  average : mean (curvature S) = (Q:ℂ)
  energy : ∀ v ∈ Newton.strip q.s, ‖S.H v (v.1,0)‖ ≤ A*D^2 ∧
    ‖T.H v (v.1,0)-S.H v (v.1,0)‖ ≤ (x-y)*(A*D)
  speed : ∀ v ∈ Newton.strip q.s, ‖S.V v (v.1,0)-y‖ ≤ B*D^2 ∧
    ‖(T.V v (v.1,0)-x)-(S.V v (v.1,0)-y)‖ ≤ (x-y)*(B*D)
  twist : ∀ v ∈ Newton.strip q.s, ‖curvature T v-curvature S v‖ ≤ (x-y)*J

def Defect.pair (d : Defect S T q x y D A B J Q) : GaugePair q x y D A B J Q where
  Hy := S.H
  Hx := T.H
  H₀ := S.anchorH (y-D)
  Vy := S.V
  Vx := T.V
  V₀ := S.anchorV (y-D)
  Q₀ := curvature S
  continuous := d.continuous
  average := d.average
  radius := d.radius
  lt := d.lt
  pd := d.pd
  h₀ v _ := by simp [MetricSheet.anchorH]
  v₀ v _ := by simp [MetricSheet.anchorV]
  q₀ v hv := (preserve S (d.left v hv) _).1
  dy := d.left
  dx := d.right
  d₀ v hv := (preserve S (d.left v hv) _).2
  hy v hv := (d.energy v hv).1
  hd v hv := (d.energy v hv).2
  vy v hv := (d.speed v hv).1
  vd v hv := (d.speed v hv).2
  qy v hv := by
    change ‖curvature S v - curvature S v‖ ≤ _
    rw [sub_self,norm_zero]
    have pj := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (d.twist v hv)) (sub_pos.mpr d.lt)
    exact mul_nonneg pj d.pd.le
  qd := d.twist


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
