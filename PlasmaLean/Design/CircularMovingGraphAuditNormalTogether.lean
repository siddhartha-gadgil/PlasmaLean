/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalRealized

/-! # Superpose exterior Neumann data in the outward height coordinates -/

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
open Stress Fields.CylAlgebra TraceProduct ShapeAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

theorem realize (v : Values i o j) (lift : Deformation i o K L D)
    (pl : 0 < l) (pf : 0 < flowPeriod i) {A B C E : SurfacePair → VectorModes}
    {T : SurfacePair → loopSpan K n μ →L[ℝ] VectorModes}
    (vA : v.A = innerControl A) (vB : v.B = shellControl (l⁻¹ * (flowPeriod i)⁻¹) B)
    (vC : v.C = shellControl (l⁻¹ * (flowPeriod i)⁻¹) C) (vD : v.D = outerControl j E T)
    (g : Ground i o D K L F G H A B C E)
    (u : ∀ᶠ x in 𝓝 (0:SurfacePair), ExteriorTrace l j.val (o.normalChart (synthesis 19 x.2))
      (fun r => vectorEval (s := 18) (by norm_num) r (E x)))
    (t : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w : loopSpan K n μ, ExteriorTrace l w.val (o.normalChart (synthesis 19 x.2))
      (fun r => vectorEval (s := 18) (by norm_num) r (T x w))) :
    ∀ᶠ w in 𝓝 (0,j), Realized v l D L F G H w := by
  have to0 : Tendsto (fun w : (SurfacePair × ℝ) × loopSpan K n μ => -w.1.1)
      (𝓝 (0,j)) (𝓝 0) := by
    simpa only [Prod.fst_zero,neg_zero] using
      (show Continuous (fun w : (SurfacePair × ℝ) × loopSpan K n μ => -w.1.1) by
        fun_prop).continuousAt (x := (0,j)) |>.tendsto
  unfold Ground at g
  filter_upwards [to0.eventually g,to0.eventually u,to0.eventually t] with w gw uw tw
  obtain ⟨Φ,e,h,a,b,c,ha,hb,hc,st,S,P,Q,R,cs,le,inc,sk,hp,hq,_,ti,ts,to',_,ea,eb,ec,_⟩ := gw
  refine ⟨Φ,e,h,a,b,c,ha,hb,hc,st,S,P,Q,cs,le,inc,sk,hp,hq,ti,ts,to',?_,?_,?_,?_⟩
  · rw [vA]
    exact ea
  · intro r
    rw [vB,outward_shell i pl pf,map_smul]
    exact congrArg ((1+w.1.2) • ·) (eb r)
  · intro r
    rw [vC,outward_shell i pl pf,map_smul]
    exact congrArg ((1+w.1.2) • ·) (ec r)
  · have same : movedPoint Φ o = o.normalChart (synthesis 19 (-w.1.1).2) :=
      funext fun r => (e _).trans (by rw [lift.second]; rfl)
    rw [same,vD]
    have add := add_outer (a := E (-w.1.1)) (b := T (-w.1.1) (w.2-j)) uw (tw (w.2-j))
    have sum : j.val + (w.2-j).val = w.2.val := by simp
    rw [sum] at add
    exact add

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
