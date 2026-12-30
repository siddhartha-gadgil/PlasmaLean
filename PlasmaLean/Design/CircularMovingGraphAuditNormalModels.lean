/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalData

/-! # One physical family for arbitrary uniformly small changes of the incident field -/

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

omit [CompactSpace ↥K] in
theorem exterior_congr {m a : Map3} {r : ℕ} {b : Jet K n} {c : Jet K r}
    (s : ExteriorTrace l b m a) (e : ∀ y : K, jetValue b y = jetValue c y) :
    ExteriorTrace l c m a := by
  obtain ⟨u,k,t,f⟩ := s
  exact ⟨u,k,fun q h => (congrArg (· + u.Y (m q)) (e ⟨_,h⟩).symm).trans (t q h),f⟩

theorem Data.realize (v : Data i o h) (lift : Deformation i o K L D)
    {A B C E : SurfacePair → VectorModes} {T : SurfacePair → X K →L[ℝ] VectorModes}
    (vA : ∀ w, v.A w = A (-w.1.1)) (vB : ∀ w, v.B w = (1+w.1.2) • B (-w.1.1))
    (vC : ∀ w, v.C w = (1+w.1.2) • C (-w.1.1))
    (vD : ∀ w, v.E w = E (-w.1.1) + T (-w.1.1) (w.2 - h))
    (g : Ground i o D K L F G H A B C E)
    (u : ∀ᶠ x in 𝓝 (0:SurfacePair), ExteriorTrace l (code h) (o.normalChart (synthesis 19 x.2))
      (fun r => vectorEval (s := 18) (by norm_num) r (E x)))
    (t : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w : X K, ExteriorTrace l (code w)
      (o.normalChart (synthesis 19 x.2)) (fun r => vectorEval (s := 18) (by norm_num) r (T x w))) :
    ∀ᶠ w in 𝓝 (0,h), v.models l D L F G H w := by
  have to0 : Tendsto (fun w : Parameter K => -w.1.1)
      (𝓝 (0,h)) (𝓝 0) := by
    simpa only [Prod.fst_zero,neg_zero] using
      (show Continuous (fun w : Parameter K => -w.1.1) by
        fun_prop).continuousAt (x := (0,h)) |>.tendsto
  unfold Ground at g
  filter_upwards [to0.eventually g,to0.eventually u,to0.eventually t] with w gw uw tw
  obtain ⟨Φ,e,hΦ,a,b,c,ha,hb,hc,st,S,P,Q,R,cs,le,inc,sk,hp,hq,_,ti,ts,to',_,ea,eb,ec,_⟩ := gw
  refine ⟨Φ,e,hΦ,a,b,c,ha,hb,hc,st,S,P,Q,cs,le,inc,sk,hp,hq,ti,ts,to',?_,?_,?_,?_⟩
  · rw [vA]
    exact ea
  · intro r
    rw [vB,map_smul]
    exact congrArg ((1+w.1.2) • ·) (eb r)
  · intro r
    rw [vC,map_smul]
    exact congrArg ((1+w.1.2) • ·) (ec r)
  · have same : movedPoint Φ o = o.normalChart (synthesis 19 (-w.1.1).2) :=
      funext fun r => (e _).trans (by rw [lift.second]; rfl)
    rw [same,vD]
    apply exterior_congr (add_outer (a := E (-w.1.1)) (b := T (-w.1.1) (w.2-h)) uw (tw (w.2-h)))
    intro y
    change jetValue (code h) y + jetValue (code (w.2-h)) y = _
    rw [code_eval,code_eval,code_eval]
    change h.val y + (w.2.val y - h.val y) = w.2.val y
    abel

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
