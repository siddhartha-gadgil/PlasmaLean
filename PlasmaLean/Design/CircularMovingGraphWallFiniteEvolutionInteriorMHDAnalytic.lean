/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDRecover

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-! # Analyticity inside the plasma follows from its C¹ vacuum equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

/-- Only C¹ regularity is available in the definition of a plasma side.
The local scalar potential is harmonic, hence analytic. -/
theorem side_analytic (o : IsOpen Ω) (s : Side Ω B) (hx : x ∈ Ω) :
    AnalyticAt ℝ B x := by
  obtain ⟨D,e,l,q⟩ := s.ext
  have c := q.mono (subset_closure.trans l)
  have k : ClosedTest Ω B := ⟨Ω,o,Subset.rfl,c,s.curl⟩
  obtain ⟨f,h⟩ := k.local_form x hx
  obtain ⟨W,m,w,u⟩ := _root_.mem_nhds_iff.mp (h.and (o.mem_nhds hx))
  have a : W ⊆ Ω := fun _ hy => (m hy).2
  have d : EqOn (fderiv ℝ f) (innerSL ℝ ∘ B) W := by
    intro y hy
    exact ContinuousLinearMap.ext fun v => ((m hy).1 v).1
  have g : _root_.gradient f =ᶠ[𝓝 x] B := by
    filter_upwards [w.mem_nhds u] with y hy
    exact ext_inner_right ℝ fun v => inner_gradient_left.trans ((m hy).1 v).1
  have j : ContDiffOn ℝ (1+1) f W := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen w).mpr
      ⟨fun y hy => ((m hy).1 0).2.differentiableWithinAt,by simp,?_⟩
    exact ((innerSL ℝ).contDiff.comp_contDiffOn (c.mono a)).congr d
  have v : InnerProductSpace.HarmonicAt f x := by
    refine ⟨j.contDiffAt (w.mem_nhds u),?_⟩
    filter_upwards [g.eventually_nhds,o.mem_nhds hx] with y hy l
    change _root_.gradient f =ᶠ[𝓝 y] B at hy
    rw [TauCeti.laplacian_eq_trace_fderiv_gradient,hy.fderiv_eq,
      ← TauCeti.traceCLM_apply,trace_eq_div]
    exact s.div _ l
  have r : AnalyticAt ℝ (_root_.gradient f) x :=
    ((InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.analyticAt _).comp
      v.analyticAt.fderiv
  exact r.congr g

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
