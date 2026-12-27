/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphScale
import PlasmaLean.Theory.Fields.CylAlgebra

/-! # Superposing incident fields on a common outer graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

def sum_harmonic {U : Set Space} (a b : HarmonicSide U) : HarmonicSide U where
  u := a.u + b.u
  Y := a.Y + b.Y
  cu := a.cu.add b.cu
  cy := a.cy.add b.cy
  decay := by simpa [Pi.add_def] using a.decay.add b.decay
  grad x m v := by
    rw [fderiv_add (a.cu.differentiable one_ne_zero x) (b.cu.differentiable one_ne_zero x),
      add_apply,a.grad x m,b.grad x m,Pi.add_apply,inner_add_left]
  harm x m := by
    rw [fieldDiv,fderiv_add (a.cy.differentiable one_ne_zero x)
      (b.cy.differentiable one_ne_zero x),CylAlgebra.divOp_add,
      ← fieldDiv,← fieldDiv,a.harm x m,b.harm x m,add_zero]

variable {K : Set Space} {n : ℕ} {j k : Jet K n}
    {i o : CurvedFace} {f g : Label} {a b d e z : Map3} {l : ℝ}

def ExteriorTrace (l : ℝ) (j : Jet K n) (m e : Map3) : Prop :=
  ∃ h : HarmonicSide (pathComponentIn (range m)ᶜ (circle 0))ᶜ,
    MemLp h.Y 2 (volume.restrict (pathComponentIn (range m)ᶜ (circle 0))ᶜ) ∧
    (∀ q, ∀ p : m q ∈ K, jetValue j ⟨m q,p⟩ + h.Y (m q) = l • e q) ∧
    ∀ q, ∃ v, fderiv ℝ m q v = l • e q

theorem exterior_superposition (v : i.OnGraphs o l j f g a b d e)
    (u : ExteriorTrace l k (o.chart g) z) :
    i.OnGraphs o l (j + k) f g a b d (e + z) := by
  obtain ⟨t,r,s⟩ := v
  rw [← s] at u
  obtain ⟨h,fin,val,tan⟩ := u
  refine ⟨⟨t.R,t.z,t.S,t.w,t.U,t.V,t.F,t.G,sum_harmonic t.correction h,
    t.finite.add fin,t.dom,t.nested,t.inside,t.coreVac,t.shellVac,t.trace₁,t.trace₂,
    t.trace₃,?_,t.tangent₁,t.tangent₂,t.tangent₃,?_⟩,r,s⟩
  · intro q
    have p := (t.dom.outside (mem_range_self q)).2
    change (jetValue j ⟨_,p⟩ + jetValue k ⟨_,p⟩) + (t.correction.Y _ + h.Y _) = _
    rw [add_add_add_comm,t.trace₄,val q p,Pi.add_apply,smul_add]
  · intro q
    obtain ⟨x,hx⟩ := t.tangent₄ q
    obtain ⟨y,hy⟩ := tan q
    exact ⟨x+y,by rw [map_add,hx,hy,Pi.add_apply,smul_add]⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
