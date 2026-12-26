/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphVectorTraces
import PlasmaLean.Theory.Fields.CylAlgebra

/-! # Scaling normalized graph traces to physical amplitude -/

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

theorem scale_side {U D : Set Space} {B : Space → Space} (v : SideVacuum U D B)
    (s : D ⊆ U) (l : ℝ) : SideVacuum U D (l • B) := by
  have d (x) (m : x ∈ D) := (v.contDiffOn.contDiffAt
    (v.isOpen.mem_nhds (s m))).differentiableAt one_ne_zero
  refine ⟨v.isOpen,contDiffOn_const.smul v.contDiffOn,?_,?_⟩
  · intro x m
    rw [fieldDiv,fderiv_const_smul (d x m),CylAlgebra.divOp_smul,← fieldDiv,v.div_eq_zero x m,mul_zero]
  · intro x m
    rw [fieldCurl,fderiv_const_smul (d x m),curlOp_smul,← fieldCurl,v.curl_eq_zero x m,smul_zero]

def scale_harmonic {U : Set Space} (a : HarmonicSide U) (l : ℝ) : HarmonicSide U where
  u := l • a.u
  Y := l • a.Y
  cu := contDiff_const.smul a.cu
  cy := contDiff_const.smul a.cy
  decay := by simpa [Pi.smul_def] using a.decay.const_smul l
  grad x m v := by
    rw [fderiv_const_smul (a.cu.differentiable one_ne_zero x),smul_apply,a.grad x m,
      Pi.smul_apply,real_inner_smul_left,smul_eq_mul]
  harm x m := by
    rw [fieldDiv,fderiv_const_smul (a.cy.differentiable one_ne_zero x),CylAlgebra.divOp_smul,
      ← fieldDiv,a.harm x m,mul_zero]

theorem scale_graphs {K : Set Space} [CompactSpace ↥K] {n : ℕ} {j : Jet K n}
    {i o : CurvedFace} {f g : Label} {a b d e : Map3}
    (v : i.OnGraphs o 1 j f g a b d e) (l : ℝ) :
    i.OnGraphs o l (l • j) f g a b d e := by
  obtain ⟨t,u,w⟩ := v
  have ci := scale_side t.coreVac (subset_closure.trans t.dom.first) l
  have cg := scale_side t.shellVac (fun _ m =>
    t.dom.middle ⟨subset_closure m.1,mt (@subset_closure _ _ _ _) m.2⟩) l
  refine ⟨⟨t.R,t.z,t.S,t.w,t.U,t.V,l • t.F,l • t.G,scale_harmonic t.correction l,
    t.finite.const_smul l,t.dom,t.nested,t.inside,ci,cg,?_,?_,?_,?_,?_,?_,?_,?_⟩,u,w⟩
  · intro q
    rw [Pi.smul_apply,t.trace₁,one_smul]
  · intro q
    rw [Pi.smul_apply,t.trace₂,one_smul]
  · intro q
    rw [Pi.smul_apply,t.trace₃,one_smul]
  · intro q
    change l • jetValue j _ + l • t.correction.Y _ = _
    rw [← smul_add,t.trace₄,one_smul]
  · intro q
    obtain ⟨z,h⟩ := t.tangent₁ q
    exact ⟨l • z,by rw [map_smul,h,one_smul]⟩
  · intro q
    obtain ⟨z,h⟩ := t.tangent₂ q
    exact ⟨l • z,by rw [map_smul,h,one_smul]⟩
  · intro q
    obtain ⟨z,h⟩ := t.tangent₃ q
    exact ⟨l • z,by rw [map_smul,h,one_smul]⟩
  · intro q
    obtain ⟨z,h⟩ := t.tangent₄ q
    exact ⟨l • z,by rw [map_smul,h,one_smul]⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
