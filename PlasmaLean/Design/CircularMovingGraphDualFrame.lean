/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphDual

/-! # Differentiable dual frames for traces on moving surfaces -/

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


variable {s : ℕ} (hs : 4 ≤ s)


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem dual_frame (i : CurvedFace) (A B : X → VectorModes)
    (ca : ContDiffAt ℝ 1 A 0) (cb : ContDiffAt ℝ 1 B 0)
    (a0 : ∀ q, vectorEval hs q (A 0) = fderiv ℝ i.toTestFace.map q (1,0))
    (b0 : ∀ q, vectorEval hs q (B 0) = fderiv ℝ i.toTestFace.map q (0,1)) :
    ∃ D E : X → VectorModes, ContDiffAt ℝ 1 D 0 ∧ ContDiffAt ℝ 1 E 0 ∧
      ∀ᶠ x in 𝓝 (0 : X), ∀ q : Plane, ∀ L : Plane →L[ℝ] Space,
      L (1,0) = vectorEval hs q (A x) → L (0,1) = vectorEval hs q (B x) →
      ∀ v, ⟪L v,L (1,0)⟫ • vectorEval hs q (D x) +
        ⟪L v,L (0,1)⟫ • vectorEval hs q (E x) = L v := by
  let a := fun x => vectorDot hs (A x) (A x)
  let b := fun x => vectorDot hs (A x) (B x)
  let c := fun x => vectorDot hs (B x) (B x)
  let d := fun x => spectral_mul hs (a x) (c x) - spectral_mul hs (b x) (b x)
  have u : ContDiffAt ℝ 1 a 0 := smooth_dot hs ca ca
  have v : ContDiffAt ℝ 1 b 0 := smooth_dot hs ca cb
  have w : ContDiffAt ℝ 1 c 0 := smooth_dot hs cb cb
  have cd : ContDiffAt ℝ 1 d 0 := (smooth_product hs u w).sub (smooth_product hs v v)
  have eq (q) : evaluate hs q (d 0) = i.area q ^ 2 := by
    simp only [d,a,b,c,map_sub,spectral_mul_apply,modeDot_eval,a0,b0]
    have e := Real.sq_sqrt (surface_gram_pos (i.emb.immersion q)).le
    rw [← pow_two]
    exact e.symm
  obtain ⟨r,cr,inv⟩ := smooth_reciprocal hs cd (gram_unit i hs _ eq)
  refine ⟨_,_,smooth_scale hs cr ((smooth_scale hs w ca).sub (smooth_scale hs v cb)),
    smooth_scale hs cr ((smooth_scale hs u cb).sub (smooth_scale hs v ca)),?_⟩
  filter_upwards [inv] with x hx q L h₁ h₂ z
  have t := hx q
  simp only [d,a,b,c,map_sub,spectral_mul_apply,modeDot_eval] at t
  simp only [a,b,c,modeScale_eval,map_sub,modeDot_eval,h₁,h₂]
  exact tangent_reconstruct L z _ _ _ h₁ h₂ t

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
