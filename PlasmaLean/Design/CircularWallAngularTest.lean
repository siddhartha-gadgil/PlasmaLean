/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallZeroPrimitive
public import PlasmaLean.Design.CircularWallCutVariance

/-! # Cut tests from a single angular coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem BoxFlux.angular_test {h : ℝ} {W : BoxPoint → BoxPoint} (w : BoxFlux h W)
    {g : ℝ → ℝ} (cg : ContinuousOn g (Icc 0 (2*π))) (l : g 0 = 0) (r : g (2*π) = 0)
    (z : (∫ x in Icc 0 (2*π), g x) = 0) :
    (∫ p in cutBox h, g p.2.1 * (W p).2.1) = 0 ∧
    (∫ p in cutBox h, g p.2.2 * (W p).2.2) = 0 := by
  obtain ⟨u,per,cu,du⟩ := zero_primitive cg l r z
  have test (A : BoxPoint →L[ℝ] ℝ) (ha : Angles (u ∘ A))
      (mem : MapsTo A (cutBox h) (Icc 0 (2*π))) :
      (∫ p in cutBox h, g (A p) * A (W p)) = 0 := by
    rw [← w.test _ ha (fun _ _ => (cu.comp A.contDiff).contDiffAt)]
    apply setIntegral_congr_fun (compact_cutBox h).measurableSet
    intro p hp
    dsimp only
    rw [fderiv_comp p (cu.differentiable one_ne_zero _) A.differentiableAt,
      A.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,(cu.differentiable one_ne_zero (A p)).hasDerivAt.hasFDerivAt.fderiv,du _ (mem hp)]
    simp [mul_comm]
  let S := ContinuousLinearMap.snd ℝ ℝ Plane
  constructor
  · exact test ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp S)
      ⟨fun _ x _ => per x,fun _ _ _ => rfl⟩ (fun _ hp => hp.2.1)
  · exact test ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp S)
      ⟨fun _ _ _ => rfl,fun _ _ y => per y⟩ (fun _ hp => hp.2.2)

end Persist

end PlasmaLean.Circular.Construction.Flow
