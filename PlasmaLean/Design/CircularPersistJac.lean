/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistTrack
public import PlasmaLean.Design.CircularPersistLinear

/-! # Differentiating the launch with respect to both transverse coordinates -/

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

theorem jac {F : ℝ → Plane → Plane} {T r K : ℝ} {X : Plane → ℝ → Plane} {z : Plane}
    (pt : 0 ≤ T) (pr : 0 < r) (pk : 0 < K) (b : LocalBounds F T r K)
    (tr : ∀ᶠ y in 𝓝 z, Tracks X F y T (r/2)) :
    ∃ J : ℝ → Plane →L[ℝ] Plane, J 0 = ContinuousLinearMap.id ℝ Plane ∧
      (∀ t ∈ Icc (-T) T, HasDerivAt J ((fderiv ℝ (F t) (X z t)).comp (J t)) t) ∧
      HasFDerivAt (fun y => X y T) (J T) z := by
  have sol := tr.self_of_nhds
  have sm (t) (ht : t ∈ Icc (-T) T) :=
    (b.1 t ht (X z t) (by simpa using ((sol.2 t ht).2.trans (half_lt_self pr)).le)).1
  let A := fun t => fderiv ℝ (F t) (X z t)
  have eq (t) (ht : t ∈ Icc (-T) T) : A t =
      (fderiv ℝ (Function.uncurry F) (t,X z t)).comp (ContinuousLinearMap.inr ℝ ℝ Plane) := by
    have line : HasFDerivAt (fun x : Plane => (t,x))
        (ContinuousLinearMap.inr ℝ ℝ Plane) (X z t) :=
      (hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)
    exact (((sm t ht).differentiableAt one_ne_zero).hasFDerivAt.comp _ line).fderiv
  have ca : ContinuousOn A (Icc (-T) T) := by
    refine ContinuousOn.congr (f := fun t =>
      (fderiv ℝ (Function.uncurry F) (t,X z t)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) ?_ eq
    intro t ht
    have c : ContinuousAt (fun s => (s,X z s)) t :=
      continuousAt_id.prodMk (sol.2 t ht).1.continuousAt
    exact (((sm t ht).continuousAt_fderiv one_ne_zero).comp (f := fun s => (s,X z s)) (x := t) c |>.clm_comp
      (continuousAt_const (y := ContinuousLinearMap.inr ℝ ℝ Plane))).continuousWithinAt
  obtain ⟨J,j,d⟩ := FlowVariation.fundamental pt ca
  refine ⟨J,j,d,?_⟩
  apply FlowVariation.launch_derivative_at (F := F) (X := X) pt pr pk.le b.2 tr sm j _
    (fun t ht => (d t ht).continuousAt.continuousWithinAt) T (right_mem_Icc.mpr (neg_le_self pt))
  intro t ht x
  have e := (d t ht).clm_apply (hasDerivAt_const t x)
  rw [eq t ht] at e
  simpa using e

end Persist

end PlasmaLean.Circular.Construction.Flow
