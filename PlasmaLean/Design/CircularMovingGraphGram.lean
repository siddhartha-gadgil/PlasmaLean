/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSharpIncident

/-! # Inversion of the Gram determinant on the spectral trace space -/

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

theorem spectral_unit {s : ℕ} (hs : 4 ≤ s) (d u : ScalarModes)
    (h : ∀ q, evaluate hs q d * evaluate hs q u = 1) :
    (spectral_mul hs d).IsInvertible := by
  let M := spectral_mul hs
  have l : Function.LeftInverse (M u) (M d) := by
    intro x
    apply synthesis_injective hs
    funext q
    change evaluate hs q (spectral_mul hs u (spectral_mul hs d x)) = evaluate hs q x
    rw [spectral_mul_apply,spectral_mul_apply,← mul_assoc,mul_comm _ (evaluate hs q d),h,one_mul]
  have r : Function.RightInverse (M u) (M d) := by
    intro x
    apply synthesis_injective hs
    funext q
    change evaluate hs q (spectral_mul hs d (spectral_mul hs u x)) = evaluate hs q x
    rw [spectral_mul_apply,spectral_mul_apply,← mul_assoc,h,one_mul]
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap (M d) (M u)
    (ContinuousLinearMap.ext r) (ContinuousLinearMap.ext l),rfl⟩

theorem gram_unit (i : CurvedFace) {s : ℕ} (hs : 4 ≤ s) (d : ScalarModes)
    (h : ∀ q, evaluate hs q d = i.area q ^ 2) : (spectral_mul hs d).IsInvertible := by
  obtain ⟨u,e⟩ := synthesis_inversion hs (i.inv_area_smooth (n := ∞)).continuous i.inv_area_periodic
    (realLoad_summable s i.inv_area_smooth i.inv_area_periodic)
  apply spectral_unit hs d (spectral_mul hs u u)
  intro q
  have v : evaluate hs q u = (i.area q)⁻¹ := congrFun e q
  rw [h,spectral_mul_apply,v,← pow_two,inv_pow,mul_inv_cancel₀]
  exact pow_ne_zero _ (jac_positive i.toClockFace q).ne'

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem smooth_reciprocal {s : ℕ} (hs : 4 ≤ s) {d : X → ScalarModes}
    (c : ContDiffAt ℝ 1 d 0) (inv : (spectral_mul hs (d 0)).IsInvertible) :
    ∃ u : X → ScalarModes, ContDiffAt ℝ 1 u 0 ∧
      ∀ᶠ x in 𝓝 (0 : X), ∀ q, evaluate hs q (d x) * evaluate hs q (u x) = 1 := by
  obtain ⟨a,e⟩ := has_one hs
  let M := fun x => spectral_mul hs (d x)
  have m : ContDiffAt ℝ 1 M 0 := (spectral_mul hs).contDiff.contDiffAt.comp 0 c
  refine ⟨fun x => (M x).inverse a,((inv.contDiffAt_map_inverse (n := 1)).comp
    (f := M) 0 m).clm_apply contDiffAt_const,?_⟩
  filter_upwards [m.continuousAt.eventually inv.eventually_nhds] with x hx q
  rw [← spectral_mul_apply,show spectral_mul hs (d x) = M x from rfl,
    hx.self_apply_inverse]
  exact congrFun e q

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
