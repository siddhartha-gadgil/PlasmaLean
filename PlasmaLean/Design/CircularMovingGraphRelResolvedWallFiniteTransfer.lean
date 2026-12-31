/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteData
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSphere
public import PlasmaLean.Design.CircularMovingGraphLocalEnergy

/-! # Ray estimates for a smooth launch on a finite time interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval


open MaxwellGroup.Kirchhoff Stress Real
namespace FixedWave

variable {A B : Space → Space} {C D t T : ℝ} {U : MaxwellGroup.State}

/-- Compact probes turn the distributional curl into the classical curl. -/
theorem curl_transfer (a : ContDiff ℝ 1 A) (k : HasCompactSupport A) (b : ContDiff ℝ 1 B) :
    (∫ x, ⟪B x, fieldCurl A x⟫) = ∫ x, ⟪fieldCurl B x,A x⟫ := by
  let Y := fun y => cross (A y) (B y)
  obtain ⟨cy,ky⟩ := LocalEnergy.compact_cross a k (subset_univ _) isOpen_univ b.contDiffOn
  have e : (fun x => ⟪B x, fieldCurl A x⟫) =
      fun x => fieldDiv Y x + ⟪fieldCurl B x,A x⟫ := by
    funext x
    have h := crossBilinear.hasFDerivAt_of_bilinear
      (a.differentiable one_ne_zero x).hasFDerivAt
      (b.differentiable one_ne_zero x).hasFDerivAt
    change _ = fieldDiv (fun y => crossBilinear (A y) (B y)) x + _
    rw [fieldDiv,h.fderiv]
    simp [divOp,fieldCurl,curlOp,PiLp.inner_apply,Fin.sum_univ_three,crossBilinear_apply,
      cross,crossProduct]
    ring
  have i : Integrable (fun x => ⟪fieldCurl B x,A x⟫) volume := by
    have c : Continuous (fieldCurl B) := by
      have eq : fieldCurl B = curlCLM ∘ fderiv ℝ B := by
        funext z
        rw [fieldCurl,Forms.curlOp_eq_curl]
        rfl
      rw [eq]
      exact curlCLM.continuous.comp (b.continuous_fderiv one_ne_zero)
    refine (c.inner a.continuous).integrable_of_hasCompactSupport (k.mono ?_)
    intro x hx z
    exact hx (by simp [show A x = 0 from z])
  have j : Integrable (fieldDiv Y) := integrable_fieldDiv (Y:=Y) cy ky.isCompact
    (fun _ h => image_eq_zero_of_notMem_tsupport h)
  have z : (∫ x, fieldDiv Y x) = 0 := integral_fieldDiv_eq_zero cy ky
  rw [e,integral_add j i,z,zero_add]

/-- Integration by parts in the direction of one Kirchhoff ray. -/
theorem ray_transfer (a : ContDiff ℝ 1 A) (k : HasCompactSupport A) (b : ContDiff ℝ 1 B)
    (t : ℝ) (v : Space) :
    (∫ x, ⟪B x,A x - t • fderiv ℝ A x v⟫) =
      ∫ x, ⟪B x + t • fderiv ℝ B x v,A x⟫ := by
  have cy := Sheet.flowProbe_smooth b a v
  have ky : HasCompactSupport (Sheet.flowProbe B A v) := by
    refine k.mono ?_
    intro x hx z
    exact hx (by simp [Sheet.flowProbe,show A x = 0 from z])
  have e : (fun x => ⟪B x,A x - t • fderiv ℝ A x v⟫) =
      fun x => ⟪B x + t • fderiv ℝ B x v,A x⟫ - t * fieldDiv (Sheet.flowProbe B A v) x := by
    funext x
    rw [Sheet.flowProbe_div b a,Sheet.directional,inner_sub_right,real_inner_smul_right,
      inner_add_left,real_inner_smul_left]
    ring
  have i : Integrable (fun x => ⟪B x + t • fderiv ℝ B x v,A x⟫) volume := by
    have c : Continuous (fun x => B x + t • fderiv ℝ B x v) :=
      b.continuous.add ((continuous_const (y:=t)).smul
        ((b.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y:=v))))
    refine (c.inner a.continuous).integrable_of_hasCompactSupport (k.mono ?_)
    intro x hx z
    exact hx (by simp [show A x = 0 from z])
  rw [e,integral_sub i ((integrable_fieldDiv cy ky.isCompact
    (fun _ h => image_eq_zero_of_notMem_tsupport h)).const_mul t),
    integral_const_mul,integral_fieldDiv_eq_zero cy ky,mul_zero,sub_zero]

end FixedWave
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
