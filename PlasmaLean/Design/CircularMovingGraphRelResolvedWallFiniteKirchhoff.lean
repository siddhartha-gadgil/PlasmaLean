/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteProbe

/-! # Kirchhoff estimates without a lower bound on geometric size -/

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

/-- Both freely propagated observations are controlled without requiring the
time of flight to be short relative to any geometric scale. -/
theorem free_bound (b : ContDiff ℝ 1 B)
    (u : ∀ᵐ x, U x = magnetic (B x))
    (z : WeakSolenoidal univ B)
    (b₀ : ∀ x, ‖B x‖ ≤ C) (b₁ : ∀ x, ‖fderiv ℝ B x‖ ≤ D) (p : 0 ≤ T) :
    LaunchCap.FreeEstimate (C + T * (1 + ‖curlCLM‖) * D) T U := by
  have pc := (norm_nonneg _).trans (b₀ 0)
  have pd := (norm_nonneg _).trans (b₁ 0)
  intro k h m s hs y
  have ps := hs.1
  have pos : 0 ≤ C + T * (1 + ‖curlCLM‖) * D := by positivity
  constructor
  · apply from_unit pos
    intro e ne
    let A := fun x => k.f (x-y) • e
    have c : ContDiff ℝ 1 A :=
      ((k.smooth.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).smul contDiff_const
    have a : HasCompactSupport A := (k.compact.comp_homeomorph (Homeomorph.subRight y)).smul_right
    rw [Sheet.read_probe,electric_test u c a,div_eq_mul_one_div s,mul_assoc,norm_mul,
      Real.norm_of_nonneg ps]
    have q : s * (‖curlCLM‖ * D) ≤ C + T * (1 + ‖curlCLM‖) * D := by
      rw [← mul_assoc]
      exact le_add_of_nonneg_of_le pc
        (mul_le_mul_of_nonneg_right (mul_le_mul hs.2 (le_add_of_nonneg_left zero_le_one)
          (norm_nonneg curlCLM) p) pd)
    refine le_trans (mul_le_mul_of_nonneg_left (sphere ?_) ps) q
    intro θ
    let x := s • (θ:Space)
    have c' : ContDiff ℝ 1 (fun a => A (a-x)) := c.comp (contDiff_id.sub contDiff_const)
    have a' : HasCompactSupport (fun a => A (a-x)) := a.comp_homeomorph (Homeomorph.subRight x)
    have h₁ : (fun z => fieldCurl A (z-x)) = fieldCurl (fun a => A (a-x)) := by
      funext z
      rw [fieldCurl,fieldCurl,gradient_shift c]
    change ‖∫ z, ⟪B z,(fun z => fieldCurl A (z-x)) z⟫‖ ≤ _
    rw [h₁,curl_transfer c' a' b]
    apply average m ne
    intro z
    rw [fieldCurl,Forms.curlOp_eq_curl]
    exact (curlCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b₁ z) (norm_nonneg _))
  · apply from_unit pos
    intro e ne
    let A := fun x => k.f (x-y) • e
    have c : ContDiff ℝ ∞ A :=
      (k.smooth.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
    have a : HasCompactSupport A := (k.compact.comp_homeomorph (Homeomorph.subRight y)).smul_right
    rw [Sheet.read_magnetic_probe,magnetic_test (magnetic_divergence z u) u c a]
    apply sphere
    intro θ
    let x := s • (θ:Space)
    have c₁ : ContDiff ℝ 1 A := c.of_le (by simp)
    have c' : ContDiff ℝ 1 (fun a => A (a-x)) := c₁.comp (contDiff_id.sub contDiff_const)
    have a' : HasCompactSupport (fun a => A (a-x)) := a.comp_homeomorph (Homeomorph.subRight x)
    have g := ray_transfer c' a' b s (θ:Space)
    simp_rw [gradient_shift c₁] at g
    rw [g]
    apply average m ne
    intro z
    refine (norm_add_le _ _).trans (add_le_add (b₀ z) ?_)
    rw [norm_smul,Real.norm_of_nonneg ps]
    have u₁ : ‖(θ:Space)‖ = 1 := by simp [Ray]
    have j := (fderiv ℝ B z).le_opNorm (θ:Space)
    rw [u₁,mul_one] at j
    exact mul_le_mul (hs.2.trans (le_mul_of_one_le_right p (le_add_of_nonneg_right
      (norm_nonneg curlCLM)))) (j.trans (b₁ _)) (norm_nonneg _) (by positivity)

end FixedWave
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
