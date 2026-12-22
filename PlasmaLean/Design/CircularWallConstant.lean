/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockEnergy

/-! # Energy of a Fourier character extended constantly across the collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

theorem constant_wave (k : FaceMode) :
    AnalyticOnNhd ℝ (fun p : ℝ × Plane => faceWave k p.2) univ ∧
    FacePeriodic (faceWave k) ∧ faceFirst (faceWave k) = halfWeight k ^ 2 ∧
    ∀ h : ℝ, (∫ r in (0:ℝ)..h, cylinderFirst (fun _ => faceWave k) r) =
      h * halfWeight k ^ 2 := by
  have single : facePoly {k} (fun _ => 1) = faceWave k := by
    funext z
    simp [facePoly]
  have first := face_first {k} (fun _ => 1) 0
  rw [extension_zero,single] at first
  simp [sliceBudget,damp] at first
  refine ⟨?_,single ▸ polynomial_periodic {k} (fun _ => 1),first,?_⟩
  · intro p _
    unfold faceWave CoilControl.Newton.wave embedPoint
    simp only [phaseK_apply,← Complex.ofRealCLM_apply]
    apply ContDiffAt.analyticAt
    fun_prop
  intro h
  have e (r : ℝ) : cylinderFirst (fun _ => faceWave k) r = halfWeight k ^ 2 := by
    simp [cylinderFirst,first,faceCost,faceMean]
  simp [e]

end Persist

end PlasmaLean.Circular.Construction.Flow
