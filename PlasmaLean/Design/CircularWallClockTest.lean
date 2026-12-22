/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallStraightEndpoints

/-! # Mean and directional flux in the exterior clock -/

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

def weightTest (T : FaceTest) (w : Label) : FaceTest where
  toFun φ := T (fun z => (w z : ℂ)*φ z)
  map_add' φ ψ := by
    rw [← map_add]
    apply congrArg T
    funext z
    simp [mul_add]
  map_smul' c φ := by
    simp only [RingHom.id_apply,← map_smul]
    apply congrArg T
    ext z
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem clock_low {T : FaceTest} {w : Label} {x A : ℝ} {S : Finset FaceMode}
    (mean : ‖T (fun z => (w z : ℂ))‖^2 ≤ A)
    (wave : ∀ k ∈ S, ‖T (faceDir (fun z => w z • (x,1)) (faceWave k))‖^2 ≤ A) :
    LowTests (weightTest T w) x A S := by
  refine ⟨by simpa [weightTest] using mean,?_⟩
  intro k hk
  have e : weightTest T w (faceDx (faceWave k) (x,1)) =
      T (faceDir (fun z => w z • (x,1)) (faceWave k)) := by
    change T _ = T _
    apply congrArg T
    funext z
    simp only [faceDx,faceDir,map_smul,Complex.real_smul]
  rw [e]
  exact wave k hk

end Persist

end PlasmaLean.Circular.Construction.Flow
