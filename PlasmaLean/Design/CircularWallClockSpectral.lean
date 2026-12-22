/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockSymbol

/-! # Recover both weighted derivative estimates and the finite tests -/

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

def ClockFace.Low (f : ClockFace) (T : FaceTest) (A : ℝ) (S : Finset FaceMode) :=
  ‖T (fun z => (f.speed z : ℂ))‖^2 ≤ A ∧ ∀ k ∈ S,
    ‖T (faceDir (fun z => f.speed z • (f.ω,1)) (faceWave k))‖^2 ≤ A

def ClockFace.modes (f : ClockFace) (T : FaceTest) (k : FaceMode) :=
  weightTest T f.speed (faceWave k)

theorem ClockFace.spectral (f : ClockFace) {C : ℝ} (pc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : FaceTest) (E D F r A : ℝ) (S : Finset FaceMode),
    0 ≤ E → 0 ≤ D → 0 ≤ F → 0 < r →
    f.Tests T C E D F r → f.Low T A S →
    TestedModes (f.modes T) f.ω D (K*(E+F/r+D)) A S := by
  obtain ⟨a,pa,x⟩ := f.symbol pc (1,0)
  obtain ⟨b,pb,y⟩ := f.symbol pc (0,1)
  refine ⟨a+b,by positivity,?_⟩
  intro T E D F r A S pe pd pf pr h low
  refine ⟨h.1,?_,?_,low_symbol (clock_low low.1 low.2)⟩
  · intro s g
    have u := x T E D F r pe pd pf pr h s g
    simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,add_zero] at u
    apply u.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right pb.le) (by positivity)) (faceBudget_nonneg s g)
  · intro s g
    have u := y T E D F r pe pd pf pr h s g
    simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,zero_add] at u
    apply u.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left pa.le) (by positivity)) (faceBudget_nonneg s g)

end Persist

end PlasmaLean.Circular.Construction.Flow
