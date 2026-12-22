/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockFace

/-! # Weighted high-frequency tests in physical field directions -/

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

def ClockFace.Tests (f : ClockFace) (T : FaceTest) (C E D F r : ℝ) :=
  let K := f.toTestFace.map
  HasSum (fun k => ‖weightTest T f.speed (faceWave k)‖^2) D ∧
  (∀ φ, Continuous φ → ‖weightTest T f.speed φ‖^2 ≤ D*faceCost φ) ∧
  (PhysicalTest T K (f.X ∘ K) C E F r ∨
    ∃ s : ℝ, 0 < s ∧ PhysicalTest T K (f.X ∘ K) C E 0 s) ∧ PhysicalTest T K (f.Y ∘ K) C E F r

theorem ClockFace.symbol (f : ClockFace) {C : ℝ} (pc : 0 < C) (w : Plane) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : FaceTest) (E D F r : ℝ), 0 ≤ E → 0 ≤ D → 0 ≤ F → 0 < r →
    f.Tests T C E D F r →
    ModeTests (fun k => ((k.1:ℂ)*w.1+(k.2:ℂ)*w.2)*weightTest T f.speed (faceWave k))
      (K*(E+F/r+D)) := by
  obtain ⟨U,V,a,b,du,dv,aa,ab,rep,per,_⟩ := f.frame.extensions f.emb w
  obtain ⟨ua,pa,ea⟩ := f.coeff aa (fun d e q => (per d e q).1)
  obtain ⟨ub,pb,eb⟩ := f.coeff ab (fun d e q => (per d e q).2)
  obtain ⟨ca,M,pm,ma⟩ := frame_lower f.emb f.ak f.ax du ua pa
  obtain ⟨cb,N,pn,mb⟩ := frame_lower f.emb f.ak f.ay dv ub pb
  obtain ⟨A,pA,ta⟩ := ea.test
  obtain ⟨B,pB,tb⟩ := eb.test
  have repl (z) : (f.speed*a) z • U z + (f.speed*b) z • V z = f.speed z • w := by
    rw [Pi.mul_apply,Pi.mul_apply,mul_smul,mul_smul,← smul_add,rep]
  refine ⟨3*(C*A+C*B+f.lower⁻¹^2*(M+N)^2),by positivity,?_⟩
  rintro T E D F r pe pd pf pr ⟨_,dual,testX,testY⟩ S g
  have rem := test_remainder (by positivity) (f.dual pd dual) (ca.add cb)
    (fun z => (abs_add_le _ _).trans (add_le_add (ma z) (mb z))) S g
  rw [mul_assoc D] at rem
  rw [← face_symbol,clock_tests ua ub repl T _ (facePoly_diff S g)]
  refine three_flux_terms (by positivity : 0 ≤ E+F/r) pd (mul_pos pc pA).le (mul_pos pc pB).le
    (by positivity : 0 ≤ f.lower⁻¹^2*(M+N)^2) (faceBudget_nonneg S g)
    ?_ (tb pc.le pe pf pr (testY V dv) S g) rem
  rcases testX with test|⟨s,ps,test⟩
  · exact ta pc.le pe pf pr (test U du) S g
  have le := ta pc.le pe le_rfl ps (test U du) S g
  rw [zero_div,add_zero] at le
  exact le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (div_nonneg pf pr.le)) (mul_pos pc pA).le) (faceBudget_nonneg S g))

end Persist

end PlasmaLean.Circular.Construction.Flow
