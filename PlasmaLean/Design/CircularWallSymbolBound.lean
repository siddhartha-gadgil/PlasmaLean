/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFlux
public import PlasmaLean.Design.CircularWallLower

/-! # Fourier control from the two one-sided collar inequalities -/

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

theorem three_flux_terms {a b c : ℂ} {A B D X Y Z : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (pa : 0 ≤ A) (pb : 0 ≤ B) (pd : 0 ≤ D)
    (pz : 0 ≤ Z) (u : ‖a‖^2 ≤ A*X*Z) (v : ‖b‖^2 ≤ B*X*Z)
    (w : ‖c‖^2 ≤ Y*D*Z) :
    ‖a+b-c‖^2 ≤ 3*(A+B+D)*(X+Y)*Z := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (a+b) c).trans
    (add_le_add_left (norm_add_le a b) _)) 2
  apply h.trans
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖),
    show 0 ≤ (A+B)*Y*Z by positivity,show 0 ≤ D*X*Z by positivity]

def PhysicalTest (T : FaceTest) (K X : Map3) (C E F h : ℝ) :=
  ∀ U, (∀ z, fderiv ℝ K z (U z) = X z) → CollarFlux T U C E F h

theorem WallFrame.symbol {R z : ℝ → ℝ → ℝ} {X Y : Space → Space} {C : ℝ}
    (h : WallFrame (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z))
    (emb : EmbeddedTorus R z) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (ax : AnalyticOnNhd ℝ (X ∘ torusMap R z) univ)
    (ay : AnalyticOnNhd ℝ (Y ∘ torusMap R z) univ) (pc : 0 < C) (w : Plane) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : FaceTest) (E D F r : ℝ), 0 ≤ E → 0 ≤ D → 0 ≤ F → 0 < r →
    (∀ φ, Continuous φ → ‖T φ‖^2 ≤ D*faceCost φ) →
    PhysicalTest T (torusMap R z) (X ∘ torusMap R z) C E F r →
    PhysicalTest T (torusMap R z) (Y ∘ torusMap R z) C E F r →
    ModeTests (fun k => ((k.1:ℂ)*w.1+(k.2:ℂ)*w.2)*T (faceWave k)) (K*(E+F/r+D)) := by
  obtain ⟨U,V,a,b,du,dv,aa,ab,rep,per,ea,eb⟩ := h.extensions emb w
  obtain ⟨ca,M,pm,ma⟩ := frame_lower emb ak ax du aa (fun d e q => (per d e q).1)
  obtain ⟨cb,N,pn,mb⟩ := frame_lower emb ak ay dv ab (fun d e q => (per d e q).2)
  obtain ⟨A,pa,ta⟩ := ea.test
  obtain ⟨B,pb,tb⟩ := eb.test
  refine ⟨3*(C*A+C*B+(M+N)^2),by positivity,?_⟩
  intro T E D F r pe pd pf pr dual testX testY S g
  have rem := test_remainder pd dual (ca.add cb) (fun z => (abs_add_le _ _).trans
    (add_le_add (ma z) (mb z))) S g
  rw [← face_symbol,complex_tests aa ab rep T _ (facePoly_diff S g)]
  exact three_flux_terms (by positivity : 0 ≤ E+F/r) pd (mul_pos pc pa).le (mul_pos pc pb).le
    (sq_nonneg _) (faceBudget_nonneg S g) (ta pc.le pe pf pr (testX U du) S g)
    (tb pc.le pe pf pr (testY V dv) S g) rem

end Persist

end PlasmaLean.Circular.Construction.Flow
