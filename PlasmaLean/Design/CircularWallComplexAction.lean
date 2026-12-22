/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRealAction

/-! # Physical flux and the weighted Fourier functional -/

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

namespace CurvedFace

def observe (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (G : Plane → ℂ) :=
  faceMean (i.density (i.normalSpeed Φ) * G)

def response (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (L : ℝ) (A : Space → Space) :=
  i.surfaceRate Φ (fun x => inner ℝ ((L • i.Y) x) (A x))

theorem complex_action (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (m : SmoothPath Φ)
    {G : Plane → ℂ} {A B : Space → Space} (a : ClosedTest (range i.toTestFace.map) A)
    (b : ClosedTest (range i.toTestFace.map) B)
    (e : ∀ q, G q = (inner ℝ (i.Y (i.toTestFace.map q)) (A (i.toTestFace.map q)) : ℝ) +
      (inner ℝ (i.Y (i.toTestFace.map q)) (B (i.toTestFace.map q)) : ℝ) * Complex.I)
    (L : ℝ) :
    L^2 * ‖i.observe Φ G‖^2 = (((2*π)⁻¹)^2)^2 *
      ((i.response Φ L A)^2 + (i.response Φ L B)^2) := by
  let P := fun (F : Space → Space) x => inner ℝ (i.Y x) (F x)
  let R := fun F q => i.density (i.normalSpeed Φ) q * (P F (i.toTestFace.map q) : ℂ)
  have aux (F) (t : ClosedTest (range i.toTestFace.map) F) :
      Continuous (R F) ∧ faceMean (R F) =
      ((((2*π)⁻¹)^2 * i.surfaceRate Φ (P F) : ℝ) : ℂ) := by
    obtain ⟨U,_,sub,c,_⟩ := t
    have cp : Continuous (P F ∘ i.toTestFace.map) := i.ay.continuous.inner
      (c.continuousOn.comp_continuous i.ak.continuous (fun q => sub (mem_range_self q)))
    exact ⟨((Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
      (i.speed_continuous m)).mul (Complex.continuous_ofReal.comp cp),i.real_action m cp⟩
  have scale (F) : i.response Φ L F = L * i.surfaceRate Φ (P F) := by
    unfold response surfaceRate P
    rw [← integral_const_mul]
    simp only [Pi.smul_apply,real_inner_smul_left]
    congr 1
    funext q
    ring
  have eq : i.density (i.normalSpeed Φ) * G = R A + fun q => Complex.I * R B q := by
    funext q
    simp only [R,P,Pi.mul_apply,Pi.add_apply,e]
    ring
  obtain ⟨ca,ea⟩ := aux A a
  obtain ⟨cb,eb⟩ := aux B b
  rw [observe,eq,faceMean_add (G := fun q => Complex.I * R B q) ca (continuous_const.mul cb),faceMean_mul,ea,eb,scale,scale,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
