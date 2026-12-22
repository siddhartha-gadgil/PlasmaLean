/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLightModes

/-! # The finite outer spectral tests for a common magnetic wall -/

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

theorem Detects.continuous {i : CurvedFace} {G : Plane → ℂ} (g : i.Detects G) :
    Continuous G := by
  obtain ⟨A,B,a,b,e⟩ := g
  have c (F) (t : ClosedTest (range i.toTestFace.map) F) :
      Continuous (fun q => (inner ℝ (i.Y (i.toTestFace.map q)) (F (i.toTestFace.map q)) : ℂ)) := by
    obtain ⟨U,_,sub,cf,_⟩ := t
    exact Complex.continuous_ofReal.comp (i.ay.continuous.inner
      (cf.continuousOn.comp_continuous i.ak.continuous (fun q => sub (mem_range_self q))))
  rw [funext e]
  exact (c A a).add ((c B b).mul continuous_const)

def Sampling (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (S : Finset FaceMode) (B : ℝ) :=
  let ρ := i.density (i.normalSpeed Φ)
  ∃ T : FaceTest, (∀ φ, Continuous φ → T φ = i.observe Φ φ) ∧
    i.modes T = i.coefficients ρ ∧
    HasSum (fun k => ‖i.modes T k‖^2) (i.mass ρ) ∧
    (∀ φ, Continuous φ → ‖weightTest T i.speed φ‖^2 ≤ i.mass ρ * faceCost φ) ∧
    i.Low T B S

theorem sampling (i : CurvedFace) {ε : ℝ} (pe : 0 < ε) (S : Finset FaceMode) :
    ∃ V : Set Space, IsOpen V ∧ range i.toTestFace.map ⊆ V ∧
    ∀ D ⊆ V, IsCompact D → ∀ (v : ShellL2 D) (L : ℝ), 0 < L →
      ∀ Φ : ℝ → Space ≃ₜ Space, SmoothPath Φ → i.Action D v (L • i.Y) Φ →
      i.Sampling Φ S (ε * normalizeCost L (‖v‖^2)) := by
  obtain ⟨V,op,sub,mean,modes⟩ := i.light_modes pe S
  refine ⟨V,op,sub,?_⟩
  intro D hd cp v L pl Φ m act
  let ρ := i.density (i.normalSpeed Φ)
  have c : Continuous ρ := (Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
    (i.speed_continuous m)
  obtain ⟨T,a,_⟩ := density_test c
  have cw := i.speed_form.continuous
  have cp' : Continuous (i.weighted ρ) := c.mul cw
  have eq (φ : Plane → ℂ) (cf : Continuous φ) :
      weightTest T i.speed φ = faceMean (i.weighted ρ * φ) := by
    change T ((fun q => (i.speed q : ℂ))*φ) = _
    rw [a _ (cw.mul cf),← mul_assoc]
    rfl
  have em : i.modes T = i.coefficients ρ := funext fun k => eq _ (faceWave_diff k).continuous
  refine ⟨T,a,em,?_,?_,?_,?_⟩
  · rw [em]
    exact face_full cp'
  · intro φ cf
    rw [eq φ cf]
    exact face_cauchy cp' cf
  · rw [a _ cw]
    exact mean D hd cp v L pl Φ m act
  · intro k hk
    rw [a _ (i.wave_form k).continuous]
    exact modes k hk D hd cp v L pl Φ m act

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
