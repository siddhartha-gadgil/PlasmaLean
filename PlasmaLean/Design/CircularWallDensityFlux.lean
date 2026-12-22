/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDensity
public import PlasmaLean.Design.CircularWallParsevalFull

/-! # A concrete collar flux estimate implies the functional tests -/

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

def DensityFlux (ρ : Plane → ℂ) (K X : Map3) (C E D h : ℝ) :=
  ∀ U, (∀ z, fderiv ℝ K z (U z) = X z) →
    ∀ F : ℝ → Plane → ℂ, AnalyticOnNhd ℝ (Function.uncurry F) univ →
    (∀ r, FacePeriodic (F r)) →
    ‖faceMean (ρ * faceDir U (F 0))‖^2 ≤
      C * (E * (∫ r in (0:ℝ)..h, cylinderFirst F r) + D * faceFirst (F h))

theorem density_flux {ρ : Plane → ℂ} {K X : Map3} {C E D h : ℝ} {T : FaceTest}
    (ak : AnalyticOnNhd ℝ K univ) (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (ax : AnalyticOnNhd ℝ X univ) (act : ∀ φ, Continuous φ → T φ = faceMean (ρ*φ))
    (flux : DensityFlux ρ K X C E D h) : PhysicalTest T K X C E D h := by
  intro U u F af per
  obtain ⟨V,av,dv⟩ := wall_components ak imm ax (fun z => ⟨U z,u z⟩)
  have e : U = V := funext fun z => imm z ((u z).trans (dv z).symm)
  have cu : Continuous U := e.symm ▸ av.continuous
  have d := (smooth_face (F := F) af.contDiff 0).continuous_fderiv one_ne_zero
  rw [act (faceDir U (F 0)) (d.clm_apply cu)]
  exact flux U u F af per

def ClockFace.weighted (f : ClockFace) (ρ : Plane → ℂ) :=
  fun q => ρ q * (f.speed q : ℂ)

def ClockFace.mass (f : ClockFace) (ρ : Plane → ℂ) := faceCost (f.weighted ρ)

def ClockFace.Density (f : ClockFace) (ρ : Plane → ℂ) (C E F r : ℝ) :=
  let K := f.toTestFace.map
  Continuous ρ ∧
    (DensityFlux ρ K (f.X ∘ K) C E F r ∨ ∃ s : ℝ, 0 < s ∧ DensityFlux ρ K (f.X ∘ K) C E 0 s) ∧
    DensityFlux ρ K (f.Y ∘ K) C E F r ∧ ‖faceMean (f.weighted ρ)‖^2 ≤ C*(r*E+F)

def ClockFace.coefficients (f : ClockFace) (ρ : Plane → ℂ) (k : FaceMode) :=
  faceMean (f.weighted ρ * faceWave k)

theorem ClockFace.density {f : ClockFace} {ρ : Plane → ℂ} {C E F r : ℝ}
    (h : f.Density ρ C E F r) :
    0 ≤ f.mass ρ ∧ ∃ T : FaceTest,
      f.Thin T C E (f.mass ρ) F r ∧ f.modes T = f.coefficients ρ := by
  obtain ⟨c,inner,outer,mean⟩ := h
  obtain ⟨T,act,_⟩ := density_test c
  have cw : Continuous (fun q => (f.speed q : ℂ)) := Complex.continuous_ofReal.comp f.an.continuous
  have cp : Continuous (f.weighted ρ) := c.mul cw
  have eq (φ : Plane → ℂ) (cf : Continuous φ) :
      weightTest T f.speed φ = faceMean (f.weighted ρ * φ) := by
    change T ((fun q => (f.speed q : ℂ))*φ) = _
    rw [act _ (cw.mul cf),← mul_assoc]
    rfl
  have modes : f.modes T = f.coefficients ρ := funext fun k => eq _ (faceWave_diff k).continuous
  refine ⟨faceCost_nonneg cp,T,⟨⟨?_,?_,?_,density_flux f.ak f.emb.immersion f.ay act outer⟩,
    ?_⟩,modes⟩
  · change HasSum (fun k => ‖f.modes T k‖^2) _
    rw [modes]
    exact face_full cp
  · intro φ cf
    rw [eq φ cf]
    exact face_cauchy cp cf
  · rcases inner with h|⟨s,ps,h⟩
    · exact Or.inl (density_flux f.ak f.emb.immersion f.ax act h)
    · exact Or.inr ⟨s,ps,density_flux f.ak f.emb.immersion f.ax act h⟩
  · rw [act _ cw]
    exact mean

end Persist

end PlasmaLean.Circular.Construction.Flow
