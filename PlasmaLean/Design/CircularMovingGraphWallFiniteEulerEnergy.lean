/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerCompose

/-! # Energy in Eulerian coordinates for the composed material map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {D W : Set Space} {V B : Space → Space} {T Φ : Space ≃ₜ Space}

/-- The Eulerian magnetic and adiabatic energy density in magnetic units.
The initial particle density is one in the material coordinates. -/
def plasmaDensity (B : Space → Space) (T : Space ≃ₜ Space) (p γ : ℝ) (y : Space) :=
  ‖pushField T B y‖^2 + 2*p/(γ-1)*(density T y)^γ

/-- Plasma energy in the actual image of the reference cell. The input
pressure includes the permeability factor. -/
def plasmaEnergy (D : Set Space) (B : Space → Space) (T : Space ≃ₜ Space) (p γ : ℝ) :=
  ∫ y in T '' D, plasmaDensity B T p γ y

namespace Euler

theorem pullback (t : ContDiff ℝ 1 T) (w : Chart W V Φ)
    (B : Space → Space) (p γ : ℝ) (x : Space) :
    |(fderiv ℝ Φ x).det| • plasmaDensity B (T.trans Φ) p γ (Φ x) =
      stored V B (pushField T B - B) (density T) p γ x := by
  have c : ContDiff ℝ 1 Φ := w.smooth.of_le (by norm_num)
  have h := w.pos x
  have e : pushField Φ (pushField T B) (Φ x) =
      (pathJac V 1 x)⁻¹ • (pushField T B x + fderiv ℝ V x (pushField T B x)) := by
    rw [pushField,Φ.symm_apply_apply,w.jac,abs_of_pos h,w.apply_deriv]
  rw [plasmaDensity,push_comp t c,e,density_comp t c,w.jac,abs_of_pos h,
    smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
  simp only [stored,Pi.sub_apply,add_sub_cancel]
  field_simp

theorem initial_density (B : Space → Space) (p γ : ℝ) :
    plasmaDensity B (Homeomorph.refl _) p γ = initial B p γ := by
  funext x
  simp [plasmaDensity,initial,pushField,density,Homeomorph.refl,ContinuousLinearMap.det]

theorem reference (D : Set Space) (B : Space → Space) (p γ : ℝ) :
    plasmaEnergy D B (Homeomorph.refl _) p γ = ∫ x in D, initial B p γ x := by
  rw [plasmaEnergy,initial_density]
  change (∫ x in id '' D, initial B p γ x) = _
  rw [image_id]

end Euler

namespace MaterialPath

theorem energy (a : MaterialPath D T) (w : Chart W V Φ) (s : Side D B) (p γ : ℝ) :
    plasmaEnergy D B (T.trans Φ) p γ =
      ∫ x in D, stored V B (pushField T B - B) (density T) p γ x := by
  have d (x : Space) (_ : x ∈ D) :=
    (w.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [plasmaEnergy,a.moved,integral_image_eq_integral_abs_det_fderiv_smul volume s.md d
    Φ.injective.injOn]
  exact setIntegral_congr_fun s.md fun x _ => Euler.pullback a.endpoint.1 w B p γ x

theorem change (a : MaterialPath D T) (w : Chart W V Φ) (s : Side D B) (p γ : ℝ) :
    excess D V B (pushField T B - B) (density T) p γ =
      plasmaEnergy D B (T.trans Φ) p γ - plasmaEnergy D B (Homeomorph.refl _) p γ := by
  rw [excess,a.energy w s,Euler.reference]

end MaterialPath

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
