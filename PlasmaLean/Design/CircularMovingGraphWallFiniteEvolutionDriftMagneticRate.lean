/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftMagneticRay

/-! # Magnetic launch rate at each material label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {h β : ℝ}

def materialField (P : ℝ → Space ≃ₜ Space) (B : Space → Space) (t : ℝ) (x : Space) :=
  (J P t x)⁻¹ • F P t x (B x)

def fluxRate (P : ℝ → Space ≃ₜ Space) (B : Space → Space) (x : Space) :=
  fderiv ℝ (Material.velocity P 0) x (B x) - fieldDiv (Material.velocity P 0) x • B x

theorem material_eq (B : Space → Space) (p : 0 < J P t x) :
    materialField P B t x = pushField (P t) B (P t x) := by
  simp only [pushField,Homeomorph.symm_apply_apply]
  change _ = |J P t x|⁻¹ • F P t x (B x)
  rw [abs_of_pos p]
  rfl

theorem field_launch (r : Regular P) (e : P 0 = Homeomorph.refl _) (x : Space)
    (B : Space → Space) :
    HasDerivAt (fun t => materialField P B t x) (fluxRate P B x) 0 := by
  have a : F P 0 x = ContinuousLinearMap.id ℝ _ := by
    rw [F,e,Homeomorph.refl_apply,fderiv_id]
  have b : J P 0 x = 1 := by simp [J,a,ContinuousLinearMap.det]
  have q := (jac_launch r e x).inv (show J P 0 x ≠ 0 by rw [b]; exact one_ne_zero)
  have k := q.smul ((rate_F r 0 x).clm_apply (hasDerivAt_const (0:ℝ) (B x)))
  rw [Fdot_eq r,b,a] at k
  simpa only [fluxRate,Pi.inv_apply,b,inv_one,one_smul,one_pow,div_one,ContinuousLinearMap.id_apply,
    add_zero,neg_smul,sub_eq_add_neg] using! k

theorem field_smooth (r : Regular P) (e : P 0 = Homeomorph.refl _)
    (g : ContDiffAt ℝ 1 B x) :
    ContDiffAt ℝ 1 (Function.uncurry (materialField P B)) (0,x) := by
  have q : Function.uncurry (J P) (0,x) ≠ 0 := by
    simp [Function.uncurry,J,F,e,Homeomorph.refl,ContinuousLinearMap.det]
  exact ((smooth_J r).contDiffAt.inv q).smul
    ((smooth_F r).contDiffAt.clm_apply (g.comp _ contDiffAt_snd))

theorem Transverse.lower (a : Transverse c (B x) β) (d : Cut φ D E)
    (w : Material.velocity P 0 = ramp φ c) (e : fieldDiv (ramp φ c) x ≠ 0) :
    |fieldDiv (ramp φ c) x| * β ≤ ‖fluxRate P B x‖ := by
  have g : fderiv ℝ (ramp φ c) x (B x) = (fderiv ℝ (fraction φ) x (B x)) • c := by
    change fderiv ℝ (fun y => fraction φ y • c) x (B x) = _
    rw [fderiv_smul_const (d.fraction_smooth.differentiable (by simp) x)]
    rfl
  rw [fluxRate,w,g]
  exact a.stretch _ _ e

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
