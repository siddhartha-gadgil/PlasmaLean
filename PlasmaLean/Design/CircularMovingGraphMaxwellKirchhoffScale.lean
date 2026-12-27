/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeWave
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSheet

/-! # Curl supported on a pair of pressure sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical

open MaxwellGroup
open MaxwellGroup.Kirchhoff Bath.Burn.Rel.Flight.Species

def Represents (B : Space → Space) (F G J₁ J₂ : Map3) :=
  ∀ A : Space → Space, ContDiff ℝ 1 A → HasCompactSupport A →
    (∫ x, ⟪B x,fieldCurl A x⟫) = surface G J₂ A + surface F J₁ A

variable {B A : Space → Space} {F G J₁ J₂ : Map3} {L : ℝ}

theorem Represents.scale (r : Represents B F G J₁ J₂) (pl : 0 < L) :
    Represents (B ∘ Dilation.back L) (L • F) (L • G) J₁ J₂ := by
  intro T ct kt
  let Z := T ∘ Dilation.back L⁻¹
  have eqZ (x) : Z x = T (L • x) := by simp [Z,Dilation.back]
  have c : ContDiff ℝ 1 Z := by simp_rw [show Z = fun x => T (L • x) from funext eqZ]; fun_prop
  have k : HasCompactSupport Z := by
    let e : Space ≃ₜ Space := ⟨⟨fun x => L • x,fun x => L⁻¹ • x,inv_smul_smul₀ pl.ne',smul_inv_smul₀ pl.ne'⟩,by fun_prop,by fun_prop⟩
    exact (show Z = T ∘ e from funext eqZ).symm ▸ kt.comp_homeomorph e
  have b (F J : Map3) : surface (L • F) J T = L^2 * surface F J Z := by
    simp only [surface,faceJac_dilate,Pi.smul_apply,smul_eq_mul,eqZ,mul_assoc,
      integral_const_mul]
  rw [b,b,← mul_add,← r _ c k]
  let g := fun x => ⟪B x,fieldCurl T (L • x)⟫
  have d (x) : ⟪B x,fieldCurl Z x⟫ = L * g x := by
    simp [Z,RelBackground.scaled_curl,Dilation.back,real_inner_smul_right,g]
  simp_rw [d]
  have a (x) : ⟪(B ∘ Dilation.back L) x,fieldCurl T x⟫ = g (L⁻¹ • x) := by
    simp [Dilation.back,g,smul_inv_smul₀ pl.ne']
  simp_rw [a]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume g pl.le,
    show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul]
  ring


theorem Represents.shift (r : Represents B F G J₁ J₂) (c : ContDiff ℝ 1 A)
    (k : HasCompactSupport A) (y : Space) :
    (∫ x, ⟪B x,fieldCurl A (x-y)⟫) =
      surface G J₂ (fun x => A (x-y)) + surface F J₁ (fun x => A (x-y)) := by
  refine Eq.trans ?_ (r (fun x => A (x-y)) (by fun_prop) (k.comp_homeomorph (Homeomorph.subRight y)))
  apply integral_congr_ae
  filter_upwards with x
  have d := (c.differentiable one_ne_zero (x-y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const y)
  have h : fderiv ℝ (fun z => A (z-y)) x = fderiv ℝ A (x-y) := d.fderiv
  rw [fieldCurl,fieldCurl,h]

theorem Represents.electric {U : MaxwellGroup.State} (r : Represents B F G J₁ J₂)
    (u : ∀ᵐ x, U x = magnetic (B x)) (c : ContDiff ℝ 1 A) (k : HasCompactSupport A) (t : ℝ) :
    (∫ x, ⟪readE (free t U x), A x⟫) =
      t/(4*π) * ∫ θ : Ray, surface G J₂ (fun x => A (x - t • (θ:Space))) +
        surface F J₁ (fun x => A (x - t • (θ:Space))) ∂sphereLaw := by
  rw [electric_test u c k]
  simp_rw [r.shift c k]

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
