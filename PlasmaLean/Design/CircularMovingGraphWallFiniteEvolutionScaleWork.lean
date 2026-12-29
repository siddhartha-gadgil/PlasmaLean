/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleTest

/-! # The spatial stress and acceleration terms have the same scaling -/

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

namespace Scale

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F}
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {L : ℝ} (pl : 0 < L) {R : ℝ → Space ≃ₜ Space} {Φ : Space ≃ₜ Space}
    {X Z V B : Space → Space} {m : Paths}

include pl

theorem first_pull (X Y : Space → Space) (p : ℝ) (y : Space) :
    first X (Y ∘ Dilation.back L) p y =
      first (pull L X) Y p (Dilation.back L y) := by
  simp only [first,total,fieldDiv,derivative pl,Function.comp_apply,Dilation.back,
    smul_inv_smul₀ pl.ne']

theorem work_pull (X B : Space → Space) (R : ℝ → Space ≃ₜ Space)
    (μ p ρ γ t : ℝ) (y : Space) :
    spatialWork (B ∘ Dilation.back L) (path pl R) μ p ρ γ t X y =
      spatialWork B R μ p ρ γ (L⁻¹*t) (pull L X) (Dilation.back L y) := by
  have e : pushField (path pl R t) (B ∘ Dilation.back L) =
      pushField (R (L⁻¹*t)) B ∘ Dilation.back L := funext (push_path pl R B t)
  rw [spatialWork,spatialWork,e,first_pull pl,density_path,spatial_acceleration,
    real_inner_smul_right,pull,real_inner_smul_left]
  simp only [Dilation.back,smul_inv_smul₀ pl.ne']

theorem work_integral (md : MeasurableSet D) (X B : Space → Space) (R : ℝ → Space ≃ₜ Space)
    (μ p ρ γ t : ℝ) :
    (∫ y in path pl R t '' (Dilation.back L ⁻¹' D),
      spatialWork (B ∘ Dilation.back L) (path pl R) μ p ρ γ t X y) =
    L^3 * ∫ y in R (L⁻¹*t) '' D, spatialWork B R μ p ρ γ (L⁻¹*t) (pull L X) y := by
  simp_rw [path_image,work_pull pl]
  exact Dilation.pull_volume pl (region_measurable _ md) _

theorem gap_integral (md : MeasurableSet D) (X Y : Space → Space)
    (R : ℝ → Space ≃ₜ Space) (t : ℝ) :
    (∫ y in path pl R t '' (Dilation.back L ⁻¹' D), first X (Y ∘ Dilation.back L) 0 y) =
    L^3 * ∫ y in R (L⁻¹*t) '' D, first (pull L X) Y 0 y := by
  simp_rw [path_image,first_pull pl]
  exact Dilation.pull_volume pl (region_measurable _ md) _

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
