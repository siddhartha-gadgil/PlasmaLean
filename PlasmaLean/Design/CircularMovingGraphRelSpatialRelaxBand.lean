/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSide

/-! # Uniform detector weights in dilated coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Conduction Fields.QSRank
variable {τ b ξ Λ h B : ℝ} {d : Device τ b} {f : ℝ → ℝ}

/-- The derivative is bounded in normalized laboratory coordinates.
The unit-scale derivative can grow linearly with device size. -/
structure Band (h B Λ : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : ∀ s, h ≤ |s| → f s = 0
  value : ∀ s, ‖f s‖ ≤ B
  derivative : ∀ s, ‖fderiv ℝ f s‖ ≤ B * Λ

theorem Band.profile (k : Band h B Λ f) : Conduction.Profile h f :=
  ⟨k.smooth.of_le (by simp),k.support⟩

def linearForm : Space →L[ℝ] ℝ := EuclideanSpace.proj 1

theorem Band.probe (k : Band h B Λ f) (p : 0 < Λ) (l : 0 ≤ B) :
    Probe (fun z => f (Dilation.back Λ z 1)) (B + B * ‖linearForm‖) := by
  have c : ContDiff ℝ ∞ (f ∘ linearForm) := k.smooth.comp linearForm.contDiff
  let A : Space → ℝ := f ∘ linearForm
  have u : (fun z => f (Dilation.back Λ z 1)) = fun z => A (Λ⁻¹ • z) := rfl
  rw [u]
  refine ⟨c.comp (show ContDiff ℝ ∞ (fun z : Space => Λ⁻¹ • z) by fun_prop),fun z => (k.value _).trans
    (le_add_of_nonneg_right (by positivity)),?_⟩
  intro z
  have a := ((k.smooth.differentiable (by simp) (linearForm (Λ⁻¹ • z))).hasFDerivAt.comp
    (Λ⁻¹ • z) linearForm.hasFDerivAt).fderiv
  rw [fderiv_comp_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le]
  change Λ⁻¹ * ‖fderiv ℝ (f ∘ linearForm) _‖ ≤ _
  rw [a]
  refine le_trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (k.derivative _) (norm_nonneg _)))
    (inv_pos.mpr p).le) ?_
  rw [inv_mul_le_iff₀ p]
  nlinarith only [mul_nonneg p.le l]

theorem compress {g : Space → ℝ} (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ ≥ (1:ℝ), ∀ z,
      ‖fderiv ℝ (g ∘ Dilation.back Λ) z‖ ≤ C := by
  obtain ⟨C,m⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (m 0),?_⟩
  intro Λ p z
  change ‖fderiv ℝ (fun y => g (Λ⁻¹ • y)) z‖ ≤ _
  rw [fderiv_comp_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ Λ))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ p)).trans (m _)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
