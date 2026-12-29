/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxBand

/-! # Uniform smooth extension for all meridional profiles -/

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

/-- The geometric half-width is fixed independently of the profile and of
the six angular diffusivities. Extensions are needed only on the collar. -/
theorem half_detector (d : Device τ b) :
    ∃ h : ℝ, 0 < h ∧ ∀ B : ℝ, 0 ≤ B →
    ∃ D, 0 ≤ D ∧ ∀ᶠ Λ : ℝ in atTop, ∀ f, Band h B Λ f →
      ∃ a : Space → ℝ, Probe a D ∧
      EqOn (cut f ∘ Dilation.back Λ) (fun z => a z • coordVec 1) (collar d.v Λ 13) := by
  obtain ⟨h,p,g,c,k,m,j⟩ := positive_side d
  obtain ⟨C,pc,l⟩ := compress c k
  refine ⟨h,p,?_⟩
  intro B pb
  let D := B + B * ‖linearForm‖
  have pd : 0 ≤ D := by unfold D; positivity
  refine ⟨D+D*C,by positivity,?_⟩
  filter_upwards [j,eventually_ge_atTop (1:ℝ)] with Λ r s f a
  have sm : ContDiff ℝ ∞ (g ∘ Dilation.back Λ) := c.comp (by unfold Dilation.back; fun_prop)
  refine ⟨_,(a.probe (by linarith) pb).cut pd sm (fun z => m _) (l Λ s),?_⟩
  intro z hz
  let y := Dilation.back Λ z
  change (if 0 < y 0 then f (y 1) • coordVec 1 else 0) = (g y * f (y 1)) • coordVec 1
  by_cases b : |y 1| < h
  · have e : g y = if 0 < y 0 then 1 else 0 := r z hz b
    rw [e]
    split <;> simp
  simp [a.support _ (le_of_not_gt b)]

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
