/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGauss

/-! # The minimizing vacuum field satisfies both static equations -/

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

open WallVacuum

variable {D W : Set Space} {B X Y V : Space → Space} {Φ : Space ≃ₜ Space}

/-- Weak interior magnetostatics. The boundary fluxes are specified
separately as they need not vanish on the conducting wall. -/
def HarmonicField (D : Set Space) (Y : Space → Space) : Prop :=
  (∀ ψ : Space → ℝ, ContDiff ℝ 2 ψ → tsupport ψ ⊆ D →
    (∫ x in D, fderiv ℝ ψ x (Y x)) = 0) ∧
  ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ D →
    ∀ i j : Fin 3, (∫ x in D, fderiv ℝ φ x (coordVec i) * Y x j -
      fderiv ℝ φ x (coordVec j) * Y x i) = 0

theorem curl_zero (cp : IsCompact (closure D)) {y : ShellL2 D}
    (o : ∀ z : ShellL2 D, Invisible D z → ⟪y,z⟫ = 0) {φ : Space → ℝ}
    (c : ContDiff ℝ 1 φ) (u : tsupport φ ⊆ D) (i j : Fin 3) :
    (∫ x in D, fderiv ℝ φ x (coordVec i) * y x j -
      fderiv ℝ φ x (coordVec j) * y x i) = 0 := by
  let Z := fun x => fderiv ℝ φ x (coordVec i) • coordVec j -
    fderiv ℝ φ x (coordVec j) • coordVec i
  have r := c.continuous_fderiv one_ne_zero
  have a : Continuous Z := by unfold Z; fun_prop
  have m := (shell_mem cp a.continuousOn).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have test (F : Space → Space) : (∫ x in D, ⟪m.toLp Z x,F x⟫) =
      ∫ x in D, fderiv ℝ φ x (coordVec i) * F x j - fderiv ℝ φ x (coordVec j) * F x i := by
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with x hx
    simp [hx,Z,inner_sub_left,real_inner_smul_left,coordVec]
  rw [← test y,← L2.inner_def,real_inner_comm]
  apply o
  rintro F ⟨U,op,sub,cf,z⟩
  rw [test]
  exact curl_test op (subset_closure.trans sub) cf z c
    (cp.of_isClosed_subset (isClosed_tsupport _) (u.trans subset_closure)) u i j

/-- The weak harmonic representative with the prescribed moments exists
for every chart, with exact energy splitting against all other fields. -/
theorem harmonic_vacuum (s : Side D B) (w : Chart W V Φ) :
    ∃ y : ShellL2 (Φ '' D), Allowed D Φ B y ∧ HarmonicField (Φ '' D) y ∧
      ∀ Y, Allowed D Φ B Y →
        Load.energy (Φ '' D) Y = Load.energy (Φ '' D) y + Load.energy (Φ '' D) (Y-y) ∧
        (Load.energy (Φ '' D) Y = Load.energy (Φ '' D) y ↔ Y =ᵐ[volume.restrict (Φ '' D)] y) := by
  obtain ⟨y,a,o,h⟩ := least_vacuum s w
  exact ⟨y,a,⟨fun _ c u => a.div s w c u,
    fun _ c u => curl_zero (moved_compact Φ s.cp) o c u⟩,h⟩

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
