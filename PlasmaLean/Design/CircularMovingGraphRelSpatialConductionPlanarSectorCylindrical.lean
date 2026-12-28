/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorMeanSignal
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # Cylindrical slicing of a signed volume density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


namespace Meridian

def cart : (ℝ × ℝ) × ℝ ≃ᵐ Space :=
  ((MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).prodCongr
    (MeasurableEquiv.refl ℝ)).trans Conduction.stackEquiv

theorem cart_preserving : MeasurePreserving cart (volume.prod volume) volume := by
  have u := ((PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  exact Column.stack_preserving.comp u

def point (θ r z : ℝ) : Space := cart (polarCoord.symm (r,θ),z)

theorem point_zero (θ r z : ℝ) : point θ r z 0 = r*cos θ := by rfl
theorem point_one (θ r z : ℝ) : point θ r z 1 = r*sin θ := by rfl
theorem point_two (θ r z : ℝ) : point θ r z 2 = z := by rfl

abbrev angles := Ioo (-π) π

theorem polar_integrable {f : ℝ × ℝ → ℝ} (h : Integrable f) :
    Integrable (fun p : ℝ × ℝ => p.1 * f (polarCoord.symm p))
      ((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  change IntegrableOn _ polarCoord.target
  have u := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun x _ => (hasFDerivAt_polarCoord_symm x).hasFDerivWithinAt)
    polarCoord.symm.injOn f).mp h.integrableOn
  refine u.congr_fun ?_ polarCoord.open_target.measurableSet
  intro p hp
  dsimp only
  rw [det_fderivPolarCoordSymm,abs_of_pos hp.1,smul_eq_mul]

def radialSlice (f : Space → ℝ) (θ : ℝ) :=
  ∫ r in Ioi (0:ℝ), r * ∫ z, f (point θ r z)

theorem cylindrical {f : Space → ℝ} (h : Integrable f) :
    IntegrableOn (radialSlice f) angles ∧
    (∫ x, f x) = ∫ θ in angles, radialSlice f θ := by
  let g (p : ℝ × ℝ) := ∫ z : ℝ, f (cart (p,z))
  have i := cart_preserving.integrable_comp_of_integrable h
  have k : Integrable g := i.integral_prod_left
  have t := polar_integrable k
  refine ⟨t.integral_prod_right,?_⟩
  rw [← cart_preserving.integral_comp cart.measurableEmbedding f,integral_prod (fun x => f (cart x)) i]
  change (∫ p, g p) = _
  rw [← integral_comp_polarCoord_symm g]
  simp only [polarCoord_target,smul_eq_mul,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_symm _ t

end Meridian

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
