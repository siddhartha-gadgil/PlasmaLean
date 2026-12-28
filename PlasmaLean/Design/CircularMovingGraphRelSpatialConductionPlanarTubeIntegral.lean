/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubeField

/-! # Uniform geometric error for a bounded volume current -/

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

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial

open Forms PolynomialField Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

variable {A J : Space → Space} {Λ : ℝ}

theorem normalBox_sub (R : ℝ) : normalBox R ⊆ Icc (-R) R ×ˢ angularCell :=
  prod_mono (Subset.refl _) turnBox_sub

theorem normalBox_cont {f : BoxPoint → Space} (c : Continuous f) (R : ℝ) :
    IntegrableOn f (normalBox R) := by
  have k : IsCompact (Icc (-R) R ×ˢ angularCell) := isCompact_Icc.prod angularBox_compact
  exact (c.continuousOn.integrableOn_compact k).mono_set (normalBox_sub R)

theorem int_pairing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → Space} (m : Measurable F) (b : ∀ x, ‖F x‖ ≤ C)
    (i : Integrable G μ) : Integrable (fun x => ⟪F x,G x⟫) μ := by
  refine (i.norm.const_mul C).mono' (m.aestronglyMeasurable.inner i.aestronglyMeasurable) ?_
  filter_upwards with x
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))

private theorem int_pairing_sub {f g : BoxPoint → Space}
    (m : Measurable J) (b : ∀ x, ‖J x‖ ≤ C)
    {P : BoxPoint → Space} (p : Continuous P)
    (i : Continuous f) (k : Continuous g) (R : ℝ) :
    |(∫ z in normalBox R, ⟪J (P z),f z⟫) - (∫ z in normalBox R, ⟪J (P z),g z⟫)| ≤
      C * ∫ z in normalBox R, ‖f z - g z‖ := by
  have a : Measurable (fun z => J (P z)) := m.comp p.measurable
  have h (z) : ‖J (P z)‖ ≤ C := b _
  rw [← integral_sub (int_pairing a h (normalBox_cont i R))
    (int_pairing a h (normalBox_cont k R)),← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((normalBox_cont (i.sub k) R).norm.const_mul C) ?_
  filter_upwards with z
  rw [← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))

def bandTest (Ψ : Space ≃ₜ Space) (j : CurvedFace) (R Λ : ℝ) (J A : Space → Space) :=
  (Λ^2)⁻¹ * ∫ x in sheetBand Ψ j Λ R, ⟪J x,A (Dilation.back Λ x)⟫

def faceTest (Ψ : Space ≃ₜ Space) (j : CurvedFace) (R Λ : ℝ) (J A : Space → Space) :=
  ∫ z in normalBox R, ⟪J (normalTube Ψ j Λ z),tubeField Ψ j A (0,z.2)⟫

theorem PhysicalFace.band_compare (a : PhysicalFace Ψ j) (c : Continuous A) (p : 0 ≤ R) :
    ∀ᶠ Λ : ℝ in atTop, ∀ J : Space → Space, Measurable J → (∀ x, ‖J x‖ ≤ C) →
      |bandTest Ψ j R Λ J A - faceTest Ψ j R Λ J A| ≤ C * tubeError Ψ j A R Λ := by
  filter_upwards [a.coarea p,eventually_gt_atTop (0:ℝ)] with Λ eq pl J m b
  have z (u : BoxPoint) :
      Dilation.back Λ (normalTube Ψ j Λ u) = normalTube Ψ j 1 (offsetPoint Λ u) := by
    rw [Dilation.back,normalTube_scale _ _ pl.ne',inv_smul_smul₀ pl.ne']
    rfl
  have tr : bandTest Ψ j R Λ J A = ∫ u in normalBox R,
      ⟪J (normalTube Ψ j Λ u),tubeField Ψ j A (offsetPoint Λ u)⟫ := by
    rw [bandTest,eq,inv_mul_cancel_left₀ (pow_ne_zero 2 pl.ne')]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [z,tubeField,real_inner_smul_right]
    rfl
  rw [tr]
  have k := a.tubeField_cont c
  exact int_pairing_sub m b (a.smooth_tube Λ).continuous
    (k.comp (offsetPoint_cont Λ)) (k.comp (continuous_const.prodMk continuous_snd)) R

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
