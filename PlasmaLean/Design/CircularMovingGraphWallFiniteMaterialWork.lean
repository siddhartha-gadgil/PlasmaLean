/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialRough

/-! # Vacuum Maxwell work and the plasma energy derivative in spatial coordinates -/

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

namespace Material

variable {R : ℝ → Space ≃ₜ Space} {D : Set Space} {B : Space → Space}
    {t γ : ℝ}

variable (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x)

include md c j

/-- Pure Maxwell work in the reference cell, with no material or thermal term. -/
theorem vacuum_piola (B : Space → Space) :
    power D B R 0 0 0 0 t = ∫ x in D,
      contract (piolaAt B R 0 0 0 t x) (fderiv ℝ (velocity R t) x) := by
  simpa only [piolaWork,zero_mul,add_zero] using power_piola md c j B 0 0 0 0

/-- Pure Maxwell work on the actual deformed gap. The flux is the
instantaneous reference representative and does not need to be continuous. -/
theorem vacuum_spatial (B : Space → Space) :
    power D B R 0 0 0 0 t =
      ∫ y in (R t) '' D, first (spatialVelocity R t) (pushField (R t) B) 0 y := by
  simpa only [spatialWork,zero_mul,add_zero] using power_spatial md c j B 0 0 0 0

include cp

/-- Both expressions for the magnetic work are genuine integrals, even
when the reference flux at this time is known only in L². -/
theorem vacuum_work (m : MemLp B 2 (volume.restrict D)) :
    IntegrableOn (powerAt B R 0 0 0 0 t) D ∧
    IntegrableOn (first (spatialVelocity R t) (pushField (R t) B) 0) ((R t) '' D) ∧
    power D B R 0 0 0 0 t =
      ∫ y in (R t) '' D, first (spatialVelocity R t) (pushField (R t) B) 0 y := by
  have v : ContDiff ℝ 1 (velocity R t) :=
    (smooth_velocity c).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨power_rough_integrable c j cp md m 0 0 0 0,?_,vacuum_spatial md c j B⟩
  have u : ∀ y ∈ closure ((R t) '' D), ContDiffAt ℝ 1 (spatialVelocity R t) y :=
    virtual_regular c j (fun _ _ => v.contDiffAt)
  have i : IntegrableOn (fun y => spatialWork B R 0 0 0 0 t (spatialVelocity R t) y)
      ((R t) '' D) := spatial_integrable c j cp md m 0 0 0 0 u
  simpa only [spatialWork,zero_mul,add_zero] using i

/-- Plasma energy rate in first Piola form. -/
theorem rate_piola (cb : ContinuousOn B (closure D)) (pg : 1 < γ) (μ p ρ : ℝ) :
    HasDerivAt (fun s => plasmaEnergy D B (R s) (μ*p) γ + kinetic D R μ ρ s)
      (2 * ∫ x in D, piolaWork B R μ p ρ γ t (velocity R t) x) t := by
  rw [← power_piola md c j B μ p ρ γ]
  exact rate cp md cb c j pg μ p ρ

/-- Plasma energy rate as the Cauchy stress work plus the inertial term,
both integrated on the actual moving plasma volume. -/
theorem rate_spatial (cb : ContinuousOn B (closure D)) (pg : 1 < γ) (μ p ρ : ℝ) :
    HasDerivAt (fun s => plasmaEnergy D B (R s) (μ*p) γ + kinetic D R μ ρ s)
      (2 * ∫ y in (R t) '' D, spatialWork B R μ p ρ γ t (spatialVelocity R t) y) t := by
  rw [← power_spatial md c j B μ p ρ γ]
  exact rate cp md cb c j pg μ p ρ

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
