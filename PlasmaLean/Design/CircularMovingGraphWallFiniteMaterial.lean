/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialContinuity

/-! # Energy-rate identity on the moving plasma volume -/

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

theorem energy_integrable (cp : IsCompact (closure D)) (cb : ContinuousOn B (closure D))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) (μ p ρ γ : ℝ) :
    IntegrableOn (energyAt B R μ p ρ γ t) D :=
  (((potential_cont cb c j μ p γ).integrableOn_compact cp).mono_set
    subset_closure).add (kinetic_integrable cp c μ ρ t)

theorem energy (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (cb : ContinuousOn B (closure D))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) (μ p ρ γ : ℝ) :
    plasmaEnergy D B (R t) (μ*p) γ + kinetic D R μ ρ t =
      ∫ x in D, energyAt B R μ p ρ γ t x := by
  have h : IntegrableOn (potentialAt B R μ p γ t) D :=
    ((potential_cont cb c j μ p γ).integrableOn_compact cp).mono_set subset_closure
  rw [pullback md c j,kinetic,← integral_add h (kinetic_integrable cp c μ ρ t)]
  rfl

private theorem slice_integrable {I : Set ℝ} {f : ℝ → Space → ℝ}
    (cp : IsCompact (closure D)) (k : ContinuousOn (Function.uncurry f) (I ×ˢ closure D))
    (m : t ∈ I) : IntegrableOn (f t) D := by
  have q : ContinuousOn (f t) (closure D) :=
    k.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨m,hx⟩)
  exact (q.integrableOn_compact cp).mono_set subset_closure

theorem power_integrable (cp : IsCompact (closure D))
    (cb : ContinuousOn B (closure D))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) (μ p ρ γ : ℝ) :
    IntegrableOn (powerAt B R μ p ρ γ t) D := by
  obtain ⟨I,_,m,h⟩ := positive_window cp c j
  exact slice_integrable cp (power_cont cb c h μ p ρ γ) (mem_of_mem_nhds m)

/-- The time derivative of the physical adiabatic, magnetic and kinetic
energy equals twice the material power. The regularity and orientation
assumptions are kinematic. No momentum equation has been imposed here. -/
theorem rate (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (cb : ContinuousOn B (closure D))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) (pg : 1 < γ) (μ p ρ : ℝ) :
    HasDerivAt (fun s => plasmaEnergy D B (R s) (μ*p) γ + kinetic D R μ ρ s)
      (2 * power D B R μ p ρ γ t) t := by
  obtain ⟨I,k,m,h⟩ := positive_window cp c j
  let b := fun s x => 2 * powerAt B R μ p ρ γ s x
  have cb' : ContinuousOn (Function.uncurry b) (I ×ˢ closure D) :=
    continuousOn_const.mul (power_cont cb c h μ p ρ γ)
  obtain ⟨M,bound⟩ := (k.prod cp).exists_bound_of_continuousOn cb'
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt cp.measure_lt_top⟩
  have em : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (energyAt B R μ p ρ γ s)
      (volume.restrict D) := by
    filter_upwards [m] with s hs
    exact (energy_integrable cp cb c (h s hs) μ p ρ γ).aestronglyMeasurable
  have a := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict D)
    (F := energyAt B R μ p ρ γ) (F' := b) (bound := fun _ => M) m em
    (energy_integrable cp cb c j μ p ρ γ)
    ((power_integrable cp cb c j μ p ρ γ).const_mul 2).aestronglyMeasurable
    ((ae_restrict_mem md).mono fun x hx s hs => bound (s,x) ⟨hs,subset_closure hx⟩)
    (integrable_const M) ((ae_restrict_mem md).mono fun x hx s hs =>
      rate_point c (h s hs x (subset_closure hx)) pg B μ p ρ)).2
  rw [power,← integral_const_mul]
  refine a.congr_of_eventuallyEq ?_
  filter_upwards [m] with s hs
  exact energy cp md cb c (h s hs) μ p ρ γ

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
