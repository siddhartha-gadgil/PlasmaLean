/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostProfile

/-! # Uniform startup bounds for all measured launches -/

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
open scoped ContDiff ENNReal

namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

variable {D S : Set Space} {q : Space → ℝ}

/-- The simultaneous bound is against the actual initial electron
density. It includes the non-homogeneous launch collars. -/
theorem launch_bounds (a : Preload d Λ S q) :
    ∀ᵐ z ∂volume, let n := r.input.state.signals.count .electron 0 z
      0 ≤ n ∧ r.input.state.signals.lab 0 z ≤ 49.316 * Fusion.keV * n ∧
        photonDensity S q z ≤ 0.1 * Fusion.keV * n := by
  classical
  filter_upwards [launch_lab r,launch_count r] with z e j
  dsimp only
  rw [e,j]
  have k := kev_pos
  by_cases ho : z ∈ occupiedZone d Λ
  · rw [indicator_of_mem ho,indicator_of_mem ho]
    by_cases hi : z ∈ inner d Λ
    · unfold nominal
      rw [piecewise_eq_of_mem _ _ _ hi,piecewise_eq_of_mem _ _ _ hi]
      refine ⟨by norm_num, ?_, ?_⟩
      · linarith only [mul_lt_mul_of_pos_left x.initial k]
      · linarith only [(a.density_bounds z).2]
    have off : z ∉ S := fun g => hi (a.inside g)
    unfold nominal
    rw [piecewise_eq_of_notMem _ _ _ hi,piecewise_eq_of_notMem _ _ _ hi,photonDensity,
      indicator_of_notMem off,mul_zero]
    exact ⟨by norm_num,by linarith only [mul_lt_mul_of_pos_left y.initial k], by positivity⟩
  have off : z ∉ S := fun g => ho (inner_sub d Λ (a.inside g))
  rw [indicator_of_notMem ho,indicator_of_notMem ho,photonDensity,indicator_of_notMem off]
  norm_num

private theorem stock_integrable (d : Device τ b) (Λ a b' : ℝ) (finite : volume D ≠ ⊤) :
    IntegrableOn ((occupiedZone d Λ).indicator (nominal (inner d Λ) a b')) D := by
  classical
  refine IntegrableOn.indicator ?_ (occupiedZone_meas d Λ)
  have m : Measurable (nominal (inner d Λ) a b') :=
    Measurable.piecewise (inner_meas d Λ) measurable_const measurable_const
  refine (integrableOn_const (C:= |10^20*a|+|9*10^19*b'|) finite).mono'
    m.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  unfold nominal
  by_cases h : z ∈ inner d Λ
  · rw [piecewise_eq_of_mem _ _ _ h]
    exact le_add_of_nonneg_right (abs_nonneg _)
  rw [piecewise_eq_of_notMem _ _ _ h]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem integrable_lab (finite : volume D ≠ ⊤) :
    IntegrableOn (r.input.state.signals.lab 0) D :=
  (stock_integrable d Λ _ _ finite).congr_fun_ae (ae_restrict_of_ae (launch_lab r).symm)

theorem integrable_count (finite : volume D ≠ ⊤) :
    IntegrableOn (r.input.state.signals.count .electron 0) D :=
  (stock_integrable d Λ _ _ finite).congr_fun_ae (ae_restrict_of_ae (launch_count r).symm)

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
