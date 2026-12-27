/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarProjection

/-! # Local integrability of the actual capped Maxwell current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open Metric
open scoped ENNReal
namespace Kinetic

variable {L C : ℝ} {g : Fin 6 → ℝ × ℝ → Space → ℝ}

/-- The same bounds as a `Pulse.LimitBox`, on the lifted one-dimensional
spacetime. Values beyond the momentum ball never enter the moment equations. -/
def PhaseBox (C : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) :=
  ∀ i, Measurable (Function.uncurry (g i)) ∧ ∀ z v, g i z v ∈ Icc 0 C

namespace PhaseBox
variable (b : PhaseBox C g)
include b

theorem pos : ∀ i z v, 0 ≤ g i z v := fun i z v => ((b i).2 z v).1

theorem data (z : ℝ × ℝ) (L : ℝ) :
    ⇑(cellsOf L g z) =ᵐ[Species.μ] crop L (fun y => g y.1 z y.2) := by
  have m : Measurable (fun y : Species.Momentum => g y.1 z y.2) :=
    measurable_from_prod_countable_right (fun i => (b i).1.of_uncurry_left)
  have j : Integrable (crop L (fun y => g y.1 z y.2)) Species.μ := by
    rw [crop,integrable_indicator_iff (show MeasurableSet (allSlots L) from MeasurableSet.univ.prod measurableSet_closedBall)]
    apply IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (allSlots_finite L))
      m.aestronglyMeasurable C
    filter_upwards with y
    rw [Real.norm_of_nonneg (b.pos _ _ _)]
    exact ((b _).2 _ _).2
  erw [cellsOf,cellOf,dite_eq_left j]
  exact j.coeFn_toL1

theorem flow_eq (e L : ℝ) (z : ℝ × ℝ) :
    flow e L g z = ∫ y in allSlots L, g y.1 z y.2 • Species.weight masses (charges e) y ∂Species.μ := by
  rw [flow,← integral_indicator (show MeasurableSet (allSlots L) from MeasurableSet.univ.prod measurableSet_closedBall)]
  apply integral_congr_ae
  filter_upwards [b.data z L] with y h
  rw [h,crop]
  by_cases t : y ∈ allSlots L
  · rw [indicator_of_mem t,indicator_of_mem t]
  rw [indicator_of_notMem t,indicator_of_notMem t,zero_smul]

theorem flow_meas (e L : ℝ) : Measurable (flow e L g) := by
  have h : Measurable (fun y : Fin 6 × (ℝ × ℝ) × Space => g y.1 y.2.1 y.2.2) :=
    measurable_from_prod_countable_right (fun i => (b i).1)
  have m : Measurable (fun y : (ℝ × ℝ) × Species.Momentum => g y.2.1 y.1 y.2.2) :=
    h.comp (show Measurable (fun y : (ℝ × ℝ) × Species.Momentum =>
      (y.2.1,y.1,y.2.2)) by fun_prop)
  rw [funext (b.flow_eq e L)]
  exact (m.smul ((Species.weight_cont masses (charges e) masses_pos).measurable.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem flow_bound (e L : ℝ) (z : ℝ × ℝ) :
    ‖flow e L g z‖ ≤ C * ‖charges e‖ * Species.μ.real (allSlots L) := by
  rw [b.flow_eq]
  apply norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (allSlots_finite L))
  intro y _
  rw [norm_smul,Real.norm_of_nonneg (b.pos _ _ _)]
  exact mul_le_mul ((b _).2 _ _).2 (Species.weight_norm _ _ masses_pos _)
    (norm_nonneg _) ((b.pos y.1 z y.2).trans ((b _).2 _ _).2)

theorem local_current (e L T : ℝ) (i : Fin 3) :
    LocallyIntegrable (fun z => readE (flow e L g z) i) (slab T) := by
  have l : IsLocallyFiniteMeasure (slab T) := by unfold slab; infer_instance
  have h := ((PiLp.continuous_apply 2 _ i).comp readE.continuous).measurable.comp (b.flow_meas e L)
  apply (locallyIntegrable_const (μ:=slab T)
    (‖readE‖ * (C * ‖charges e‖ * Species.μ.real (allSlots L)))).mono h.aestronglyMeasurable
  filter_upwards with z
  refine (PiLp.norm_apply_le _ _).trans ((readE.le_opNorm _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (b.flow_bound e L z) (norm_nonneg _)).trans
    (le_abs_self _)
end PhaseBox

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
