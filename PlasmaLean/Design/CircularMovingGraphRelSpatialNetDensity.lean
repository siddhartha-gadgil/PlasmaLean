/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetSupport

/-! # Uniform count and laboratory energy density bounds -/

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

namespace Net

open Cuts.PhaseMoment Rel.Kernel.Local.Reaction

/-- The energy envelopes use only the preset kinetic momentum cap. -/
theorem caps (L : ℝ) :
    ∃ B : Fin 4 → ℝ, ∀ i, 0 ≤ B i ∧ ∀ p ∈ closedBall (0:Space) L, ‖SI.kinetic i p‖ ≤ B i := by
  have e (i : Fin 4) : ∃ z : ℝ, 0 ≤ z ∧
      ∀ p ∈ closedBall (0:Space) L, ‖SI.kinetic i p‖ ≤ z := by
    obtain ⟨w,h⟩ := (isCompact_closedBall (0:Space) L).exists_bound_of_continuousOn
      (SI.smooth i).continuous.continuousOn
    exact ⟨|w|,abs_nonneg _,fun p hp => (h p hp).trans (le_abs_self _)⟩
  choose B hb using e
  exact ⟨B,hb⟩

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

theorem count (i : Fin 4) (t : ℝ) (z : Space) :
    ‖(r.system.u i).number t z‖ ≤ C :=
  (r.system.count_limit i t z).trans r.valid.uniform.count

theorem flow (i : Fin 4) (t : ℝ) (z : Space) :
    ‖r.system.flux i t z‖ ≤ C * SI.light := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((r.system.counts i t z).trans r.valid.uniform.count) light_pos.le)
  change _ ≤ (r.system.u i).number t z * SI.light
  unfold SI.System.flux Capped.number Capped.moment PhaseMoment.mean
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le
    ((((r.system.u i).parts (h := fun _ => 1) contDiff_const).slice t z).mul_const _)
  filter_upwards [(r.system.u i).bd t z] with p hp
  rw [part,Cuts.transport,one_mul,norm_smul,r.system.velocity,Real.norm_of_nonneg hp.1.1]
  exact mul_le_mul_of_nonneg_left (SI.speed_le _ _) hp.1.1

variable {B : Fin 4 → ℝ}
    (h : ∀ i, 0 ≤ B i ∧ ∀ p ∈ closedBall (0:Space) L, ‖SI.kinetic i p‖ ≤ B i)

include h in
theorem species_energy (i : Fin 4) (t : ℝ) (z : Space) :
    ‖(r.system.u i).moment (SI.kinetic i) t z‖ ≤ B i * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((r.system.counts i t z).trans r.valid.uniform.count) (h i).1)
  change _ ≤ B i * (r.system.u i).number t z
  unfold Capped.number Capped.moment PhaseMoment.mean
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((((r.system.u i).parts (h := fun _ => 1) contDiff_const).slice t z).const_mul _)
  unfold PhaseMoment.cap
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (r.certified.thermal.density i t z),
    ae_restrict_of_ae (species_ae (r.traces.support t (SI.light⁻¹ • z)) i.castSucc.castSucc),
    (r.system.u i).bd t z] with p hp eq away bd
  rw [part,part,one_mul,norm_mul,Real.norm_of_nonneg bd.1.1]
  by_cases m : p ∈ closedBall (0:Space) L
  · exact mul_le_mul_of_nonneg_right ((h i).2 p m) bd.1.1
  rw [indicator_of_mem hp,away m,mul_zero] at eq
  rw [← eq,mul_zero,mul_zero]

include h in
theorem laboratory (t : ℝ) (z : Space) :
    ‖r.input.state.signals.lab t z‖ ≤ ∑ i, B i * C := by
  change ‖r.system.lab t z‖ ≤ _
  simp only [SI.System.lab,Finset.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => species_energy r h i t z)

end Net

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
