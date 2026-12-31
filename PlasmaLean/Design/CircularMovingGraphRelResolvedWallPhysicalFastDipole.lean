/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastDual
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularRates

/-! # Discrete dipole relaxation at high angular rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

variable {δ κ : ℝ}

/-- The saturated rotation angle still gives a monotone dipole rate. -/
theorem monotone (p : 0 < δ) {a b : ℝ} (h : a ≤ b) :
    rate .dipole a δ ≤ rate .dipole b δ := by
  rw [dipole_rate,dipole_rate]
  have e : angularStep a δ ≤ angularStep b δ := by
    unfold angularStep
    exact min_le_min le_rfl (Real.sqrt_le_sqrt (by gcongr))
  have g : 0 ≤ angularStep a δ := le_min zero_le_one (Real.sqrt_nonneg _)
  have u : angularStep b δ ≤ Real.pi := (min_le_left _ _).trans (by linarith [Real.pi_gt_three])
  have j := Real.cos_le_cos_of_nonneg_of_le_pi g u e
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- For sufficiently fine regularization the same estimate holds for every
rate above the threshold, including rates in the saturated part of the step. -/
theorem fast_rate (k : 0 < κ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a : ℝ, (κ^2)⁻¹ ≤ a → 1 ≤ κ^2 * rate .dipole a δ := by
  let b := (κ^2)⁻¹
  have u : 0 < b := by unfold b; positivity
  have lim := Bath.angular_limit u.le
  filter_upwards [self_mem_nhdsWithin,lim.eventually (lt_mem_nhds (show b < 2*b by linarith))]
    with δ d l
  have p : 0 < δ := d
  intro a ha
  rw [mul_comm,← inv_le_iff_one_le_mul₀ (sq_pos_of_pos k)]
  refine le_trans (b := rate .dipole b δ) ?_ (monotone p ha)
  change b < (1 - angularFactor (angularStep b δ)^2)/(2*δ) at l
  change b ≤ (1 - angularFactor (angularStep b δ))/δ
  rw [le_div_iff₀ p]
  rw [lt_div_iff₀ (by positivity)] at l
  nlinarith only [l,sq_nonneg (1-angularFactor (angularStep b δ))]

/-- Phase tests that transform as a first angular harmonic. -/
def Dipole (F : Phase → ℝ) : Prop :=
  ∀ (x : Space) (i : Fin 6) (p : Space) (θ : ℝ),
    ∑ k, F (x,i,Bath.turn θ k p) = 6*angularFactor θ * F (x,i,p)

/-- Radial multipliers of a linear functional belong to the dipole subspace. -/
theorem dipole_linear (w : Space → Fin 6 → ℝ → ℝ) (E : Space → Space) :
    Dipole (fun z => w z.1 z.2.1 ‖z.2.2‖ * ⟪E z.1,z.2.2⟫) := by
  intro x i p θ
  have e (k : Turn) : ‖Bath.turn θ k p‖ = ‖p‖ := (turnLinear θ k).norm_map p
  simp only [e,← Finset.mul_sum,← inner_sum,Bath.turn_sum,real_inner_smul_right]
  ring

/-- The regularized dipole frequency, evaluated per species at the local radius. -/
def speed (n : Fin 6 → ℝ → ℝ) (δ : ℝ) (z : Phase) :=
  rate .dipole (n z.2.1 ‖z.2.2‖) δ

variable {n : Fin 6 → ℝ → ℝ} {F : Phase → ℝ}

theorem speed_measurable (h : ∀ i, Measurable (n i)) (δ : ℝ) :
    Measurable (speed n δ) := by
  have e : Measurable (fun z : Phase => n z.2.1 ‖z.2.2‖) :=
    (measurable_from_prod_countable_right (f:=Function.uncurry n) h).comp
      (measurable_snd.fst.prodMk measurable_snd.snd.norm)
  change Measurable (fun z : Phase => (1-angularFactor (angularStep (n z.2.1 ‖z.2.2‖) δ))/δ)
  have r : Continuous (fun a => (1-angularFactor (angularStep a δ))/δ) := by
    unfold angularStep angularFactor
    fun_prop
  exact r.measurable.comp e

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
