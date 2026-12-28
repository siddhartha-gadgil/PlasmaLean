/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsResolved

/-! # Conditional variance and the microscopic second moment -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {ρ : ℝ → Space → ℝ} {J : ℝ → Space → Space} {L : Cloud} {z : ℝ × Space}

/-- Unnormalized second moment of physical speed. This is an action
density and differs from relativistic kinetic-energy density. -/
def second (L : Cloud) (z : ℝ × Space) := ∫ m, ‖transportVelocity m‖^2 ∂L z

theorem second_int (k : Law ρ J L) (z : ℝ × Space) :
    Integrable (fun m => ‖transportVelocity m‖^2) (L z) := by
  let := k.finite z
  apply (integrable_const (SI.light^2)).mono'
    (measurable_transportVelocity.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with m
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (speed_cap m) _

theorem law_causal (k : Law ρ J L) (z : ℝ × Space) : ‖J z.1 z.2‖ ≤ SI.light*ρ z.1 z.2 := by
  let := k.finite z
  have q := norm_integral_le_of_norm_le (integrable_const SI.light)
    (ae_of_all (L z) speed_cap)
  rw [k.mean,integral_const,k.mass,smul_eq_mul,mul_comm] at q
  exact q

theorem pythagoras (k : Law ρ J L) (z : ℝ × Space) (v : Space) :
    (∫ m, ‖v-transportVelocity m‖^2 ∂L z) =
      second L z - Action.kinetic ρ J z.1 z.2 + ‖v-bulk ρ J z‖^2 * ρ z.1 z.2 := by
  let := k.finite z
  have i := integrable_const (μ := L z) (‖v‖^2)
  have j := ((k.integrable z).const_inner (𝕜:=ℝ) v).const_mul (2:ℝ)
  have l : ⟪v,J z.1 z.2⟫ = ρ z.1 z.2 * ⟪v,bulk ρ J z⟫ := by
    rw [← real_inner_smul_right,bulk,(causal_factor (law_causal k z)).1]
  simp only [norm_sub_sq_real]
  rw [integral_add (i.sub' j) (second_int k z),integral_sub i j,
    integral_const,integral_const_mul,integral_inner (k.integrable z) v,
    k.mean,k.mass,smul_eq_mul,l]
  unfold second Action.kinetic
  ring

theorem second_bound (k : Law ρ J L) (z : ℝ × Space) :
    Action.kinetic ρ J z.1 z.2 ≤ second L z := by
  have q := pythagoras k z (bulk ρ J z)
  simp only [sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),zero_mul,add_zero] at q
  exact sub_nonneg.mp (q ▸ integral_nonneg (fun _ => sq_nonneg _))

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
