/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathRadial

/-! # Passage to the exact momentum magnitude, including zero momentum -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

/-- A countable family of smooth approximants to momentum magnitude. -/
def smoothing (n : ℕ) : ℝ := 1 / (n+1:ℝ)

theorem smoothing_pos (n : ℕ) : 0 < smoothing n := by unfold smoothing; positivity

theorem shell_limit (p : Space) :
    Tendsto (fun n => Capped.shellEnergy (smoothing n) p) atTop (𝓝 ‖p‖) := by
  have k : Tendsto smoothing atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((k.pow 2).add_const (‖p‖^2)).sqrt
  rw [zero_pow (by norm_num : 2 ≠ 0),zero_add,Real.sqrt_sq (norm_nonneg p)] at h
  exact h

/-- Use zero as the direction at zero momentum. -/
def direction (p : Space) := ‖p‖⁻¹ • p

theorem direction_limit (p : Space) :
    Tendsto (fun n => Capped.speedField (smoothing n) p) atTop (𝓝 (direction p)) := by
  by_cases e : p = 0
  · simp [e,Capped.speedField,direction]
  exact ((shell_limit p).inv₀ (norm_ne_zero_iff.mpr e)).smul tendsto_const_nhds

theorem direction_bound (p : Space) : ‖direction p‖ ≤ 1 :=
  le_of_tendsto' (direction_limit p).norm (fun n => Capped.speed_bound (smoothing_pos n) _)

def pathElectric (y : SI.System W) (i : Fin 4) (z : Book) (t : ℝ) :=
  electricForce y i t (particlePosition z t)

/-- Signed time derivative of the momentum magnitude in (keV/c)/s.
The field is evaluated along the measured trajectory. -/
def radialRate (y : SI.System W) (i : Fin 4) (z : Book) (t : ℝ) :=
  ⟪direction (particleMomentum z t),pathElectric y i z t⟫

def smoothedRate (y : SI.System W) (i : Fin 4) (z : Book) (n : ℕ) (t : ℝ) :=
  ⟪Capped.speedField (smoothing n) (particleMomentum z t),pathElectric y i z t⟫

theorem pathElectric_meas (y : SI.System W) (i : Fin 4) (z : Book) :
    Measurable (pathElectric y i z) :=
  (electricForce_meas y i).comp (measurable_id.prodMk (measurable_snd.comp (travel_meas z)))

theorem momentum_meas (z : Book) : Measurable (particleMomentum z) :=
  measurable_snd.comp (measurable_snd.comp (travel_meas z))

theorem measurable_pairing {f g : ℝ → Space} (a : Measurable f) (b : Measurable g) :
    Measurable (fun t => ⟪f t,g t⟫) :=
  (show Continuous (fun p : Space × Space => ⟪p.1,p.2⟫) from
    continuous_fst.inner continuous_snd).measurable.comp (a.prodMk b)

theorem radialRate_meas (y : SI.System W) (i : Fin 4) (z : Book) :
    Measurable (radialRate y i z) :=
  measurable_pairing ((momentum_meas z).norm.inv.smul (momentum_meas z)) (pathElectric_meas y i z)

theorem radialRate_bound (y : SI.System W) (i : Fin 4) (z : Book) (t : ℝ) :
    ‖radialRate y i z t‖ ≤ ‖pathElectric y i z t‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (direction_bound _))

theorem radial_integral_limit (y : SI.System W) (i : Fin 4) (z : Book) (r s : ℝ) :
    Tendsto (fun n => ∫ t in Ioc r s, smoothedRate y i z n t) atTop
      (𝓝 (∫ t in Ioc r s, radialRate y i z t)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (y.u i).M) _ (integrable_const _)
  · intro n
    filter_upwards with t
    apply (norm_inner_le_norm _ _).trans
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Capped.speed_bound (smoothing_pos n) _)).trans (electricForce_bound _ _ _ _)
  · filter_upwards with t
    exact (direction_limit _).inner tendsto_const_nhds
  intro n
  exact (measurable_pairing ((Capped.speed_smooth (smoothing_pos n)).continuous.measurable.comp
    (momentum_meas z)) (pathElectric_meas y i z)).aestronglyMeasurable

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
