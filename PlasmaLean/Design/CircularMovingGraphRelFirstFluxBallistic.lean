/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxResponse

/-! # Ballistic transfer at a pressure cut averaged over all launch momenta -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

namespace Surface

variable (b : Surface D) (a : Probes D)

def ballistic (D : Set Space) (g : Space → ℝ) (t : ℝ) (v : Space) :=
  ((∫ x in D, g x) - (∫ x in D, g (x+t • v))) / t

theorem ballistic_measurable {g : Space → ℝ} (c : Continuous g) :
    Measurable (ballistic D g t) := by
  have j : Continuous (fun p : Space × Space => g (p.2+t • p.1)) := by fun_prop
  exact (measurable_const.sub
    (j.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict D)).measurable).div_const t

theorem ballistic_bound (h : t ∈ Ioc (0:ℝ) 1) (v : Space) :
    ‖ballistic D (a.g t) t v‖ ≤ b.area * ‖v‖ := by
  rw [ballistic,b.sweep ((a.smooth _ h).of_le (by simp)) (a.compact _ h) (a.range _ h) v h.1]
  exact b.average_bound (a.range _ h) v t

variable {μ : Measure Space} [IsFiniteMeasure μ] {m : ℝ} {w : Space → ℝ}

theorem ballistic_limit (s : Spherical μ) (r : Radial w)
    (j : Measurable w) (h : Integrable (fun x => w x * speed m x) μ) :
    Tendsto (fun t => ∫ x, w x * ballistic D (a.g t) t (Profile.speedVector m x) ∂μ)
      (𝓝[>] 0) (𝓝 (b.area * ((∫ x, w x * speed m x ∂μ)/4))) := by
  rw [← b.loss_average s r j h]
  have m₀ : Measurable (Profile.speedVector m) := by unfold Profile.speedVector shellK; fun_prop
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖w x * speed m x‖ * b.area) _ _ (h.norm.mul_const _)
  · exact ae_of_all _ fun x => (b.translation a _).const_mul _
  · filter_upwards [Prompt.short_time] with t e
    exact (j.mul ((ballistic_measurable (a.smooth t e).continuous).comp m₀)).aestronglyMeasurable
  filter_upwards [Prompt.short_time] with t e
  filter_upwards with x
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ speed m x from norm_nonneg _),
    mul_assoc,mul_comm (speed m x)]
  exact mul_le_mul_of_nonneg_left (b.ballistic_bound a e _) (norm_nonneg _)

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
