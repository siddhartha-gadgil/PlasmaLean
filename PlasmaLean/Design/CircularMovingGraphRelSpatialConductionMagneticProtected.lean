/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticInterior

/-! # An interior ball protected throughout the pulse -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b δ Λ r : ℝ} {w : Space} {d : Device τ b}

/-- Dilate a reference ball by the SI scale. -/
def comparisonSet (w : Space) (r Λ : ℝ) : Set Space :=
  Dilation.back (SI.light*Λ) ⁻¹' ball w r

/-- A region where comparison with every launch value on the outer
surface survives the entire pulse. -/
structure ComparisonBall (d : Device τ b) (δ : ℝ) (w : Space) (r Λ : ℝ) : Prop where
  scale : 0 < Λ
  radius : 0 < r
  op : IsOpen (comparisonSet w r Λ)
  quiet : comparisonSet w r Λ ⊆ quietCore d.v (SI.light*Λ)
  compare : ∀ z ∈ comparisonSet w r Λ, ∀ q, (d.l*‖d.F q‖)^2 <
    ‖d.v.field d.H (Dilation.back (SI.light*Λ) z)‖^2 + squareCost δ

theorem comparison_protected (d : Device τ b)
    (cmp : TraceComparison pulsePermeability 512696.52288 δ d.v d.H) :
    ∃ (w : Space) (r : ℝ), 0 < r ∧ ∀ᶠ Λ : ℝ in atTop, ComparisonBall d δ w r Λ := by
  obtain ⟨w,r,pr,s,k⟩ := comparison_ball d cmp
  refine ⟨w,r,pr,?_⟩
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have g := scales.eventually (deep d.v (isCompact_closedBall _ _) s (SI.light*23))
  filter_upwards [eventually_gt_atTop (0:ℝ),g] with Λ pl e
  have o : IsOpen (comparisonSet w r Λ) :=
    isOpen_ball.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
      unfold Dilation.back; fun_prop)
  refine ⟨pl,pr,o,?_,fun _ hz => k _ hz⟩
  intro z hz
  have hz' : Dilation.back (SI.light*Λ) z ∈ ball w r := hz
  have u := ball_subset_closedBall hz'
  exact ⟨s u,e u⟩

theorem ComparisonBall.volume_eq (u : ComparisonBall d δ w r Λ) :
    volume.real (comparisonSet w r Λ) = (SI.light*Λ)^3 * volume.real (ball w r) := by
  have e := integral_pullback (fun _ => (1:ℝ)) (ball w r) (mul_pos light_pos u.scale)
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e
  exact e

theorem ComparisonBall.volume_pos (u : ComparisonBall d δ w r Λ) :
    0 < volume.real (comparisonSet w r Λ) := by
  rw [u.volume_eq]
  exact mul_pos (pow_pos (mul_pos light_pos u.scale) _)
    (ENNReal.toReal_pos (measure_ball_pos volume _ u.radius).ne' measure_ball_lt_top.ne)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
