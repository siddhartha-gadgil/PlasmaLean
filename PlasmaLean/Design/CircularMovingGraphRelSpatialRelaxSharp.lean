/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxDerivative
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionBand

/-! # Sharp interval profiles and the current in amperes -/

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
namespace Relaxation

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}

variable {τ b₀ c ε : ℝ} {d : Device τ b₀}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)


def sharp (a b : ℝ) := (Ioo a b).indicator (fun _ => (1:ℝ))

theorem sharp_range (a b t : ℝ) : sharp a b t ∈ Icc (0:ℝ) 1 := by
  by_cases k : t ∈ Ioo a b <;> simp [sharp,k]

theorem sharp_bound (a b t : ℝ) : ‖sharp a b t‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (sharp_range _ _ _).1]
  exact (sharp_range _ _ _).2

theorem weighted_sharp (D a b : ℝ) : Measurable (Conduction.weighted D (sharp a b)) := by
  unfold Conduction.weighted sharp
  exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioo).comp
    (measurable_const.mul measurable_id))

theorem restore (a b : ℝ) {D : ℝ} (p : 0 < D) (s : ℝ) :
    Conduction.weighted D (sharp a b) s =
      D⁻¹ * (Ioo (D*a) (D*b)).indicator (fun _ => (1:ℝ)) s := by
  have z : D⁻¹*s ∈ Ioo a b ↔ s ∈ Ioo (D*a) (D*b) := by
    simp only [mem_Ioo, inv_mul_eq_div,lt_div_iff₀ p, div_lt_iff₀ p]
    rw [mul_comm a,mul_comm b]
  simp only [Conduction.weighted,sharp,indicator,z]

theorem sharp_eq (he : 0 < ε) (pl : 0 < Λ) (ht : t ∈ Icc (0:ℝ) 10) (a b : ℝ) :
    currentSI r (cut (sharp a b)) t =
      (∫ y in Ioo (SI.light*Λ*a) (SI.light*Λ*b), Conduction.amperes r t y) /
        (SI.light*Λ) := by
  have p := mul_pos light_pos pl
  rw [Conduction.current_eq r pl,plane_weight (flow_slice r he pl ht).1 (weighted_sharp ..)
    (weighted_bound p (sharp_bound a b)),← inv_mul_eq_div,← integral_indicator measurableSet_Ioo,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [restore a b p,mul_assoc]
  by_cases h : y ∈ Ioo (SI.light*Λ*a) (SI.light*Λ*b) <;> simp [h,Conduction.amperes]

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
