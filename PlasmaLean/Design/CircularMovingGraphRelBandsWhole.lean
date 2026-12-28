/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsReading

/-! # The whole-slab reading as one spatial integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval NNReal
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Bands GraphMetric.Cuts MeteredRun

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


def timeDensity (u : ℝ) (x : Space) :=
  (2*u)⁻¹ * ∫ t in Ioc 0 10, sheetReading r t x

theorem timeDensity_meas (he : 0 < ε) (pl : 0 < Λ) (u : ℝ) :
    Measurable (timeDensity r u) := by
  have q := sheet_meas r he pl
  exact (measurable_const (a:=(2*u)⁻¹)).mul
    q.stronglyMeasurable.integral_prod_left.measurable

theorem timeDensity_int (he : 0 < ε) (pl : 0 < Λ) (u : ℝ) :
    Integrable (timeDensity r u) := by
  have q := sheet_int r he pl univ
  rw [Measure.restrict_univ] at q
  exact q.integral_prod_right.const_mul _

theorem timeDensity_pos {u : ℝ} (p : 0 < u) (x : Space) : 0 ≤ timeDensity r u x :=
  mul_nonneg (by positivity) (integral_nonneg fun t => sheet_nonneg r t x)

theorem timeDensity_off (pl : 0 < Λ) (u : ℝ) (x : Space)
    (h : x ∉ sheetBand w.Ψ w.i Λ 13 ∪ sheetBand w.Ψ w.o Λ 13) :
    timeDensity r u x = 0 := by
  have e : x ∉ collar w.v Λ 13 := fun m => h (collar_in_bands w pl 13 m)
  simp [timeDensity,sheetReading,indicator_of_notMem e]

theorem amount_integral (he : 0 < ε) (pl : 0 < Λ) (J : Set Space) (u : ℝ) :
    (2*u)⁻¹ * (∫ t in Ioc 0 10, ∫ x in J, observation r t x) =
      ∫ x in J, timeDensity r u x := by
  unfold timeDensity
  rw [integral_const_mul,← integral_integral_swap (sheet_int r he pl J)]
  refine congrArg ((2*u)⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact integral_congr_ae (ae_restrict_of_ae (sheet_reading r he (Ioc_subset_Icc_self ht)).symm)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
