/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTemporalDevice

/-! # The absolute charge transported through central planes over the full pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Sections

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}



abbrev rangeMeasure := (volume : Measure ℝ).restrict (Ioo (-SI.light) SI.light)

def load (z : ℝ) := ∫ t in Ioc (0:ℝ) 10, ‖sectionCurrent r z t‖

theorem load_nonneg (z : ℝ) : 0 ≤ load r z := integral_nonneg fun _ => norm_nonneg _

variable {r}

theorem TimeControl.throughput (q : TimeControl r M) :
    load r =ᵐ[rangeMeasure] (fun z => ∫ t in Ioc (0:ℝ) 10, ‖amperes r t z‖) := by
  filter_upwards [q.recovery] with z a
  unfold load
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm,setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact integral_congr_ae (a.2.mono (fun _ h => congrArg norm h))

theorem TimeControl.mass (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (d : Detector r 0 SI.light h) :
    Integrable (load r) rangeMeasure ∧
    (∫ z, load r z ∂rangeMeasure) ≤ 10 * (h * (2*SI.light)) := by
  have j : Integrable (Function.uncurry (fun t z => ‖amperes r t z‖))
      ((volume.restrict (Ioc (0:ℝ) 10)).prod rangeMeasure) :=
    ((amperes_space_time r he pl (t:=0) (u:=10) (by simp) (by simp)).norm).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine ⟨j.integral_prod_right.congr q.throughput.symm,?_⟩
  rw [integral_congr_ae q.throughput, ← integral_integral_swap j]
  have b : (∫ _ in Ioc (0:ℝ) 10, h * (2*SI.light)) = 10 * (h * (2*SI.light)) := by
    rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul]
    norm_num
  refine le_trans (integral_mono_ae j.integral_prod_left (integrable_const _) ?_) b.le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
  have k := d.small t (Ioc_subset_Icc_self m)
  rw [reading,strip_origin,div_lt_iff₀ (mul_pos (by norm_num) light_pos)] at k
  exact k.le


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
