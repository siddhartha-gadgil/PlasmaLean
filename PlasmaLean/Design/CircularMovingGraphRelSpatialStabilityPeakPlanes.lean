/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakDensity

/-! # Absolute section density independently of angular activation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Stability.Peak MeteredRun Flights GraphMetric.Dilation
variable {κ : ℝ≥0} {ρ A : ℝ}


theorem observation_plane (late : Late r.run M) (sg : Sample.Singular L angle)
    (he : 0 < ε) (ht : t ∈ Icc (0:ℝ) 10)
    (sh : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) (p : 1 ≤ Λ) :
    ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light), plane (observation r t) z ≤
      (cap ε par N M * areaCost κ ρ) * Λ := by
  have l := cap_nonneg ε par N M
  obtain ⟨g,i,a,j,b⟩ := area sh pr p
  have e : ∀ᵐ z : ℝ × Cone.Tangent ∂volume.prod volume,
      (sheetReading r t (slice z.swap) = observation r t (slice z.swap)) ∧
      observation r t (slice z.swap) ≤ cap ε par N M :=
    (slice_preserving.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae
      ((sheet_reading r he ht).and (physical_observation late w.field_continuous sg he ht))
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod e)] with y m k
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,plane]
  refine (norm_integral_le_of_norm_le (i.const_mul (cap ε par N M)) ?_).trans ?_
  · filter_upwards [k] with q hq
    rw [Real.norm_of_nonneg (show 0 ≤ observation r t (slice (q,y)) from abs_nonneg _)]
    by_cases h : slice (q,y) ∈ MeteredRun.collar w.v Λ 13
    · have incl : MeteredRun.collar w.v Λ 13 ⊆ MeteredRun.collar w.v Λ (SI.light*13) :=
        cthickening_mono (by norm_num [SI.light]) _
      exact hq.2.trans (le_mul_of_one_le_right l (b q y m (incl h)))
    have v : sheetReading r t (slice (q,y)) = observation r t (slice (q,y)) := hq.1
    rw [← v,sheetReading,indicator_of_notMem h]
    exact mul_nonneg l (a _)
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left j l

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
