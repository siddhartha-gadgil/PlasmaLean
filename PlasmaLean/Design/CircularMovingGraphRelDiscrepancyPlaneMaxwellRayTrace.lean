/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellSignal

/-! # Agreement of the driven mode on each terminal slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable {T t σ : ℝ} {j F : ℝ × ℝ → ℝ}

/-- Driven transport is continuous along almost every ray, even when the
launch has a jump and the current is merely bounded and measurable. -/
theorem ray_continuous (h : Line.Bounded j) (σ x : ℝ) (p : 0 ≤ T) :
    ContinuousOn (fun s => Line.driven σ j (s,x+σ*s)) (Icc 0 T) := by
  have g := ((h.interval σ x T).absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc).continuousOn.neg
  rw [uIcc_of_le p] at g
  exact g.congr fun s hs => Line.driven_on σ x j hs.1

theorem ray_trace (h : Line.Bounded j) (u : Continuous F) (p : 0 < T)
    (a : ∀ᵐ z ∂Planar.slab T, F z = Line.driven σ j z) :
    ∀ᵐ x : ℝ, ∀ t ∈ Icc 0 T, F (t,x+σ*t) = Line.driven σ j (t,x+σ*t) := by
  have g := (Line.shear_preserves σ T).quasiMeasurePreserving.ae a
  have y : ∀ᵐ x : ℝ, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      F (t,x+σ*t) = Line.driven σ j (t,x+σ*t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae g)
  filter_upwards [y] with x hx
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hx
  have c : Continuous (fun t => F (t,x+σ*t)) := u.comp (by fun_prop)
  exact fun _ ht => Measure.eqOn_Icc_of_ae_eq volume p.ne hx c.continuousOn
    (ray_continuous h σ x p.le) ht

theorem mode_trace (h : Line.Bounded j) (u : Continuous F) (p : 0 < T)
    (a : ∀ᵐ z ∂Planar.slab T, F z = Line.driven σ j z) (ht : t ∈ Icc 0 T) :
    ∀ᵐ x : ℝ, F (t,x) = Line.driven σ j (t,x) := by
  have v := (measurePreserving_sub_right volume (σ*t)).quasiMeasurePreserving.ae
    (ray_trace h u p a)
  filter_upwards [v] with x hx
  simpa only [sub_add_cancel] using hx t ht

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
