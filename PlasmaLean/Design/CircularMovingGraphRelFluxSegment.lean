/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxSpan

/-! # Space-time displacement along a light ray -/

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


namespace Grey


open Bath

namespace Medium

variable (m : Medium)

variable {X : Type} [TopologicalSpace X]

theorem continuous_exchange (b : ℝ) {z v : X → Space} (cz : Continuous z)
    (cv : Continuous v) {f : X → ℝ} (h : Continuous f) :
    Continuous (fun y => m.exchange b (f y) (z y) (v y)) :=
  (m.cj.comp (h.prodMk cz)).sub ((m.ca.comp (h.prodMk cz)).mul
    (m.continuous_intensity b cz cv h))

/-- Average rate along the ray from (s−h,z) to (s,z+h v). -/
def segment (b : ℝ) (z v : Space) (h s : ℝ) :=
  average (fun r => m.exchange b r (z-(s-h) • v+r • v) v) s h

theorem segment_zero (b : ℝ) (z v : Space) (s : ℝ) :
    m.segment b z v 0 s = m.exchange b s z v := by
  rw [segment,average_zero,sub_zero,sub_add_cancel]

theorem segment_cont (b : ℝ) (z v : Space) :
    Continuous (Function.uncurry (m.segment b z v)) := by
  apply continuous_average (f:=fun x : ℝ × ℝ => fun r =>
    m.exchange b r (z-(x.2-x.1) • v+r • v) v) continuous_snd' continuous_snd continuous_fst
  where
    continuous_snd' : Continuous (fun w : (ℝ × ℝ) × ℝ =>
        m.exchange b w.2 (z-(w.1.2-w.1.1) • v+w.2 • v) v) :=
      m.continuous_exchange b (by fun_prop) continuous_const continuous_snd

theorem displacement (b : ℝ) (z v : Space) (h s : ℝ) :
    m.intensity b s (z+h • v) v = m.intensity b (s-h) z v + h*m.segment b z v h s := by
  have e := m.conservation b (s-h) s (z-(s-h) • v) v
  have r : z-(s-h) • v+s • v = z+h • v := by rw [sub_smul]; abel
  rw [r,sub_add_cancel,average_span _ s h] at e
  unfold segment
  linarith only [e]

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
