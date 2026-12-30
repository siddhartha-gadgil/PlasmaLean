/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalCost

/-! # Localized first-contact estimate for the whole active lifetime -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

theorem incoming_bound (d : Cuts.Regular D) (h : u ∈ tests y i) (pa : 0 < a) :
    (∫ s, Window.cut a (u.1 s) ∂incoming D y i 0 10) ≤
      (incoming D y i 0 10).real {s | u.1 s < 4*a} := by
  have := incoming_finite d y i 0 10
  have c := (regularity d h).1
  have m : MeasurableSet {s | u.1 s < 4*a} := c.measurable measurableSet_Iio
  have j := incoming_inside d y i (by norm_num : (0:ℝ) ≤ 10)
  have f : Integrable (fun s => Window.cut a (u.1 s)) (incoming D y i 0 10) :=
    compact_int (Gross.Tree.Kinetic.compact d y i 0 10) j
      ((Window.cut_smooth a).continuous.comp c)
  have b := (integrable_const (μ:=incoming D y i 0 10) (1:ℝ)).indicator m
  refine le_trans (integral_mono f b ?_) ?_
  · intro s
    by_cases i : u.1 s < 4*a
    · rw [indicator_of_mem (show s ∈ {s | u.1 s < 4*a} from i)]
      exact (Window.cut_range _ _).2
    rw [indicator_of_notMem (show s ∉ {s | u.1 s < 4*a} from i)]
    exact (Window.cut_zero pa (le_of_not_gt i)).le
  rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one]

/-- For a scalar jet, first contact with the sublevel `a` is controlled
by entry in the enlarged sublevel and the one-sided generator cost in
the scalar transition region only. No sign hypothesis on the jet itself. -/
theorem localized (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (h : u ∈ tests y i) (pa : 0 < a) {E : Set Book}
    (j : ∀ᵐ z ∂P, z ∈ E →
      ∃ t ∈ Icc (z first).1 (z last).1 ∩ I, u.1 (travel z t) ≤ a) :
    P.real E ≤ (incoming D y i 0 10).real {s | u.1 s < 4*a} +
      ∫ s, collarCost y i u a s ∂occupied D y i 0 10 := by
  refine le_trans (detected d p h (Window.cut_smooth a) (fun _ _ =>
    (Window.cut_range _ _).1) ?_) (add_le_add (incoming_bound d h pa)
      (integral_mono (chain_integrable d h (Window.cut_smooth a)).pos_part (cost_integrable d h a)
        (chain_bound y i u pa)))
  filter_upwards [j] with z k l
  obtain ⟨t,m,v⟩ := k l
  exact ⟨t,m,(Window.cut_one pa v).ge⟩

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
