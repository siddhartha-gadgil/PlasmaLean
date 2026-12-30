/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableInequality

/-! # Cutoff estimates on position-weighted tests -/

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
open Gross Gross.Tree Gross.Transition
namespace Maximal.Spatial
open Orbit.Magnetic
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t ε : ℝ}
variable {u v : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}
variable {g : Gross.Tree.Kinetic.State → ℝ} {φ ψ : Space → ℝ}

theorem bracket_integrable (d : Cuts.Regular D) (a : u ∈ wide y i) :
    Integrable (Gross.Transition.Jet.bracket (frequency y i) u u) (occupied D y i 0 10) := by
  obtain ⟨c,_,k⟩ := regularity d a
  have h := (regularity d ((closed y i).mul _ a _ a)).2.2
  refine ((h.div_const 2).sub (bounded_product d c k)).congr (ae_of_all _ ?_)
  intro s
  simp only [Gross.Transition.Jet.product,Pi.sub_apply]
  ring

theorem variation_integrable (d : Cuts.Regular D) (a : u ∈ wide y i) :
    Integrable (variation y i u) (occupied D y i 0 10) :=
  (regularity d a).2.2.abs.add (bracket_integrable d a).abs

theorem cost_integrable (d : Cuts.Regular D) (h : u ∈ wide y i) (a : ℝ) :
    Integrable (collarCost y i u a) (occupied D y i 0 10) := by
  obtain ⟨c,_,k⟩ := regularity d h
  exact ((k.neg.pos_part.const_mul (5/(8*a))).add
    ((bracket_integrable d h).abs.const_mul (2/(3*a^2)))).indicator
    (measurableSet_Ioo.preimage c.measurable)

theorem incoming_bound (d : Cuts.Regular D) (h : u ∈ wide y i) (pa : 0 < a) :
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

end Maximal.Spatial

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
