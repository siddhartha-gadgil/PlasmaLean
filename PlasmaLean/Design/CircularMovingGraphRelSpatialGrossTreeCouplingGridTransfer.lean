/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridBook

/-! # Conditional kinetic identities for the relabelled pair of laws -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}

namespace Grid
variable (p : Grid D y i (schedule F) H K L)
include p

/-- Reindex both endpoints and the occupation on a scheduled interval.
The multiplier sees precisely the observed past. -/
theorem transfer (f : last ∈ F) (j : a ∈ F) (k : b ∈ F) (l : a ≤ b)
    (g : u ∈ tests y i) (w : BoundedContinuousFunction Book ℝ) :
    (∫ z, w (through a z) * u.1 (z b) ∂H.map (readBook F)) -
      (∫ z, w (through a z) * u.1 (z a) ∂H.map (readBook F)) =
      ∫ z in during (instant a) (instant b), w (through a z.1) * u.2.1 z.2 ∂fullSheet F H L := by
  have r := (p.step 0).tests_reg _ g
  have h := w.continuous.measurable.comp (through_cont a).measurable
  have v (c : Stamp) : Measurable (fun z : Book => w (through a z) * u.1 (z c)) :=
    h.mul (r.1.measurable.comp (measurable_pi_apply _))
  have d : Measurable (fun z : Marked => w (through a z.1) * u.2.1 z.2) :=
    (h.comp measurable_fst).mul (r.2.1.comp measurable_snd)
  have q : Measurable[observations (place F a)]
      (fun z => w (through a (readBook F z))) := w.continuous.measurable.comp (through_read j)
  rw [p.restrict_fullSheet f j k l,sheet,
    integral_map (readBook_cont F).measurable.aemeasurable (v b).aestronglyMeasurable,
    integral_map (readBook_cont F).measurable.aemeasurable (v a).aestronglyMeasurable,
    integral_map (readMark_cont F).measurable.aemeasurable d.aestronglyMeasurable]
  exact p.between_dynkin g (place_le k l) q (fun z => w.norm_coe_le_norm _)

/-- All filled observation labels have the required compact support. -/
theorem read_inside : ∀ᵐ w ∂H.map (readBook F), ∀ a, w a ∈ chamber D y i 0 10 := by
  rw [ae_all_iff]
  intro a
  apply (ae_map_iff (readBook_cont F).measurable.aemeasurable
    ((measurable_pi_apply _) (compact (p.step 0).regular y i 0 10).measurableSet)).mpr
  filter_upwards [p.inside] with w h
  exact h (place F a)

/-- Every scheduled pair obeys the full phase support rule. -/
theorem read_pairs (j : a ∈ F) (k : b ∈ F) (l : a ≤ b) :
    ∀ᵐ w ∂H.map (readBook F), feasible (instant a) (instant b) (w a) (w b) := by
  have m : Measurable (fun w : Book => (w a,w b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  apply (ae_map_iff (readBook_cont F).measurable.aemeasurable
    (m (feasible_closed _ _).measurableSet)).mpr
  filter_upwards [p.ordered_pairs] with w h
  rw [← schedule_place j,← schedule_place k]
  exact h _ _ (place_le k l)

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
