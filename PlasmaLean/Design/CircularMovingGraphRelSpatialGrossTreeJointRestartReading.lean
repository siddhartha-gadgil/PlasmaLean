/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartArchive

/-! # The distribution of every visit and its revealed prefix -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

/-- The record of the n-th excursion under a completed history law. -/
def reading (r : Arc) (n : ℕ) (Q : Measure Run) :=
  (Q.restrict (Join.available State Arc n)).map (atVisit r n)

/-- Each history contributes one unit of multiplicity at every excursion. -/
def readings (r : Arc) (Q : Measure Run) := Measure.sum (fun n => reading r n Q)

instance [IsFiniteMeasure Q] (n : ℕ) : IsFiniteMeasure (reading r n Q) := by
  unfold reading
  infer_instance

theorem reading_add (r : Arc) (n : ℕ) (P Q : Measure Run) :
    reading r n (P+Q) = reading r n P + reading r n Q := by
  rw [reading,Measure.restrict_add,Measure.map_add _ _ (visit_meas r n)]
  rfl

theorem reading_seed (r : Arc) (n : ℕ) (J : Measure State) :
    reading r n (J.map (Join.seed r)) = 0 := by
  have k : Join.seed r ⁻¹' Join.available State Arc n = ∅ := by
    ext z
    simp [Join.seed,Join.available,Join.length]
  rw [reading,Measure.restrict_map (Join.seed_meas _) (Join.available_meas n),k,
    Measure.restrict_empty,Measure.map_zero,Measure.map_zero]

theorem reading_extend (r : Arc) (n : ℕ) (P : Measure Trial) :
    reading r n (P.map (Join.extend state)) =
      reading r n P.fst + (P.restrict (Join.count State Arc n)).map (atDraw r) := by
  let V : Set Trial := Prod.fst ⁻¹' Join.available State Arc n
  have m : MeasurableSet V := (Join.available_meas n).preimage measurable_fst
  have b := Join.count_meas (Z:=State) (Y:=Arc) n
  have k : Join.extend state ⁻¹' Join.available State Arc n = V ∪ Join.count State Arc n := by
    ext p
    exact Nat.lt_succ_iff.trans le_iff_lt_or_eq
  have d : Disjoint V (Join.count State Arc n) :=
    disjoint_left.mpr fun _ h z => (show n < _ from h).ne z
  have j := Join.extend_meas state_meas
  rw [reading,Measure.restrict_map j (Join.available_meas n),k,
    Measure.restrict_union d b,Measure.map_add _ _ j,Measure.map_add _ _ (visit_meas r n)]
  congr 1
  · rw [reading,Measure.fst,Measure.restrict_map measurable_fst (Join.available_meas n),
      Measure.map_map (visit_meas r n) measurable_fst,Measure.map_map (visit_meas r n) j]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem m] with p hp
    exact visit_old r p hp
  · rw [Measure.map_map (visit_meas r n) j]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem b] with p hp
    rw [show n = Join.length p.1 from hp]
    exact visit_new r p
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
