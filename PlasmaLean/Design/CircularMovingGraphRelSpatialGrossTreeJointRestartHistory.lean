/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartSeen

/-! # The clock filtration observes the physical particle and its lifetime -/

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

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

theorem clock_phase (r : Arc) (j : t < s) :
    Measurable[clockHistory r s] (fun h => phase h t) := by
  intro A m
  have k : Measurable (fun h => phase h t) := phase_meas.comp measurable_prodMk_right
  let V := {x : Visit | t < x.1.1.1 ∧ x.1.1 ∈ A}
  have l : Observed s V :=
    ⟨(measurableSet_lt measurable_const measurable_fst.fst.fst).inter
      (measurable_fst.fst m),fun _ _ _ _ _ _ => Iff.rfl⟩
  have b := inspect_causal j m
  refine ⟨k m,V ∪ {x | inspect t A x},⟨l.meas.union b.meas,?_⟩,?_⟩
  · intro u z t v a d
    exact or_congr (l.causal u z t v a d) (b.causal u z t v a d)
  intro h c n a d
  have e := inspect_reads j r A h c n a d
  change phase h t ∈ A ↔ (t < birth h ∧ Join.origin h ∈ A) ∨ _
  rw [← e]
  change _ ↔ _ ∨ t ∈ Ico (birth h) (finish h) ∧ phase h t ∈ A
  by_cases y : t < birth h
  · simp [phase,y,mem_Ico,y.not_ge]
  rw [c.right a] at d
  have f := ((j.trans_le d).trans_le (c.mono a le_rfl)).trans_eq c.end_time.symm
  simp [y,mem_Ico,le_of_not_gt y,f]

theorem clock_live (r : Arc) (j : t < s) :
    MeasurableSet[clockHistory r s] {h | t ∈ Ico (birth h) (finish h)} := by
  have k : MeasurableSet[clockHistory r s]
      {h | t ∈ Ico (birth h) (finish h) ∧ phase h t ∈ univ} :=
    ⟨((measurableSet_le birth_meas measurable_const).inter
      (measurableSet_lt measurable_const finish_meas)).inter MeasurableSet.univ,
      _,inspect_causal j MeasurableSet.univ,inspect_reads j r univ⟩
  simpa only [mem_univ,and_true] using k

theorem clock_intensity (m : Measurable a) (r : Arc) (j : t < s) :
    Measurable[clockHistory r s] (fun h => intensity a h t) :=
  (m.comp (clock_phase r j)).ennreal_ofReal.indicator (clock_live r j)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
