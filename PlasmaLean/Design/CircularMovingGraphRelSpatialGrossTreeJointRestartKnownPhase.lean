/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartFiltration

/-! # Earlier phase observations in the conditional generator law -/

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

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

theorem kinetic_phase (r : Arc) {b₀ j₀ : I} (i : b₀ < j₀) :
    Measurable[kineticHistory r j₀] (fun h => phase h b₀.val) := by
  let t := b₀.val
  have j : t < j₀.val := i
  intro A m
  have k : Measurable (fun h => phase h t) := phase_meas.comp measurable_prodMk_right
  let V := {x : Visit | t < x.1.1.1 ∧ x.1.1 ∈ A}
  have l : Observed j₀.val V :=
    ⟨(measurableSet_lt measurable_const measurable_fst.fst.fst).inter
      (measurable_fst.fst m),fun _ _ _ _ _ _ => Iff.rfl⟩
  have b := inspect_readable r i m
  refine ⟨k m,V ∪ {x | inspect t A x},⟨⟨l.meas.union b.meas,?_⟩,?_⟩,?_⟩
  · intro u z t v a d
    exact or_congr (l.causal u z t v a d) (b.causal u z t v a d)
  · intro w a
    have p := archive_seen r j₀ w
    exact ((measurableSet_lt measurable_const p.fst.fst).inter (p.fst m)).union
      (b.section_meas w a)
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


theorem kinetic_initial (r : Arc) (j : I) :
    Measurable[kineticHistory r j] (Join.origin (Z:=State) (Y:=Arc)) := by
  intro V m
  exact ⟨Join.origin_meas m, (fun x : Visit => x.1.1) ⁻¹' V,
    ⟨⟨measurable_fst.fst m,fun _ _ _ _ _ _ => Iff.rfl⟩,
      fun w _ => (archive_seen r j w).fst m⟩,fun _ _ _ _ _ => Iff.rfl⟩

theorem kinetic_ended (r : Arc) (j : I) :
    MeasurableSet[kineticHistory r j] {h | finish h < j.val} := by
  refine ⟨measurableSet_lt finish_meas measurable_const,∅,
    ⟨⟨MeasurableSet.empty,fun _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ => @MeasurableSet.empty _ (Tags.past Run j)⟩,?_⟩
  intro h c n l z
  rw [c.right l] at z
  exact iff_false_intro ((z.trans (c.mono l le_rfl)).trans_eq c.end_time.symm).not_gt
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
