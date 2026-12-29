/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartReverse

/-! # Reverse factorization of every visit and of the final visit -/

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

def chance (r : Arc) (G : Kernel State Run) (E : Set Visit) (x : Arc) :=
  G (start x) ((fun h => filing r (x,h)) ⁻¹' E)

theorem chance_meas (r : Arc) (G : Kernel State Run) [IsMarkovKernel G] (e : MeasurableSet E) :
    Measurable (chance r G E) :=
  Kernel.measurable_kernel_prodMk_left (κ:=G.comap start start_meas) (filing_meas r e)

theorem reverse_mark [IsFiniteMeasure (decisions F a)] (r : Arc)
    {V : Set (Arc × Bool)} (m : MeasurableSet V) :
    ((jointMark F a G).restrict (Prod.snd ⁻¹' V)).map (atDraw r) =
      paired r G ((decisions F a).restrict V).fst := by
  ext E e
  have j := (draw_meas r e).inter (measurable_snd m)
  rw [Measure.map_apply (draw_meas r) e,Measure.restrict_apply (draw_meas r e),
    jointMark,Measure.map_apply measurable_swap j,Measure.compProd_apply (measurable_swap j),
    paired_apply _ _ e,Measure.fst]
  change _ = ∫⁻ x, chance r G E x ∂((decisions F a).restrict V).map Prod.fst
  rw [lintegral_map (chance_meas r G e) measurable_fst,← lintegral_indicator m]
  apply lintegral_congr
  intro y
  by_cases h : y ∈ V
  · rw [indicator_of_mem h]
    have q : Prod.mk y ⁻¹' (Prod.swap ⁻¹' (atDraw r ⁻¹' E ∩ Prod.snd ⁻¹' V)) =
        (fun z => filing r (y.1,z)) ⁻¹' E := by
      ext z
      exact and_iff_left h
    rw [q]
    rfl
  have q : Prod.mk y ⁻¹' (Prod.swap ⁻¹' (atDraw r ⁻¹' E ∩ Prod.snd ⁻¹' V)) = ∅ := by
    ext z
    exact iff_false_intro (fun w => h w.2)
  rw [q,measure_empty,indicator_of_notMem h]

theorem Chain.factor [IsMarkovKernel K] (c : Chain F a J r K Q) :
    ∃ G : Kernel State Run, IsMarkovKernel G ∧
      Restart.readings r (Join.done state K Q) = paired r G (arcs F) ∧
      (Join.done state K Q).map (atEnd r) = paired r G (stops F a) := by
  have := c.finite
  have : IsFiniteMeasure (decisions F a) := c.drawn ▸ inferInstance
  obtain ⟨G,k,z⟩ := c.reverse
  refine ⟨G,k,?_,?_⟩
  · have j := reverse_mark (F:=F) (a:=a) (G:=G) r MeasurableSet.univ
    rw [preimage_univ,Measure.restrict_univ,Measure.restrict_univ] at j
    rw [c.readings,z,j,← c.drawn,c.uses]
  rw [last_reading,z,Join.unfinished,← preimage_compl,
    reverse_mark r Join.measurable_more.compl,decisions,Join.marked_last]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
