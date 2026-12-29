/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartSymmetry

/-! # The prior prefix depends on a new excursion through its entry alone -/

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

def jointMark (F : Measure Book) (a : State → ℝ) (G : Kernel State Run) :=
  ((decisions F a) ⊗ₘ G.comap (start ∘ Prod.fst) (start_meas.comp measurable_fst)).map
    Prod.swap

theorem Chain.reverse [IsMarkovKernel K] (c : Chain F a J r K Q) :
    ∃ G : Kernel State Run, IsMarkovKernel G ∧ Join.draw K Q = jointMark F a G := by
  have := c.finite
  have : IsFiniteMeasure (J + returned F a) := c.current ▸ inferInstance
  have : IsFiniteMeasure (decisions F a) := c.marked ▸ inferInstance
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  have : StandardBorelSpace Arc := inferInstance
  have : StandardBorelSpace Run := inferInstance
  have : Nonempty Run := ⟨Join.seed r (start r)⟩
  obtain ⟨L,k,v⟩ := Join.fibres (μ:=Q) measurable_fst
  rw [← Measure.fst,c.current] at v
  refine ⟨L,k,relative_product_flip measurable_fst (start_meas.comp measurable_fst) v ?_⟩
  have m : Measurable (fun y : Arc × Bool => ((start ∘ Prod.fst) y,y)) :=
    (start_meas.comp measurable_fst).prodMk measurable_id
  rw [← c.marked,Measure.snd,Measure.map_map m measurable_snd]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [c.attached] with u h
  exact Prod.ext h.symm rfl

def filing (r : Arc) (p : Arc × Run) : Visit := (before r (Join.length p.2) p.2,p.1)

theorem filing_meas (r : Arc) : Measurable (filing r) :=
  (choose_meas (f:=before r) (before_meas r)
    (Join.length_meas.comp measurable_snd) measurable_snd).prodMk measurable_fst

def paired (r : Arc) (G : Kernel State Run) (μ : Measure Arc) :=
  (μ ⊗ₘ G.comap start start_meas).map (filing r)

theorem paired_apply [SFinite μ] (r : Arc) (G : Kernel State Run) [IsMarkovKernel G]
    (e : MeasurableSet E) :
    paired r G μ E = ∫⁻ x, G (start x) ((fun h => filing r (x,h)) ⁻¹' E) ∂μ := by
  rw [paired,Measure.map_apply (filing_meas r) e,
    Measure.compProd_apply (filing_meas r e)]
  rfl
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
