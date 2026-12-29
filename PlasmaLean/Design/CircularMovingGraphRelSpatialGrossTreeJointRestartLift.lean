/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartReadout

/-! # Almost every projected history lifts to a complete physical trajectory -/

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

variable {g : State → ℝ} {H : Measure Run}

/-- Disintegrate the graph, allowing the path property to include an
uncountable family of times without assuming its image is Borel. -/
theorem graph_lift {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] [MeasurableEq Z] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Z} (m : Measurable f) {P : Ω → Prop} (v : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂μ.map f, ∃ x, f x = y ∧ P x := by
  let w : Ω → Z × Ω := fun x => (f x,x)
  have b : Measurable w := m.prodMk measurable_id
  let N := μ.map w
  have s : N.map Prod.snd = μ := by
    rw [show N = μ.map w from rfl,Measure.map_map measurable_snd b]
    exact Measure.map_id
  have p : N.fst = μ.map f := Measure.map_map measurable_fst b
  have j : ∀ᵐ z ∂N, P z.2 :=
    ae_of_ae_map (f:=Prod.snd) (p:=P) measurable_snd.aemeasurable (s.symm ▸ v)
  have l : ∀ᵐ z ∂N, f z.2 = z.1 :=
    (ae_map_iff b.aemeasurable (measurableSet_eq_fun
      (m.comp measurable_snd) measurable_fst)).mpr (ae_of_all _ fun _ => rfl)
  have c := l.and j
  rw [← Measure.disintegrate N N.condKernel] at c
  rw [← p]
  filter_upwards [Measure.ae_ae_of_ae_compProd c] with y k
  exact k.exists

theorem Complete.lift (q : Complete D y i a J F U r Q)
    {P : Run → Prop} (v : ∀ᵐ h ∂Q, P h) :
    ∀ᵐ z ∂Q.map project, ∃ h, project h = z ∧ P h := by
  have := q.joined.finite
  have : StandardBorelSpace Arc := inferInstance
  have : StandardBorelSpace (ℕ → Arc) := inferInstance
  have : StandardBorelSpace Run := inferInstance
  exact graph_lift project_meas v

theorem Complete.projected (q : Complete D y i a J F U r Q) :
    ∀ᵐ z ∂Q.map project, ∃ h, project h = z ∧ Dynamics D y i h :=
  q.lift q.dynamics
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
