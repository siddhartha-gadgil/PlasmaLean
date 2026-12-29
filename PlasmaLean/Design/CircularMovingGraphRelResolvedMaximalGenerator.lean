/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalWeierstrass

/-! # Integrability of the chain-rule generator under singular angular diffusion -/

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

variable {ψ : ℝ → ℝ}

def chain (y : SI.System W) (i : Fin 4) (u : Gross.Transition.Jet Gross.Tree.Kinetic.State)
    (ψ : ℝ → ℝ) (s : Gross.Tree.Kinetic.State) :=
  deriv ψ (u.1 s) * u.2.1 s + deriv (deriv ψ) (u.1 s) *
    Gross.Transition.Jet.bracket (frequency y i) u u s

def variation (y : SI.System W) (i : Fin 4) (u : Gross.Transition.Jet Gross.Tree.Kinetic.State)
    (s : Gross.Tree.Kinetic.State) :=
  |u.2.1 s| + |Gross.Transition.Jet.bracket (frequency y i) u u s|

theorem bounded_product (d : Cuts.Regular D) {f : Gross.Tree.Kinetic.State → ℝ}
    (c : Continuous f) (k : Integrable g (occupied D y i 0 10)) :
    Integrable (fun s => f s * g s) (occupied D y i 0 10) := by
  obtain ⟨C,m⟩ := (Gross.Tree.Kinetic.compact d y i 0 10).exists_bound_of_continuousOn c.continuousOn
  exact k.bdd_mul c.aestronglyMeasurable ((occupied_inside d y i 0 10).mono m)

theorem bracket_integrable (d : Cuts.Regular D) (a : u ∈ tests y i) :
    Integrable (Gross.Transition.Jet.bracket (frequency y i) u u) (occupied D y i 0 10) := by
  obtain ⟨c,_,k⟩ := regularity d a
  have h := (regularity d ((Gross.Tree.Kinetic.closed y i).mul _ a _ a)).2.2
  refine ((h.div_const 2).sub (bounded_product d c k)).congr (ae_of_all _ ?_)
  intro s
  simp only [Gross.Transition.Jet.product,Pi.sub_apply]
  ring

theorem variation_integrable (d : Cuts.Regular D) (a : u ∈ tests y i) :
    Integrable (variation y i u) (occupied D y i 0 10) :=
  (regularity d a).2.2.abs.add (bracket_integrable d a).abs

theorem chain_integrable (d : Cuts.Regular D) (a : u ∈ tests y i) (c : ContDiff ℝ 2 ψ) :
    Integrable (chain y i u ψ) (occupied D y i 0 10) := by
  have j : ContDiff ℝ 1 (deriv ψ) := c.deriv'
  obtain ⟨f,_,l⟩ := regularity d a
  exact (bounded_product d (j.continuous.comp f) l).add
    (bounded_product d ((j.continuous_deriv le_rfl).comp f) (bracket_integrable d a))

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
