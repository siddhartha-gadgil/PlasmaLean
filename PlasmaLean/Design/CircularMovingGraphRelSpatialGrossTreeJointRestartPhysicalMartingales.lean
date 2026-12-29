/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalGenerator

/-! # The laboratory generator and conversion compensator share one observable filtration -/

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

namespace Dilated

variable {z₀ : Book} {μ₀ : Measure Book} {ℓ : ℝ}

variable {ξ : ℝ → ℝ} {φ ψ : Space → ℝ}


/-- The conversion and the motion are both observed through the actual
phase samples. This law does not make the uniformization variables
observable. The strict count excludes survivors at the pulse end. -/
structure Martingales (p : 0 < κ) (i : Fin 4) (E B : ℝ → Space → Space)
    (ν : ℝ → ℝ) (a : State → ℝ) (μ : Measure Book) : Prop where
  finite : IsFiniteMeasure μ
  known : StronglyAdapted (view p) (fun u z => phaseAt κ z u.val)
  count : ∃ Y : Duration κ → Book → ℝ, Martingale Y (view p) μ ∧
    ∀ᵐ z ∂μ, ∀ u : Duration κ, Y u z = conversionValue κ a z u.val
  motion : ∀ ξ : ℝ → ℝ, ∀ φ ψ : Space → ℝ, ContDiff ℝ ∞ ξ → ContDiff ℝ ∞ φ →
    ContDiff ℝ ∞ ψ → Solves p μ (observable ξ φ ψ) (operator i E B ν ξ φ ψ)

theorem martingales (q : Complete D y i a J F U r Q) (d : Regular D) (p : 0 < κ) :
    Martingales p i (Dilute.field κ y.E) (Dilute.field κ y.B)
      (fun l => y.ν i l / κ) a (law κ Q) := by
  have := q.joined.finite
  refine ⟨?_,phase_adapted p,conversion q p,?_⟩
  · unfold law population
    infer_instance
  intro ξ φ ψ h f b
  have m : ContDiff ℝ ∞ (timeProbe κ ξ) :=
    h.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => κ*t))
  have n : ContDiff ℝ ∞ (Dilute.probe κ φ) :=
    f.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Space => κ • x))
  exact pullback q p d (tensor_mem y i m n b) (fun _ => rfl) (operator_expand p y i h f ψ)

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
