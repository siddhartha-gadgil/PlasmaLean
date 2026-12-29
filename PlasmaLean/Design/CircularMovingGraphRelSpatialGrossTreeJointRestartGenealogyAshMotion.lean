/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyAshTest

/-! # Tensor generators and the thermal state before activation -/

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
set_option synthInstance.maxSize 512


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


variable {s₀ : Parents σ Q}

namespace Descendants

variable (l : Descendants s₀)


open Dilated

variable {p : 0 < κ} {j₁ j₂ : Duration κ} {B₀ : Set Chain} {f₁ : Duration κ → Family → ℝ}

variable {Y₁ : I → Book → ℝ}

def thermalOperator (κ : ℝ) (y : SI.System W)
    (ξ : ℝ → ℝ) (φ ψ : Space → ℝ) :=
  Dilated.operator 3 (Dilute.field κ y.E) (Dilute.field κ y.B) (fun r => y.ν 3 r/κ) ξ φ ψ

theorem thermal_motion (q : Begun σ F U r Q) (p : 0 < κ)
    {ξ : ℝ → ℝ} {φ ψ : Space → ℝ}
    (h : ContDiff ℝ ∞ ξ) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) :
    ∃ N : Duration κ → Chain → ℝ, Martingale N (filtration p) (l.physical κ) ∧
      ∀ᵐ z ∂l.physical κ, Continuous (fun j => N j z) ∧
        ∀ j : Duration κ, N j z =
          thermalValue κ (Dilated.observable ξ φ ψ) (thermalOperator κ y ξ φ ψ) z j.val := by
  have m : ContDiff ℝ ∞ (timeProbe κ ξ) :=
    h.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => κ*t))
  have n : ContDiff ℝ ∞ (Dilute.probe κ φ) :=
    f.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Space => κ • x))
  exact l.thermal_test q p (tensor_mem y 3 m n g) (fun _ => rfl) (operator_expand p y 3 h f ψ)

theorem prethermal (p : 0 < κ) :
    ∀ᵐ z ∂l.joint, ∀ j : Duration κ, j.val ≤ endTime κ z.2.1.1 →
      phaseAt κ z.1.1 j.val = inlet κ z.1.1 ∧
      ∀ G, Dilated.exposure κ G z.1.1 j.val = 0 := by
  filter_upwards [l.ash_clock,l.ash_pull l.thermal.toProcess.histories] with z h v j e
  have a : j.val ≤ Dilated.launch κ z.1.1 := by
    rw [Dilated.launch,h.2.1]
    exact e
  have b : j.val/κ ≤ (z.1.1 first).1 := (div_le_iff₀' p).mpr a
  refine ⟨?_,?_⟩
  · rw [phaseAt,v.2.2.2.1 (j.val/κ) ⟨(instantAt p j).property.1,b⟩,inlet]
  intro G
  rw [Dilated.exposure,Ioc_eq_empty_of_le ((min_le_left ..).trans a),setIntegral_empty]

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
