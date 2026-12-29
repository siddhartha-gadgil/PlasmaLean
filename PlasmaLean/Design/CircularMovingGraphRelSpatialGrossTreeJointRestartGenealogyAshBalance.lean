/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyThermalValue

/-! # Physical martingale balance including thermal transport and stochastic injection -/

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

variable {ψ : Space → ℝ}

/-- No artificial thermal particle is present before conversion. The
thermal momentum test is driven by the physical post-conversion
generator and the ash-law mean times the fast conversion intensity. -/
theorem ash_balance (q : Begun σ F U r Q) (d : Regular D) (p : 0 < κ)
    (h : ContDiff ℝ ∞ ψ) :
    ∃ N : Duration κ → Chain → ℝ, Martingale N (filtration p) (l.physical κ) ∧
      ∀ᵐ z ∂l.physical κ, ∀ j : Duration κ, N j z =
        measuredAsh κ ψ z j.val - accumulatedAsh κ (thermalOperator κ y 1 1 ψ) z j.val -
          (∫ u, ψ u ∂b.ash.law) *
            Dilated.exposure κ (Dilated.hazard κ (conversion b w)) (fast z) j.val := by
  have := l.physical_finite q κ
  obtain ⟨T,m,e⟩ := l.thermal_motion (ξ:=1) (φ:=1) q p contDiff_const contDiff_const h
  obtain ⟨S,g,f⟩ := l.compensation q d p h.continuous.measurable
    (response_integrable b h.continuous)
  refine ⟨_,m.add g,?_⟩
  filter_upwards [e,f,l.thermal_plus_reward p ψ (thermalOperator κ y 1 1 ψ)]
    with z u v a j
  rw [Pi.add_apply,Pi.add_apply,u.2 j,v j,← add_sub_assoc,a j]

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
