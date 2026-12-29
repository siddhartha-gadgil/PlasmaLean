/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyFlat

/-! # Compensated conversion and kinetic motion in the common physical filtration -/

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

/-- The conversion clock and the full tensor generator can be tested
against the same physical filtration including the progressive ash
history. Neither process looks inside the restart algorithm. -/
structure Shared (p : 0 < κ) (E B : ℝ → Space → Space) (ν : ℝ → ℝ)
    (a : State → ℝ) (μ : Measure Chain) : Prop where
  count : ∃ N : Duration κ → Chain → ℝ, Martingale N (filtration p) μ ∧
    ∀ᵐ z ∂μ, ∀ u : Duration κ, N u z = conversionValue κ a (fast z) u.val
  kinetic : ∀ ξ : ℝ → ℝ, ∀ φ ψ : Space → ℝ, ContDiff ℝ ∞ ξ → ContDiff ℝ ∞ φ →
    ContDiff ℝ ∞ ψ →
    ∃ N : Duration κ → Chain → ℝ, Martingale N (filtration p) μ ∧
      ∀ᵐ z ∂μ, Continuous (fun u => N u z) ∧
        ∀ u : Duration κ, N u z = kineticValue κ (Dilated.observable ξ φ ψ)
          (Dilated.operator 3 E B ν ξ φ ψ) (fast z) u.val

theorem shared (q : Begun σ F U r Q) (d : Regular D) (p : 0 < κ) :
    Shared p (Dilute.field κ y.E) (Dilute.field κ y.B)
      (fun v => (α 4 / v^3)/κ) (conversion b w) (l.physical κ) := by
  have s := s₀.physical_equations q d p
  have m := (l.physical_family κ).quasiMeasurePreserving
  constructor
  · obtain ⟨N,h,e⟩ := s.count
    refine ⟨_,l.lift_stopped q h ?_,m.ae e⟩
    filter_upwards [e] with z v i j le a
    rw [v i,v j]
    exact flat_count le a
  intro ξ φ ψ u f g
  obtain ⟨N,h,e⟩ := s.kinetic ξ φ ψ u f g
  refine ⟨_,l.lift_stopped q h ?_,m.ae e⟩
  filter_upwards [e,flat_kinetic (s₀:=s₀) q p (Dilated.observable ξ φ ψ)
    (Dilated.operator 3 (Dilute.field κ y.E) (Dilute.field κ y.B)
      (fun v => (α 4 / v^3)/κ) ξ φ ψ)] with z v a i j le t
  rw [v.2 i,v.2 j]
  exact a i j le t

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
