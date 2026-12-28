/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridClock

/-! # The measured conditional equation with the exact full-history occupation clock -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable {J : Kernel Book State}
variable (p : Ledger D y i univ P Q)
include p

variable [IsFiniteKernel J] (d : P ⊗ₘ J = Q)
include d

/-- The full-history conditional occupation kernel realizes every
earlier-history generator test on every sampled interval. -/
theorem kernel_equation (h : a ≤ b) (g : u ∈ tests y i)
    (m : Measurable w) (v : ∀ x, ‖w x‖ ≤ C) :
    (∫ z, w (through a z) * u.1 (z b) ∂P) - (∫ z, w (through a z) * u.1 (z a) ∂P) =
      ∫ z, w (through a z) *
        (∫ x in slot (instant a) (instant b), u.2.1 x ∂J z) ∂P := by
  have := p.finite
  have k : Integrable (fun z : Marked => w (through a z.1) * u.2.1 z.2) (P ⊗ₘ J) := by
    rw [d]
    exact (p.drift_int g).bdd_mul
      ((m.comp (through_cont a).measurable).comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun _ => v _)
  have e : during (instant a) (instant b) = univ ×ˢ slot (instant a) (instant b) := by
    ext z
    exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  rw [p.conditioned h g m v,e,← d,Measure.setIntegral_compProd MeasurableSet.univ
    (slot_meas _ _) k.integrableOn,setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with z
  exact integral_const_mul (w (through a z)) u.2.1

/-- Realizing the prescribed generator, clock and phase sliced laws
requires only one kernel and one law of the countably many observations.
The later representation theorem identifies the conditional phase as
a measurable function of the history and the occupation time. -/
theorem path_clock :
    (∀ᵐ z ∂P, (J z).map Prod.fst = volume.restrict (Ioc (z first).1 (z last).1)) ∧
    ∀ a b : Stamp, a ≤ b → ∀ u ∈ tests y i, ∀ w : Book → ℝ, Measurable w →
      ∀ C : ℝ, (∀ x, ‖w x‖ ≤ C) →
      (∫ z, w (through a z) * u.1 (z b) ∂P) - (∫ z, w (through a z) * u.1 (z a) ∂P) =
        ∫ z, w (through a z) *
          (∫ x in slot (instant a) (instant b), u.2.1 x ∂J z) ∂P :=
  ⟨p.clock d,fun _ _ h _ g _ m _ => p.kernel_equation d h g m⟩

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
