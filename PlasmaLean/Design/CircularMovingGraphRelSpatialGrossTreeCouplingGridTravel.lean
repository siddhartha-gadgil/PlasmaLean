/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridIdentified

/-! # Pathwise representation of every conditional SI occupation -/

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

/-- The phase at a specified time recovered from the observed history. -/
def travel (z : Book) (t : ℝ) : State := recovered (z,t)

/-- The lifetime of the charged history, up to immaterial endpoint choices. -/
def lived (z : Book) : Set ℝ := Ioc (z first).1 (z last).1

/-- The Borel phase map can be integrated over the lifetime. -/
theorem travel_meas (z : Book) : Measurable (travel z) :=
  recovered_meas.comp measurable_prodMk_left

/-- The recovered phase map depends only on the observed past. -/
theorem travel_through (z : Book) (v : 0 ≤ t) (h : t ≤ instant a) :
    travel (through a z) t = travel z t := recovered_through _ v h
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable {J : Kernel Book State}
variable (p : Ledger D y i univ P Q)
include p

variable [IsFiniteKernel J] (d : P ⊗ₘ J = Q)
include d

/-- On almost every history, the entire conditional occupation is
Lebesgue measure pushed along its own recovered phase. -/
theorem representation : ∀ᵐ z ∂P,
    J z = (volume.restrict (lived z)).map (travel z) := by
  have := p.finite
  have e := p.identified
  rw [← d] at e
  filter_upwards [p.clock d,Measure.ae_ae_of_ae_compProd e] with z m h
  change (J z).map Prod.fst = volume.restrict (lived z) at m
  rw [← m,Measure.map_map (travel_meas z) measurable_fst]
  have r : travel z ∘ Prod.fst =ᵐ[J z] id := h
  rw [Measure.map_congr r,Measure.map_id]

/-- The recovered phase has its actual time coordinate almost
everywhere on the lifetime. -/
theorem correct_time : ∀ᵐ z ∂P, ∀ᵐ t ∂volume.restrict (lived z), (travel z t).1 = t := by
  have := p.finite
  have e := p.identified
  rw [← d] at e
  filter_upwards [p.clock d,Measure.ae_ae_of_ae_compProd e] with z m h
  change (J z).map Prod.fst = volume.restrict (lived z) at m
  rw [← m]
  apply (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_eq_fun (measurable_fst.comp (travel_meas z)) measurable_id)).mpr
  filter_upwards [h] with x q
  exact congrArg Prod.fst q

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
