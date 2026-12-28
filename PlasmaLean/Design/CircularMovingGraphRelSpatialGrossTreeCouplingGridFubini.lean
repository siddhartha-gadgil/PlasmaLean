/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridPath

/-! # Absolute integrability on trajectories of the measured SI law -/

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
variable (p : Ledger D y i univ P Q)
include p

/-- Integrable measured phase observables are integrable almost surely
over the entire reconstructed lifetime. -/
theorem path_int {g : State → ℝ} (m : Measurable g) (k : Integrable g (occupied D y i 0 10)) :
    (∀ᵐ z ∂P, IntegrableOn (fun t => g (travel z t)) (lived z)) ∧
      Integrable (fun z => ∫ t in lived z, ‖g (travel z t)‖) P := by
  have := p.finite
  obtain ⟨J,h,_,d⟩ := p.disintegrate
  rw [← p.joint,← d] at k
  have e : Integrable (fun x : Marked => g x.2) (P ⊗ₘ J) := k.comp_measurable measurable_snd
  obtain ⟨q,v⟩ := (Measure.integrable_compProd_iff e.aestronglyMeasurable).mp e
  constructor
  · filter_upwards [q,p.representation d] with z j b
    change Integrable g (J z) at j
    rw [b] at j
    exact j.comp_measurable (travel_meas z)
  apply v.congr
  filter_upwards [p.representation d] with z j
  rw [j]
  exact integral_map (travel_meas z).aemeasurable m.norm.aestronglyMeasurable

/-- On every time window the measured integral over histories equals
the integral along the reconstructed trajectories. -/
theorem occupation_eq {g : State → ℝ} (m : Measurable g)
    (k : Integrable g (occupied D y i 0 10)) (r s : ℝ) :
    (∫ z in during r s, g z.2 ∂Q) = ∫ z, along g r s z ∂P := by
  have := p.finite
  obtain ⟨J,h,_,d⟩ := p.disintegrate
  rw [← p.joint,← d] at k
  have e : Integrable (fun x : Marked => g x.2) (P ⊗ₘ J) := k.comp_measurable measurable_snd
  have a : during r s = univ ×ˢ slot r s := by
    ext z
    exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  rw [a,← d,Measure.setIntegral_compProd MeasurableSet.univ (slot_meas _ _) e.integrableOn,
    setIntegral_univ]
  exact integral_congr_ae (p.along_eq d r s m)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
