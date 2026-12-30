/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationBox

/-! # Radial momentum symmetry in the measured phase law -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage


theorem even_density {k : Preparation} (x : Zone k c 1) (i : Fin 4) (t : ℝ) (p : Space) :
    Gross.density x i (t,-p) = Gross.density x i (t,p) := by
  unfold Gross.density
  exact congrArg (fun v : ℝ => 10^20 * v)
    ((inventory x i.castSucc.castSucc).radial t (-p) p (norm_neg p))

theorem even_phase {k : Preparation} (x : Zone k c 1) (i : Fin 4) (t : ℝ)
    {f : Space → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ p, f (-p) ∂Gross.phase x i t) = ∫⁻ p, f p ∂Gross.phase x i t := by
  have e : Measurable (fun p => ENNReal.ofReal (Gross.density x i (t,p))) :=
    ((Gross.density_cont x i).measurable.comp measurable_prodMk_left).ennreal_ofReal
  have b : Measurable (fun p => f (-p)) := m.comp measurable_neg
  have f₀ : Measurable (fun p => ENNReal.ofReal (Gross.density x i (t,p)) * f p) := e.mul m
  have g := lintegral_map (μ:=volume) f₀ measurable_neg
  rw [Measure.map_neg_eq_self] at g
  rw [Gross.phase,lintegral_withDensity_eq_lintegral_mul _ e b,
    lintegral_withDensity_eq_lintegral_mul _ e m]
  simp only [Pi.mul_apply]
  rw [g]
  apply lintegral_congr
  intro p
  rw [even_density]

def reflect (A : Set Space) (s : Gross.Tree.Kinetic.State) :=
  if s.2.1 ∈ A then (s.1,s.2.1,-s.2.2) else s

theorem reflect_meas (m : MeasurableSet A) : Measurable (reflect A) := by
  exact (measurable_fst.prodMk (measurable_snd.fst.prodMk
    measurable_snd.snd.neg)).ite (m.preimage measurable_snd.fst) measurable_id

theorem reflect_involutive (A : Set Space) : Function.Involutive (reflect A) := by
  rintro ⟨t,z,p⟩
  by_cases h : z ∈ A <;> simp [reflect,h]

def reflection (A : Set Space) (m : MeasurableSet A) :
    Gross.Tree.Kinetic.State ≃ᵐ Gross.Tree.Kinetic.State where
  toFun := reflect A
  invFun := reflect A
  left_inv := reflect_involutive A
  right_inv := reflect_involutive A
  measurable_toFun := reflect_meas m
  measurable_invFun := reflect_meas m

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
