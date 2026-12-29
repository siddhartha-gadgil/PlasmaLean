/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitOccupation

/-! # Charging actual particle exits to the measured phase law -/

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
namespace Crossing
variable {U : Space} {ρ t l a b : ℝ} {n : ℕ}

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ}

private theorem event_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Set Ω}
    {f : ℕ → Ω → ℝ≥0∞} {C : ℝ≥0∞} (m : ∀ n, Measurable (f n))
    (a : ∀ᵐ z ∂μ, z ∈ A → ∀ᶠ n in atTop, 1 ≤ f n z) (l : ∀ n, (∫⁻ z, f n z ∂μ) ≤ C) :
    μ A ≤ C := by
  let g := fun z => liminf (fun n => f n z) atTop
  have h : Measurable g := Measurable.liminf m
  have t : ∀ᵐ z ∂μ.restrict A, 1 ≤ g z :=
    (ae_restrict_iff (measurableSet_le measurable_const h)).mpr
      (a.mono fun _ r j => le_liminf_of_le (h:=r j))
  calc
    μ A = ∫⁻ _ in A, (1:ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ z in A, g z ∂μ := lintegral_mono_ae t
    _ ≤ ∫⁻ z, g z ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ liminf (fun n => ∫⁻ z, f n z ∂μ) atTop := lintegral_liminf_le m
    _ ≤ C := liminf_le_of_frequently_le (Eventually.of_forall l).frequently

theorem exit_bound (p : Gross.Tree.Kinetic.Dynamics D y i P)
    (m : MeasurableSet T) (u : T ⊆ I) {C : ℝ≥0∞}
    (h : ∀ n, (∫⁻ t in T, ∫⁻ s, charge i U ρ n s ∂Gross.Tree.Kinetic.sample D y i t) ≤ C) :
    P (exits U ρ T) ≤ C := by
  apply event_bound (f:=score i U ρ T) (fun _ => score_meas)
    (p.motion.mono fun _ a j => path a j)
  intro n
  rw [occupation p.toProcess m u n]
  exact h n

end Crossing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
