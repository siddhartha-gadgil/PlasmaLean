/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseStress

/-! # Simultaneous field and pressure control over the nonlinear pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)

include wall in
/-- For each fixed momentum cutoff, the estimates apply to every metered
trajectory at every sufficiently large dilation. All constants precede the
selection of sensors, realization and measurements. The norms compare with
the launch fields and full charged pressure, uniformly for the closed pulse. -/
theorem uniform {C₀ : ℝ} (b : LaunchCap.Bounds v H C₀)
    (mh : Measurable H) (hL : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : Sample.Singular L rate) (P : Parameters) (N ε : ℝ)
    {B : Set Space} (reg : Regular B) (ba : closure B ⊆ core v.R v.z) :
    ∃ E₀ B₀ Z : ℝ, 0 ≤ E₀ ∧ 0 ≤ B₀ ∧ 0 ≤ Z ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
        {P₀ R C tol : ℝ} {s : Sensors} (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol),
          r.FieldBound E₀ B₀ ∧ r.PressureBound Z := by
  obtain ⟨E₀,B₀,pe,pb,u⟩ := uniform_fields wall b mh hL h sg P N ε reg ba
  obtain ⟨Z,pz,q⟩ := uniform_pressure (H := H) v P N L reg ba
  refine ⟨E₀,B₀,Z,pe,pb,pz,?_⟩
  filter_upwards [u,q] with Λ f g a c x y P₀ R C tol s r
  exact ⟨f r,g r⟩

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
