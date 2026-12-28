/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarPassage

/-! # Uniform absolute current estimates in shrinking slabs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.PlanarResponse.Opening

open Rel.Kernel Spatial


/-- One geometric coefficient works for every preparation.  The perturbation
tolerance is chosen before dilation.  For each run the allowed widths work
simultaneously for every offset in the central model interval. -/
def GlobalSlabs (κ : ℝ≥0) (ρ B : ℝ) : Prop :=
  ∀ {τ β : ℝ} (w : Device τ β), PolarShape κ ρ w.v w.H →
    ∀ {c : ℝ} {x : Zone w.a c 1} {y : Zone w.a c 0.9} {ε : ℝ}
      {par : Parameters} {P₀ R₀ N Q D L : ℝ} {d₀ : 0 ≤ par.A + 10*N}
      {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F} {α : Fin 6 → ℝ},
    Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α →
      ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ η → ∀ C,
        ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
          (fun i s => α i / s^3) w.W C Λ tol, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 1 →
          (2*u)⁻¹ * (∫ t in Ioc 0 10, ∫ x in {x : Space | |x 1-z| ≤ u},
            observation r t x) ≤ B*Λ

end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
