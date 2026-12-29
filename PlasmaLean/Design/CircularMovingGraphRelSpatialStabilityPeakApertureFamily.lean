/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureWitness

/-! # Apertures and all measured launches with unbounded nonnegative coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays


open Pulse SheetRun Cuts PhaseData Contract Rel.Transfer
open Conduction Conduction.PlanarResponse.Opening MeteredRun

namespace Stability.Peak

variable {τ β c ε θ γ width ξ : ℝ}
    {dev : Device τ β} {x : Rel.Kernel.Zone dev.a c 1} {y : Rel.Kernel.Zone dev.a c 0.9}


open Spatial
open Column.Change.Kato

variable {P : Parameters} {P₀ R N Q L F U₀ X A : ℝ} {α : Fin 6 → ℝ}


open ConeGeometry

variable {κ : ℝ≥0} {ρ : ℝ}

open Rel.Kernel.Local.Reaction (commonParameters)

variable {C : ℝ} {pc : 0 ≤ C}

/-- The spatial radius precedes even a bound on the six angular
coefficients. The numerical stopping threshold may depend on that bound.
For the full witness statement the launch tolerance and scale threshold
are uniform over all sensors containing the physical support. -/
def CommonApertures (dev : Device τ β) (ε width ξ γ : ℝ) (pc : 0 ≤ C)
    (P₀ N X A : ℝ) (common : KineticFamily dev.a pc P₀ N) : Prop :=
  ∃ R > 0, ∀ M₀ : ℝ, ∀ᶠ L : ℝ in atTop, P₀ < L ∧
    ∀ {c : ℝ} (x : Rel.Kernel.Zone dev.a c 1) (y : Rel.Kernel.Zone dev.a c 0.9),
    let P := commonParameters x.fit pc
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, α i ≤ M₀) →
    (∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      Sections.RateControl dev x y ε width ξ γ P P₀ R N P₀ L
        (Sensors.radial _ (common x y).radial F hi) α X) ∧
    ∀ θ, Stability.Fits dev.v θ → ∀ minD e b' z f η : ℝ,
      0 < e → 0 < b' → 0 < z → 0 < f → 0 < η →
      ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
      ∀ D ≥ A, ∀ hd : Rel.Collision.A+7000 ≤ D,
        dev.RateWitnesses x y ε θ width ξ γ α P P₀ R N P₀ L
          (Sensors.radial _ (common x y).radial D hd) Λ minD e b' z f η σ X A

theorem CommonReadings.apertures {common : KineticFamily dev.a pc P₀ N}
    (h : CommonReadings dev ε width ξ γ pc P₀ N X A common) :
    CommonApertures dev ε width ξ γ pc P₀ N X A common := by
  obtain ⟨R,p,r⟩ := h
  refine ⟨R,p,fun M₀ => ?_⟩
  filter_upwards [r M₀,eventually_ge_atTop (Rel.Collision.A+7000)] with L q hl
  refine ⟨q.1,?_⟩
  intro c x y P α pos ceil
  refine ⟨fun F fl hi => (q.2 F fl hi x y α pos ceil).1,?_⟩
  intro θ fit minD e b' z f η pe pb pz pf pη
  obtain ⟨σ,pσ,g⟩ := (q.2 L le_rfl hl x y α pos ceil).2 θ fit minD e b' z f η pe pb pz pf pη
  refine ⟨σ,pσ,?_⟩
  filter_upwards [g] with Λ w D wide hd
  exact w.aperture (common x y) le_rfl wide

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
