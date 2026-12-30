/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetReach

/-! # Common placement of the observation region and heat store -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched
namespace Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun Forms Contract Vacuum
open scoped Interval

open Gross.Tree.Kinetic
open Orbit.Magnetic

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : ℝ → Ray.MatrixField}
    {u : Traces v} {J : Gaps u} {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (chargeUnit ε) M 10} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)} {r : Measurement d}
    {K C₁ C E B Z R ρ H ζ l joules frac : ℝ} {X : InterfacePrice}

/-- Geometric choices fixed before the kinetic spectrum, angular
rates, widths, or any tolerance. -/
structure Site (v : Device τ β) (W : Set Space) (ρ : ℝ) : Prop where
  domain : ∀ w, ∀ᶠ Λ in atTop, ∃ A D, ObservationDomain v W w Λ A D
  isolated : ∀ w : ℝ, ∀ᶠ Λ in atTop,
    ∀ {c ε L M F : ℝ} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
      {u : Traces v} {J : Gaps u} {b : Family J x (chargeUnit ε) M 10}
      {hi : Rel.Collision.A+7000 ≤ F}
      {U : ℝ → Space → Cell} {S : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
      {d : BalancedPulse b W S w Λ L F hi rate}, d.Preserved y U →
        Envelope v Λ (installation v ρ Λ) U
  rapid : ∀ {c : ℝ} {x : Zone v.a c 1} {ε : ℝ} {u : Traces v} {J : Gaps u} {M : ℝ},
    ∀ b : Family J x (chargeUnit ε) M 10, 0 < ε →
    ∃ H > (0:ℝ), ∀ w, ∀ᶠ Λ in atTop, Rapid.Devices b W H w Λ

theorem sites (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), Site v W ρ := by
  obtain ⟨ρ,p,h⟩ := envelope v
  obtain ⟨a,i,f⟩ := observation_domain v
  obtain ⟨b,j,g⟩ := Rapid.simultaneous v
  refine ⟨ρ,p,min (ρ/2) (min a b),lt_min (half_pos p) (lt_min i j),?_⟩
  intro W s
  have l := s.trans (thickening_mono (min_le_right _ _) _)
  exact ⟨f W (l.trans (thickening_mono (min_le_left _ _) _)),
    h W (s.trans (thickening_mono (min_le_left _ _) _)),
    g W (l.trans (thickening_mono (min_le_right _ _) _))⟩

/-- A pressure-interface estimate applicable to every process
realization of each measured solution. -/
def FacePrice (b : Family J x (chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F) (w : ℝ) (X : InterfacePrice) : Prop :=
  ∀ᶠ Λ : ℝ in atTop, ∀ {W S A D} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {Q : Fin 4 → Measure Book} {K C : ℝ},
    (∀ i, 0 ≤ α i) → Measured r y K C → ObservationDomain v W w Λ A D →
    (∀ i, Gross.Tree.Kinetic.Process D r.system i (Q i)) →
      X.Check v Q (SI.light*Λ) α

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
