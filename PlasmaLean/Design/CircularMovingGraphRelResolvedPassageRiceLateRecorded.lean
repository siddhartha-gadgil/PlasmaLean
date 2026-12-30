/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateFinal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceRealized

/-! # Joint magnetic count, contact and return laws on the same paths -/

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


variable {Lₘ Hₘ : ℝ}

open Passage.Rice.Encounter

/-- For any target exceptional fraction, choose the rescaled delay
interval before the smoothing width, physical length, cutoffs and rates. -/
def DelayControl (b : Family J x (chargeUnit ε) M 10) (W : Set Space) : Prop :=
  ∀ η > (0:ℝ), ∃ a > (0:ℝ), ∃ B > a, 1 ≤ B ∧
    ∀ w : ℝ, ∀ᶠ Λ in atTop, FractionAt b W w Λ a B η

theorem Recorded.delays {a b₀ η : ℝ}
    (h : Recorded r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ)
    (q : FractionAt b W w Λ a b₀ η) (p : ∀ i, 0 ≤ α i) :
    ∃ D, r.ExitControl D l frac ∧ ∃ Q, r.ContactSurvey D l frac joules Q ∧
      Orbit.Magnetic.Both v (SI.light*Λ) frac Q ∧ Rapid.Rates v (SI.light*Λ) H α Q ∧
      Interface.Summary v Q (SI.light*Λ) frac ∧
      X.Check v Q (SI.light*Λ) α ∧ Passage.Sharp r Q Lₘ Hₘ ∧
      Passage.Rice.Marked r Q ∧
      PairedFractions (v:=v) x Q α (SI.light*Λ) a b₀ η := by
  obtain ⟨D,e,Q,t,j,k,l,m,o,w⟩ := h.counts
  obtain ⟨A,z⟩ := e.observed
  exact ⟨D,e,Q,t,j,k,l,m,o,w,q h.measured z (fun i => (t.laws i).elim
    fun _ s => s.toDynamics) p⟩

end Removal
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
