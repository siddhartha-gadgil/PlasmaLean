/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetData

/-! # Pressure and both torus bounds for a single choice of the thermal histories -/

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

/-- A length sufficient for all angular rates at once. -/
theorem cap_length (H : ℝ) (goal : 0 < frac) :
    ∀ᶠ Λ : ℝ in atTop, H/(SI.light*Λ) ≤ frac := by
  have g : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [g.eventually (eventually_ge_atTop (H/frac)),
    g.eventually (eventually_gt_atTop (0:ℝ))] with Λ a b
  exact (div_le_iff₀ b).mpr (by rw [mul_comm]; exact (div_le_iff₀ goal).mp a)

theorem contacts_both {Q : Fin 4 → Measure Book} {ℓ : ℝ}
    (h : Rapid.Rates v ℓ H α Q) (p : 0 < H) (s : 0 < ℓ) (k : H/ℓ ≤ frac) :
    Both v ℓ frac Q :=
  ⟨fun j => (h.inner j).mono ((Rapid.shrinking _ s p).trans k),
    fun j => (h.outer j).mono ((Rapid.shrinking _ s p).trans k)⟩

theorem contacts_surface {X : ℝ} {Q : Fin 4 → Measure Book} {ℓ : ℝ}
    (h : Interface.Summary v Q ℓ (X/ℓ)) (k : X/ℓ ≤ frac) :
    Interface.Summary v Q ℓ frac :=
  ⟨h.positive,fun j => (h.controls j).trans
    (mul_le_mul_of_nonneg_right k (h.positive j).le)⟩

theorem reach {A D : Set Space} (m : Measured r y K C₁)
    (s : Rapid.Devices b W H w Λ) (pos : ∀ i, 0 ≤ α i)
    (p : 0 < H) (z : H/(SI.light*Λ) ≤ frac) (k : X.total/(SI.light*Λ) ≤ frac)
    (obs : ObservationDomain v W w Λ A D)
    (pl : 0 < l) (pt : 0 < frac) (marks : v.ExitSize frac Λ)
    (big : 30/(frac*l) ≤ Λ) (sur : r.Survey l frac joules)
    (faces : ∀ {Q : Fin 4 → Measure Book},
      (∀ i, Gross.Tree.Kinetic.Process D r.system i (Q i)) →
        X.Check v Q (SI.light*Λ) α) :
    Reach r H X l frac joules := by
  have c := r.exit_control m.preserved obs pl pt marks big
  obtain ⟨Q,t⟩ := r.thermal_survey m c sur pl pos
  have law (i : Fin 4) : Gross.Tree.Kinetic.Process D r.system i (Q i) :=
    (t.laws i).elim fun _ g => g.toProcess
  have u := s.rates m obs pos law
  have g := faces law
  exact ⟨s,D,c,Q,r.contact_survey m.preserved m.fields t pl,
    contacts_both u p (mul_pos light_pos d.length) z,u,contacts_surface g.total k,g⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
