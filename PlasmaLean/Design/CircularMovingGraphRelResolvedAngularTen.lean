/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatEnclosure
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularLaw

/-! # Strict electric response on the same ten-second trajectories as the thermal account -/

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

/-- The energy accounting and the early-time electric response refer
to the same trajectory. The rate order allows zero angular frequencies. -/
theorem ten_second_electric (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ), ∀ᶠ Λ in atTop,
        ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
          ∃ r : Measurement d, Onset.ElectricLaw d ∧ Measured r y K C₁ ∧ Performance r y (C*(w+14)) E B Z R ∧
          Production b y hi r.cells Λ (C₁*(w+13)*Λ^2) ∧ Pair.Ledger r ζ ∧
          r.Survey l 0.01 joules ∧
          r.Bill (Gross.region (core v.pair.R v.pair.z) (SI.light*Λ)) ∧
          r.Bill (Gross.region (core v.pair.S v.pair.w) (SI.light*Λ)) ∧
          ∀ Δ > (0:ℝ), Stored r (installation v ρ Λ) Δ ∧ Expense r (installation v ρ Λ) Δ := by
  obtain ⟨ρ,p,δ,q,h⟩ := ten_second_expense v
  refine ⟨ρ,p,δ,q,?_⟩
  intro W s o i
  obtain ⟨u,J,M,S,f,k⟩ := h W s o i
  refine ⟨u,J,M,S,f,?_⟩
  intro c x y ε pe
  obtain ⟨b,g,a⟩ := k x y pe
  refine ⟨b,g,?_⟩
  intro α ha
  obtain ⟨L₀,q,j⟩ := a α ha
  refine ⟨L₀,q,?_⟩
  intro L l F m hi
  obtain ⟨K,C₁,C,pK,p₁,pC,n⟩ := j L l F m hi
  refine ⟨K,C₁,C,pK,p₁,pC,?_⟩
  filter_upwards [n] with w z
  obtain ⟨E,B,Z,R,k⟩ := z
  refine ⟨E,B,Z,R,?_⟩
  intro ζ t a pa joules pj
  filter_upwards [k ζ t a pa joules pj] with Λ e
  obtain ⟨d,r,f⟩ := e
  exact ⟨d,r,Onset.electric_law r ha,f⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
