/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidSurvey

/-! # Ten-second launch with a single magnetic price chosen before all rates -/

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

/-- The count per initial enclosed inventory is at most a common
constant divided by physical length and by the square root of
the maximum of one and the species rate. Existence thresholds
in this statement may depend on the rates. -/
theorem ten_second_rapid (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∃ price > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ),
      ∀ frac > (0:ℝ), ∀ᶠ Λ in atTop,
        ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
          ∃ r : Measurement d, Onset.UniformElectricLaw d ∧ Measured r y K C₁ ∧ Performance r y (C*(w+14)) E B Z R ∧
          Production b y hi r.cells Λ (C₁*(w+13)*Λ^2) ∧ Pair.Ledger r ζ ∧
          r.Survey l 0.01 joules ∧ Orbit.Magnetic.Rapid.Survey r price l frac joules ∧
          r.Bill (Gross.region (core v.pair.R v.pair.z) (SI.light*Λ)) ∧
          r.Bill (Gross.region (core v.pair.S v.pair.w) (SI.light*Λ)) ∧
          ∀ Δ > (0:ℝ), Stored r (installation v ρ Λ) Δ ∧ Expense r (installation v ρ Λ) Δ := by
  obtain ⟨ρ,p,δ,q,h⟩ := ten_second_magnetic v
  obtain ⟨a,u,m⟩ := Orbit.Magnetic.Rapid.simultaneous v
  refine ⟨ρ,p,min δ a,lt_min q u,?_⟩
  intro W s o i
  obtain ⟨u,J,M,S,f,k⟩ := h W (s.trans (thickening_mono (min_le_left _ _) _)) o i
  refine ⟨u,J,M,S,f,?_⟩
  intro c x y ε pe
  obtain ⟨b,g,a⟩ := k x y pe
  obtain ⟨price,ps,sp⟩ := m W (s.trans (thickening_mono (min_le_right _ _) _)) b pe
  refine ⟨b,g,price,ps,?_⟩
  intro α ha
  obtain ⟨L₀,q,j⟩ := a α ha
  refine ⟨L₀,q,?_⟩
  intro L l F m hi
  obtain ⟨K,C₁,C,pK,p₁,pC,n⟩ := j L l F m hi
  refine ⟨K,C₁,C,pK,p₁,pC,?_⟩
  filter_upwards [n] with w z
  obtain ⟨E,B,Z,R,k⟩ := z
  refine ⟨E,B,Z,R,?_⟩
  intro ζ t a pa joules pj frac pf
  filter_upwards [k ζ t a pa joules pj frac pf,sp w] with Λ e z
  obtain ⟨d,r,h,m₁,n₁,p₀,r₁,s₁,f,H⟩ := e
  exact ⟨d,r,h,m₁,n₁,p₀,r₁,s₁,Orbit.Magnetic.Rapid.survey z m₁ ha f,H⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
