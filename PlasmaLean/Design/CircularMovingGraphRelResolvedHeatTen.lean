/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatResult

/-! # Smooth ten-second pulses with a measured controller crossover -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal

/-- In both preparation and discharge the count is taken on the
measured solution. The reference burn enters only through comparison. -/
theorem ten_seconds (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∀ W ⊆ thickening ρ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧ ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
        ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
          ∃ r : Measurement d, Measured r y K C ∧ Result v b.P r.cells := by
  obtain ⟨ρ,p,a⟩ := ten_second_measured v
  refine ⟨ρ,p,?_⟩
  intro W s o i
  obtain ⟨u,J,M,S,h,j⟩ := a W s o i
  refine ⟨u,J,M,S,h,?_⟩
  intro c x y ε pe
  obtain ⟨b,g,f⟩ := j x y pe
  refine ⟨b,g,?_⟩
  intro α ha
  obtain ⟨L₀,q,l⟩ := f α ha
  refine ⟨L₀,q,?_⟩
  intro L p F k hi
  obtain ⟨K,C,z,t,m⟩ := l L p F k hi
  refine ⟨K,C,z,t,?_⟩
  filter_upwards [m] with w n
  filter_upwards [n,measured b g (q.trans_le p) k hi w C] with Λ m h
  obtain ⟨d,r,u⟩ := m
  exact ⟨d,r,u,h r u⟩

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
