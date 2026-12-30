/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatJoules
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPerformanceTen
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureProduction

/-! # Simultaneous smooth gain, isolated stores and controller crossover -/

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
open Distributed MeteredRun
open scoped Interval

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} {r : Measurement d}

/-- One trajectory underlies the SI gain and storage claims. The
installation is chosen geometrically before the spectra or rates.
Its capacity density is fixed by the reaction parameters and allowed
rise, irrespective of width, size, integration time and solution. -/
theorem ten_second_heat (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∀ᶠ Λ in atTop,
        ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
          ∃ r : Measurement d, Measured r y K C₁ ∧ Performance r y (C*(w+14)) E B Z R ∧
          Production b y hi r.cells Λ (C₁*(w+13)*Λ^2) ∧ Result v b.P r.cells ∧
          ∀ Δ > (0:ℝ), Stored r (installation v ρ Λ) Δ := by
  obtain ⟨ρ,p,h⟩ := envelope v
  obtain ⟨η,q,j⟩ := ten_second_performance v
  refine ⟨ρ,p,min (ρ/2) η,lt_min (half_pos p) q,?_⟩
  intro W s o i
  have env := h W (s.trans (thickening_mono (min_le_left _ _) _))
  obtain ⟨u,J,M,S,f,k⟩ := j W (s.trans (thickening_mono (min_le_right _ _) _)) o i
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
  filter_upwards [k,env w,measured_output b y L hi C₁ w,measured b g (q.trans_le l) m hi w C₁]
    with Λ z a t j
  obtain ⟨d,r,h,i⟩ := z
  exact ⟨d,r,h,i,t h,j r h,fun _ p => stored ha (a h.preserved) p⟩

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
