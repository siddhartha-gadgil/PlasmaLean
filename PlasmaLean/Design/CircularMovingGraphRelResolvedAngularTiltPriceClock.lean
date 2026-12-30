/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPricePair
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceFleet

/-! # One time bound for each separated pair, with no exceptional pair -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Sensor

variable {r : Measurement dc} {Jₘ N c₁ c₂ : ℝ} {lo : ℝ → Space → ℝ}

theorem price_clock (o : Validity d Jₘ N c₁ lo r) (p : ∀ i, 0 ≤ α i)
    {g : Space} (n : ‖g‖ = 1) (q : 0 < c₂)
    (cost : c₂*(1+α 0+α 2)^2 ≤ price (rim v w Λ δ) g (affine d (α 0) (α 2)))
    {η : ℝ} (j : η < 1) (i : t ∈ Ioc (0:ℝ) 10) :
    let D := rim v w Λ δ
    let H := price D g (affine d (α 0) (α 2))
    |measuredJoules dc D g r t - H*t^4| ≤ η*(H*t^4) →
      t ≤ duration Jₘ N c₂ η (1+α 0+α 2) := by
  intro D H h
  have ig := Ioc_subset_Icc_self i
  have w : measuredJoules dc D g r t ≤ electricJoules dc t := by
    rw [measured_eq dc D g r (measurable_rim (d:=dc) δ) (rim_inside dc δ) ig]
    exact joules_le dc D g n t
  obtain ⟨a,u⟩ := le_min_iff.mp (w.trans (o.energy t ig))
  have z : 0 < 1+α 0+α 2 := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (p 0)) (p 2)
  exact duration_of_error q j z cost a u i.1 h

/-- The selection in each pair is made before all rates, all
realizations, all times, and all tolerances. In an orthonormal triad,
at least two members obey the bound. -/
theorem pair_clock (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) {ρ : ℝ} (l : ρ < 1) :
    let D := rim v w Λ δ
    ∃ c > (0:ℝ), ∀ e f : Space, ‖e‖ = 1 → ‖f‖ = 1 → |⟪e,f⟫| ≤ ρ →
      ∃ g, (g = e ∨ g = f) ∧
      ∀ {β' : Fin 6 → ℝ}, (∀ i, 0 ≤ β' i) →
      ∀ {d : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
        {r' : Measurement d} {Jₘ N c₁ : ℝ} {lo : ℝ → Space → ℝ},
        Validity dc Jₘ N c₁ lo r' →
        ∀ η < (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 10,
        let H := price D g (affine dc (β' 0) (β' 2))
        |measuredJoules d D g r' t - H*t^4| ≤ η*(H*t^4) →
          t ≤ duration Jₘ N c η (1+β' 0+β' 2) := by
  intro D
  obtain ⟨c,q,b⟩ := pair_floor r p a l
  refine ⟨c,q,?_⟩
  intro e f i j s
  obtain ⟨g,n,h⟩ := b e f i j s
  have u : ‖g‖ = 1 := n.elim (fun t => t ▸ i) (fun t => t ▸ j)
  refine ⟨g,n,?_⟩
  intro β' m d r' Jₘ N c₁ lo v η k t o
  exact price_clock v m u q (h _ (m 0) _ (m 2)) k o

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
