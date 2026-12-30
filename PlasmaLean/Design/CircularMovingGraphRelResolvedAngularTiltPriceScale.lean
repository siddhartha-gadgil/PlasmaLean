/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceDirection

/-! # Calibrating all resolved directions before choosing the rates -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

/-- The strength factor in a fixed direction. It is constant exactly
when the launch current has zero projection in this band. -/
def factor (δ : ℝ) (e : Space) (s t : ℝ) :=
  if Perpendicular d (rim v w Λ δ) e then (1:ℝ) else 1+s+t

theorem factor_pos (δ : ℝ) (e : Space) (p : 0 ≤ s) (q : 0 ≤ t) :
    0 < factor d δ e s t := by
  unfold factor
  split <;> positivity

structure DirectionTable (l u : ℝ → Space → ℝ) : Prop where
  bounds : ∀ δ > (0:ℝ), ∀ e : Space, ‖e‖ = 1 →
    0 < l δ e ∧ 0 < u δ e ∧ ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      price (rim v w Λ δ) e (affine d s t) ∈
        Icc (l δ e * (factor d δ e s t)^2) (u δ e * (factor d δ e s t)^2)

theorem individual (r : Measurement dc) (p : ∀ i, 0 ≤ α i) (a : 0 < δ)
    {e : Space} (n : ‖e‖ = 1) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      price (rim v w Λ δ) e (affine dc s t) ∈
        Icc (l * (factor dc δ e s t)^2) (u * (factor dc δ e s t)^2) := by
  let D := rim v w Λ δ
  have j (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) :
      0 < price D e (affine dc s t) :=
    price_pos _ _ (probe_strict e r p a n hs ht)
  by_cases i : Perpendicular dc D e
  · let c := price D e (intercept dc)
    have pc : 0 < c := by
      rw [show c = price D e (affine dc 0 0) from (constant_price dc D e i _ _).symm]
      exact j _ le_rfl _ le_rfl
    refine ⟨c,c,pc,pc,?_⟩
    intro s _ t _
    rw [constant_price dc D e i,factor,ite_eq_left i,one_pow,mul_one]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨l,pl,u,pu,g⟩ := quadratic_price dc D e i j
  refine ⟨l,u,pl,pu,?_⟩
  intro s hs t ht
  rw [factor,ite_eq_right i]
  exact g s hs t ht

theorem table (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    ∃ l u, DirectionTable dc l u := by
  choose! l u j using fun δ (a : (0:ℝ) < δ) (e : Space) (n : ‖e‖ = 1) =>
    individual r p a n
  exact ⟨l,u,⟨j⟩⟩

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
