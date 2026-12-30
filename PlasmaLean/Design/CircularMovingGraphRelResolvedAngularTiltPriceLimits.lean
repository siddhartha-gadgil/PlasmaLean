/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceScale
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceBound
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceWindow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearPrice

/-! # Time limits for the calibrated quartic laws -/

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


/-- The common budgets are integrated electric energy and its quadratic
in time majorant. For a fixed positive relative tolerance below one,
even pointwise accuracy in these formulas forces the indicated bounds.
No time interval uniform over the angular cone is presumed. -/
structure Validity (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (Jₘ N c₁ : ℝ) (l : ℝ → Space → ℝ) {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
    (r : Measurement d) : Prop where
  energy : ∀ t ∈ Icc (0:ℝ) 10, electricJoules d t ≤ min Jₘ (N*t^2)
  total : ∀ η < (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 10,
    let H := coefficient d₀ (α 0) (α 2)
    |electricJoules d t - H*t^4| ≤ η*(H*t^4) →
      t ≤ duration Jₘ N c₁ η (1+α 0+α 2)
  directional : ∀ δ > (0:ℝ), ∀ e : Space, ‖e‖ = 1 →
    ∀ η < (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 10,
    let D := Sensor.rim v w Λ δ
    let H := Sensor.price D e (affine d₀ (α 0) (α 2))
    |Sensor.measuredJoules d D e r t - H*t^4| ≤ η*(H*t^4) →
      t ≤ duration Jₘ N (l δ e) η (Sensor.factor d₀ δ e (α 0) (α 2))

theorem validity {m : ℝ → ℝ} {l l' : ℝ → Space → ℝ} {c₁ c₂ E B Z R : ℝ}
    {r : Measurement dc} (g : Performance r y K E B Z R)
    (p : ∀ i, 0 ≤ α i) (h : CommonResponse d m c₁ c₂ r)
    (pc : 0 < c₁) (z : Sensor.DirectionTable d l l') :
    Validity d (ceiling (K*Λ^2)) (linearPrice b w Λ L) c₁ l r := by
  have a (t : ℝ) (i : t ∈ Icc (0:ℝ) 10) :=
    le_min (electric_bound g.electromagnetic i) (electric_linear r i)
  refine ⟨a,?_,?_⟩
  · intro η j t i H q
    obtain ⟨b,n⟩ := le_min_iff.mp (a _ (Ioc_subset_Icc_self i))
    have y : 0 < 1+α 0+α 2 := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one (p 0)) (p 2)
    exact duration_of_error pc j y h.range.1 b n i.1 q
  intro δ b e n η j t i D H q
  have ig := Ioc_subset_Icc_self i
  have w : Sensor.measuredJoules dc D e r t ≤ electricJoules dc t := by
    rw [Sensor.measured_eq dc D e r (Sensor.measurable_rim (d:=dc) δ)
      (Sensor.rim_inside dc δ) ig]
    exact joules_le dc D e n t
  obtain ⟨o,u⟩ := le_min_iff.mp (w.trans (a _ ig))
  obtain ⟨a,_,c⟩ := z.bounds δ b e n
  exact duration_of_error a j (Sensor.factor_pos d δ e (p 0) (p 2))
    (c _ (p 0) _ (p 2)).1 o u i.1 q

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
