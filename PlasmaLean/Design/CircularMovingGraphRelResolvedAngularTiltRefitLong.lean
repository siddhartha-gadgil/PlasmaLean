/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitDrop
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitAll

/-! # Uniform strict duration and identification at large summed active rates -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

namespace Refit

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {Y₀ : ℝ → ℝ} {H₀ η U k z₀ ρ C : ℝ}
open Sensor

open Exposure Tritium

variable {m γ z : ℝ}

/-- A comparison of the actual horizons, without scaling either clock.
The comparison uses the last accurate time of the release coefficient,
even if there are later returns after its first loss of accuracy. -/
structure Longer (Y : ℝ → ℝ) (M η γ δ : ℝ) : Prop where
  signal : Record Y M
  finite : horizon Y η < 10
  gain : γ * lastHorizon Y M η < horizon Y η
  unique : ∀ H, Fits Y H η (horizon Y η) ↔ H = midpoint Y (horizon Y η)
  tight : defect Y (horizon Y η) = η
  value : let T := horizon Y η
          let H := midpoint Y T
          M/(1+η) ≤ H ∧ H ≤ (1+δ)*M/(1+η) ∧ Y T = (1-η)*H*T^4

theorem excursion (p : ∀ i, 0 ≤ α i) (j : 0 < intensity α)
    (h : Visible (current₀ d) P)
    (e : Estimate d α P Y₀ H₀ ρ)
    (u : 0 < δ) (q : m * (intensity α)^2 ≤ H₀) (w : 2*ρ ≤ δ*m) :
    Excursion Y₀ H₀ δ := by
  have y : 0 < shares α 0 + shares α 2 := by rw [shares_sum j]; exact zero_lt_one
  have f := (curve_strict d h (shares_pos p 0) (shares_pos p 2) y).antitoneOn
  intro t ht s hs
  have c := f (show intensity α*s ∈ Ioi (0:ℝ) from mul_pos j hs.1)
    (show intensity α*t ∈ Ioi (0:ℝ) from mul_pos j ht.1)
    (mul_le_mul_of_nonneg_left hs.2 j.le)
  have z := e.pulse s ⟨hs.1,hs.2.trans ht.2⟩
  have a := e.pulse t ht
  rw [mul_comm ((intensity α)^2),← div_div,abs_le] at z a
  have g : 2*ρ ≤ δ*H₀ / (intensity α)^2 := by
    apply w.trans
    rw [le_div_iff₀ (pow_pos j 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left q u.le
  apply (div_le_div_iff_of_pos_right (pow_pos j 2)).mp
  rw [add_div]
  linarith only [g,z.1,a.2,c]

theorem longer {a B : ℝ} (h : Law l P α Y₀ H₀ η k)
    (x : Excursion Y₀ H₀ δ) (v : Band Y₀ H₀ η (1+intensity α) (1+intensity α) a B)
    (u : 0 < η) (r : η < 1) (p : 1 ≤ intensity α) (b₀ : B ≤ intensity α)
    (i : γ < 2/(1+η)) (g : 0 < γ) (o : δ < η)
    (f : 2*γ*((1+η)+2)*k ≤ (2-γ*(1+η))*a) :
    Longer Y₀ H₀ η γ δ := by
  have b := v.signal
  have j : 0 < intensity α := zero_lt_one.trans_le p
  have e : 0 < 1+intensity α := by positivity
  have q : horizon Y₀ η < 10 := by
    apply lt_of_le_of_lt (v.bounds.2.1.trans v.bounds.2.2)
    exact (div_lt_iff₀ e).mpr (by linarith only [p,b₀])
  refine ⟨b,q,?_,fun _ => b.identified u r q,b.tight u r q,x.terminal b u r o q⟩
  have y : 0 < 2-γ*(1+η) := sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < 1+η)).mp i)
  have w : a ≤ 2*(intensity α*horizon Y₀ η) := by
    apply ((div_le_iff₀ e).mp v.bounds.1).trans
    linarith only [mul_le_mul_of_nonneg_right p (b.first_pos u).1.le]
  have t := h.improvement l u
  apply lt_of_mul_lt_mul_left _ j.le
  linarith only [mul_le_mul_of_nonneg_left w y.le, f, mul_lt_mul_of_pos_left t g]

end Refit
end Relaxation
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
