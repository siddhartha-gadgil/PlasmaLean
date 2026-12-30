/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationChords

/-! # An explicit lower bound on separation from the predicted threshold -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}
variable {m : ℝ → ℝ} {C j k U : ℝ}
open Sensor

/-- A multiple of the reciprocal minimum peak gives an exposure at
which every curve has fallen below half the retained level. -/
theorem curve_late (u : ‖P‖ ≤ 1) (p : 0 ≤ x₁) (q : 0 ≤ x₂) (i : 0 < U)
    (a : η < 1) (m : cap d U η ≤ s) :
    curve d.profile.data P x₁ x₂ s ≤ (1-η)*U := by
  have b := (cap_pos d i a).trans_le m
  have k := curve_bound d u p q b
  have c := mul_pos (sub_pos.mpr a) i
  have r : energyRate (ceiling d) / ((1-η)*U) ≤ s^2 := by
    unfold cap at m
    nlinarith only [m,sq_nonneg (s-1/2)]
  exact le_of_mul_le_mul_right (k.trans ((div_le_iff₀' c).mp r)) (pow_pos b 2)

def cutoff (d : BalancedPulse b W S w Λ L F hi rate) (U η k : ℝ) :=
  cap d (U/2) η + k

def separation (d : BalancedPulse b W S w Λ L F hi rate) (U η k : ℝ) :=
  k * ((1-η)*(U/2)) / cutoff d U η k

theorem separation_pos (u : 0 < U) (v : η < 1) (o : 0 < k) :
    0 < separation d U η k :=
  div_pos (mul_pos o (mul_pos (sub_pos.mpr v) (half_pos u)))
    (add_pos (cap_pos d (half_pos u) v) o)

theorem margins (h : Visible (current₀ d) P) (u : ‖P‖ ≤ 1)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (r : 0 < x₁+x₂)
    (a : η < 1) (i : 0 < U) (o : 0 < k)
    (l : U ≤ peak d.profile.data P x₁ x₂) (w : Threshold d.profile.data P x₁ x₂ η z) :
    let f := curve d.profile.data P x₁ x₂
    (∀ s > 0, s ≤ z-k → f z + separation d U η k ≤ f s) ∧
      (∀ s, z+k < s → f s + separation d U η k ≤ f z) := by
  intro f
  have b := threshold_bound d u p q (half_pos i) a ((half_lt_self i).le.trans l) w
  have m : z < cutoff d U η k := b.trans_lt (lt_add_of_pos_right _ o)
  have n : k ≤ cutoff d U η k := le_add_of_nonneg_left (cap_pos d (half_pos i) a).le
  have e : f (cutoff d U η k) + (1-η)*(U/2) ≤ f z := by
    have j := curve_late d u p q (half_pos i) a (le_add_of_nonneg_right o.le)
    unfold f cutoff
    rw [w.2]
    linarith only [j,mul_le_mul_of_nonneg_left l (sub_pos.mpr a).le]
  have g := (curve_convex d h p q r).convexOn
  have y := curve_strict d h p q r
  have j := mul_pos (sub_pos.mpr a) (half_pos i)
  exact ⟨fun _ s t => left_chord g y j o w.1 m e s t,
    fun _ t => right_chord g y j o n w.1 m e t⟩

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
