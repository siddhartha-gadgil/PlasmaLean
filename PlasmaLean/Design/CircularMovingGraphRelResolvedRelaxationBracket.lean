/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationHorizon

/-! # The first loss of accuracy and last accurate reading have the same asymptotic -/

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

variable {Y₀ : ℝ → ℝ} {H₀ ρ : ℝ}

theorem Estimate.bracket (h : Visible (current₀ d) P) (u : ‖P‖ ≤ 1)
    (a : 0 < η) (b : η < 1) (i : 0 < U) (o : 0 < k)
    (p : ∀ i, 0 ≤ α i) (n : cap d U η ≤ intensity α)
    (l : U ≤ peak d.profile.data P (shares α 0) (shares α 2))
    (m : Drop d.profile.data P (shares α 0) (shares α 2) k j (cap d U η))
    (r : 0 < ρ) (f : 3*ρ ≤ η*U) (g : 3*ρ ≤ j)
    (e : Estimate d α P Y₀ H₀ ρ)
    (w : Threshold d.profile.data P (shares α 0) (shares α 2) η z) :
    Bracket Y₀ H₀ η (intensity α) z (2*k) := by
  have v := shares_pos p 0
  have q := shares_pos p 2
  have c := threshold_bound d u v q i b l w
  have y := (cap_pos d i b).trans_le n
  have a₀ := shares_sum y
  have h₀ := f.trans (mul_le_mul_of_nonneg_left l a.le)
  have t : 0 < H₀ / (intensity α)^2 := by
    have j := (abs_le.mp e.launch).1
    linarith only [j,r,l,f,mul_lt_of_lt_one_left i b]
  have s : 0 < H₀ := (div_pos_iff_of_pos_right (pow_pos y 2)).mp t
  apply bracket_of_bounds s y w.1 (by positivity) (c.trans n)

  · intro t ht x
    rw [accurate_iff y ht.1]
    have z := drop_before d h v q a₀ m o c (mul_pos y ht.1) x
    rw [w.2] at z
    exact early_error r a b h₀ g (e.pulse t ht) e.launch z
      (curve_below d h v q (by rw [a₀];exact zero_lt_one) (mul_pos y ht.1)).le
  intro t ht x
  rw [accurate_iff y ht.1] at x
  by_contra! f
  have z := drop_after d h v q a₀ m o c w.1 f
  rw [w.2] at z
  exact (late_error r a b g (e.pulse t ht) e.launch z).not_ge x

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
