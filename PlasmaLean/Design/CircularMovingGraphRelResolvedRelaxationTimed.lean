/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationBracket

/-! # A single predicted exposure for both accuracy horizons -/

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

/-- The positive root uses only the launch, the observation, the two
proportions and the requested relative accuracy. -/
structure Timed (P : MaxwellGroup.State →L[ℝ] H)
    (α : Fin 6 → ℝ) (Y : ℝ → ℝ) (H η ε : ℝ) : Prop where
  unique : ∃! z, Threshold l P (shares α 0) (shares α 2) η z
  times : ∀ z, Threshold l P (shares α 0) (shares α 2) η z →
    Bracket Y H η (intensity α) z ε

theorem Estimate.timed (h : Visible (current₀ d) P) (u : ‖P‖ ≤ 1)
    (a : 0 < η) (b : η < 1) (i : 0 < U) (o : 0 < k)
    (p : ∀ i, 0 ≤ α i) (n : cap d U η ≤ intensity α)
    (l : U ≤ peak d.profile.data P (shares α 0) (shares α 2))
    (m : Drop d.profile.data P (shares α 0) (shares α 2) k j (cap d U η))
    (r : 0 < ρ) (f : 3*ρ ≤ η*U) (g : 3*ρ ≤ j)
    (e : Estimate d α P Y₀ H₀ ρ) :
    Timed d.profile.data P α Y₀ H₀ η (2*k) := by
  have z := shares_sum ((cap_pos d i b).trans_le n)
  exact ⟨threshold_unique d h (shares_pos p 0) (shares_pos p 2)
    (by rw [z]; exact zero_lt_one) a b,
    fun _ w => e.bracket d h u a b i o p n l m r f g w⟩

def AllTimed (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement dc)
    (δ η ε : ℝ) : Prop :=
  Timed d.profile.data project α (electricJoules dc) (coefficient d (α 0) (α 2)) η ε ∧
  ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ e : Space, ‖e‖ = 1 →
      Timed d.profile.data (Sensor.probe D e) α (measuredJoules dc D e r)
        (Sensor.price D e (affine d (α 0) (α 2))) η ε

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
