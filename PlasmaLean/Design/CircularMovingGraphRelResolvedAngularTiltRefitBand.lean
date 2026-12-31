/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitMeter

/-! # Uniform horizons for every rate, with no positive minimum rate -/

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

open Tritium

/-- The prefix uses one common coefficient. In the upper bound the
coefficient may be reselected at the endpoint, subject only to launch
accuracy. The larger clock E accounts for charges absent or isotropic at
release. -/
structure Band (Y : ℝ → ℝ) (M η K E a B : ℝ) : Prop where
  signal : Record Y M
  start : a / E ∈ Ioc (0:ℝ) 1
  fit : Fits Y M η (a/E)
  bounds : a/E ≤ horizon Y η ∧ horizon Y η ≤ last Y M η ∧ last Y M η ≤ B/K

variable {m r A₀ B₀ N : ℝ}

theorem build (i : 0 < m) (a : 0 < η) (a' : η < 1) (j : 0 < k)
    (e : m*k^2 ≤ H₀) (n : ∀ t ∈ Icc (0:ℝ) 10, Y₀ t ≤ N*t^2)
    (h : Readout d dc P Y₀ H₀) (f : Tendsto (fun t => Y₀ t/t^4) (𝓝[>] 0) (𝓝 H₀))
    (w : TimeBand Y₀ H₀ η k (A₀*k/r) B₀) :
    Band Y₀ H₀ η k r A₀ (lateBound N (m/(1+η)) η) := by
  have l : A₀*k/r/k = A₀/r := by field_simp
  have q := w.inside
  have z := w.early
  rw [l] at q z
  exact ⟨record d h w.positive f,q,z,
    fits_le ⟨q.1.le,q.2.trans (by norm_num)⟩ z,first_le_last f,late i a a' j e n⟩

theorem Band.cone (w : Band Y₀ H₀ η k r A₀ B₀) (s : 0 < r)
    (p : r ≤ U*k) :
    (A₀/U)/k ≤ horizon Y₀ η ∧ horizon Y₀ η ≤ B₀/k := by
  have y := (div_pos_iff_of_pos_right s).mp w.start.1
  rw [div_div]
  exact ⟨(div_le_div_of_nonneg_left y.le s p).trans w.bounds.1,
    w.bounds.2.1.trans w.bounds.2.2⟩

end Refit
end Relaxation
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
