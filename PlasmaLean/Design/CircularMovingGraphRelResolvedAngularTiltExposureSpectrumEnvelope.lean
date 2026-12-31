/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCrossing

/-! # Uniform absolute detection times in the two growth regimes -/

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


namespace Exposure
namespace Spectrum

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

/-- Energy is confined between two multiples of the squared amplitude
clock on the common positive time interval. -/
structure Envelope (Y : ℝ → ℝ) (a c C σ : ℝ) : Prop where
  strength : 1 ≤ a
  lower : 0 < c
  upper : 0 < C
  interval : σ ∈ Ioc (0:ℝ) 1
  continuous : ContinuousOn Y (Ioc (0:ℝ) σ)
  growth : ∀ t ∈ Ioc (0:ℝ) σ,
    Y t ∈ Icc (c * amplitude a t ^ 2) (C * amplitude a t ^ 2)

def lag (a c E : ℝ) := delay a (Real.sqrt (E/c))

theorem lag_pos (a : ℝ) (j : 0 < c) (p : 0 < E) :
    0 < lag a c E := delay_pos _ (Real.sqrt_pos.mpr (div_pos p j))

theorem amplitude_pos (p : 0 < a) (j : 0 < t) : 0 < amplitude a t :=
  mul_pos j (lt_min (mul_pos p j) zero_lt_one)

theorem lag_le (p : 0 < a) (q : 0 < c) (h : 0 < t) :
    lag a c E ≤ t ↔ E ≤ c * amplitude a t ^ 2 := by
  rw [lag,delay_le p h.le,Real.sqrt_le_iff,and_iff_right (amplitude_pos p h).le,
    div_le_iff₀' q]

theorem lag_lt (p : 0 < a) (q : 0 < c) (h : 0 < t) :
    lag a c E < t ↔ E < c * amplitude a t ^ 2 := by
  rw [lag,delay_lt p h,Real.sqrt_lt' (amplitude_pos p h),div_lt_iff₀' q]

theorem Envelope.capacity (h : Envelope Y a c C σ) (l : E ≤ c * σ^4) :
    lag a c E ≤ σ := by
  have q := h.interval
  apply (lag_le (zero_lt_one.trans_le h.strength) h.lower q.1).mpr
  rw [show σ^4 = (σ^2)^2 by ring] at l
  exact l.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (quadratic h.strength q) 2) h.lower.le)

/-- The lower and upper times contain the first and the last visit,
including any recrossings of the level observed in this interval. -/
theorem Envelope.absolute (h : Envelope Y a c C σ) (p : 0 < E) (l : E ≤ c * σ^4) :
    Crossing Y E σ (lag a C E) (lag a c E) := by
  have i := zero_lt_one.trans_le h.strength
  have q := h.capacity l
  have k := lag_pos a h.lower p
  have b := (lag_le i h.lower k (E:=E)).mp le_rfl
  have j : E ≤ Y (lag a c E) := b.trans (h.growth _ ⟨k,q⟩).1
  have m := (lag_le i h.upper k (E:=E)).mpr (j.trans (h.growth _ ⟨k,q⟩).2)
  refine crossing h.continuous (lag_pos a h.upper p) k q ?_ j ?_
  · intro t u
    have v : t ≤ σ := (u.2.le.trans m).trans q
    have k := (lag_le i h.upper u.1 (E:=E)).not.mp u.2.not_ge
    exact (h.growth t ⟨u.1,v⟩).2.trans_lt (lt_of_not_ge k)
  intro t u
  have x := k.trans u.1
  exact ((lag_lt i h.lower x).mp u.1).trans_le (h.growth t ⟨x,u.2⟩).1

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
