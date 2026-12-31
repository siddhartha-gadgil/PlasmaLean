/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumEnvelope

/-! # Response per squared time and calibration of the active rate -/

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

def perSquare (Y : ℝ → ℝ) (t : ℝ) := Y t / t^2

def onset (a c E : ℝ) := Real.sqrt (E/c) / a

theorem onset_pos (i : 0 < a) (j : 0 < c) (p : 0 < E) : 0 < onset a c E :=
  div_pos (Real.sqrt_pos.mpr (div_pos p j)) i

theorem Envelope.squared (h : Envelope Y a c C σ) (v : t ∈ Ioc (0:ℝ) σ) :
    perSquare Y t ∈ Icc (c * min (a*t) 1 ^ 2) (C * min (a*t) 1 ^ 2) := by
  have u := pow_pos v.1 2
  rw [perSquare,mem_Icc,le_div_iff₀ u,div_le_iff₀ u,mul_assoc,mul_assoc,
    mul_comm _ (t^2),← mul_pow]
  exact h.growth _ v

theorem onset_le (i : 0 < a) (j : 0 < c) (u : 0 < t) :
    onset a c E ≤ t ↔ E ≤ c * (a*t)^2 := by
  rw [onset,div_le_iff₀' i,Real.sqrt_le_iff,and_iff_right (mul_pos i u).le,div_le_iff₀' j]

theorem onset_lt (i : 0 < a) (j : 0 < c) (u : 0 < t) :
    onset a c E < t ↔ E < c * (a*t)^2 := by
  rw [onset,div_lt_iff₀' i,Real.sqrt_lt' (mul_pos i u),div_lt_iff₀' j]

theorem Envelope.squared_above (h : Envelope Y a c C σ) (v : t ∈ Ioc (0:ℝ) σ)
    (q : E ≤ c) (k : onset a c E ≤ t) : E ≤ perSquare Y t := by
  refine le_trans ?_ (h.squared v).1
  rcases le_total (a*t) 1 with x|x
  · rw [min_eq_left x]
    exact (onset_le (zero_lt_one.trans_le h.strength) h.lower v.1).mp k
  rw [min_eq_right x,one_pow,mul_one]
  exact q

theorem Envelope.squared_min (h : Envelope Y a c C σ) (v : t ∈ Ioc (0:ℝ) σ)
    (k : E ≤ perSquare Y t) : onset a C E ≤ t := by
  have m := zero_lt_one.trans_le h.strength
  refine (onset_le m h.upper v.1).mpr ((k.trans (h.squared v).2).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_min (mul_pos m v.1).le zero_le_one) (min_le_left ..) 2) h.upper.le

theorem Envelope.activation (h : Envelope Y a c C σ) (p : 0 < E) (l : E < c*σ^2) :
    Crossing (perSquare Y) E σ (onset a C E) (onset a c E) := by
  have i := zero_lt_one.trans_le h.strength
  have u := h.interval
  have k := onset_pos i h.lower p
  have q : onset a c E ≤ σ := (onset_le i h.lower u.1).mpr
    (l.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.1.le
      (le_mul_of_one_le_left u.1.le h.strength) 2) h.lower.le))
  have x : E < c := l.trans_le <| mul_le_of_le_one_right h.lower.le
    (by simpa using pow_le_pow_left₀ u.1.le u.2 2)
  have j := h.squared_above ⟨k,q⟩ x.le le_rfl
  have m := h.squared_min ⟨k,q⟩ j
  refine crossing (h.continuous.div (continuousOn_id.pow 2) (fun _ v =>
    (pow_pos v.1 2).ne')) (onset_pos i h.upper p) k q ?_ j ?_
  · intro t v
    exact lt_of_not_ge fun y => v.2.not_ge (h.squared_min ⟨v.1,(v.2.le.trans m).trans q⟩ y)
  intro t v
  have z := k.trans v.1
  refine lt_of_lt_of_le ?_ (h.squared ⟨z,v.2⟩).1
  rcases le_total (a*t) 1 with b|b
  · rw [min_eq_left b]
    exact (onset_lt i h.lower z).mp v.1
  rw [min_eq_right b,one_pow,mul_one]
  exact x

theorem amplitude_min (u : 0 < t) :
    amplitude a t = min a t⁻¹ * t^2 := by
  rw [amplitude,pow_two,← mul_assoc,min_mul_of_nonneg _ _ u.le,inv_mul_cancel₀ u.ne',mul_comm]

/-- Every reading bounds the clipped active strength by a fixed factor.
The constants do not depend on the other four species. -/
theorem Envelope.inverse (h : Envelope Y a c C σ) (v : t ∈ Ioc (0:ℝ) σ) :
    min a t⁻¹ ∈ Icc (Real.sqrt (Y t/C)/t^2) (Real.sqrt (Y t/c)/t^2) := by
  have q := h.growth t v
  have i := v.1
  have x := amplitude_pos (zero_lt_one.trans_le h.strength) i
  rw [mem_Icc,div_le_iff₀ (pow_pos i 2),le_div_iff₀ (pow_pos i 2),← amplitude_min i]
  exact ⟨Real.sqrt_le_iff.mpr ⟨x.le,(div_le_iff₀' h.upper).mpr q.2⟩,
    Real.le_sqrt_of_sq_le ((le_div_iff₀' h.lower).mpr q.1)⟩

theorem Envelope.unsaturated (h : Envelope Y a c C σ) (v : t ∈ Ioc (0:ℝ) σ)
    (k : Y t < c*t^2) :
    a < t⁻¹ ∧ a ∈ Icc (Real.sqrt (Y t/C)/t^2) (Real.sqrt (Y t/c)/t^2) := by
  have u : a*t < 1 := by
    by_contra! e
    have g := (h.growth t v).1
    rw [amplitude,min_eq_right e,mul_one] at g
    exact k.not_ge g
  have i : a < t⁻¹ := by rwa [← one_div,lt_div_iff₀ v.1]
  exact ⟨i,by simpa only [min_eq_left i.le] using h.inverse v⟩

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
