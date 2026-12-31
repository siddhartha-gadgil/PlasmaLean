/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumLaw

/-! # A closed-form amplitude clock and its exact inverse -/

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

/-- One plus the active scattering intensity. -/
def clockRate (α : Fin 6 → ℝ) := 1 + intensity α

/-- The comparison scale for the square root of measured energy. -/
def amplitude (a t : ℝ) := t * min (a*t) 1

/-- The exact inverse of the comparison scale at amplitude `r`. -/
def delay (a r : ℝ) := max (Real.sqrt (r/a)) r

theorem rate_ge (p : ∀ i, 0 ≤ α i) : 1 ≤ clockRate α :=
  le_add_of_nonneg_right (add_nonneg (p 0) (p 2))

theorem scaled (p : ∀ i, 0 ≤ α i) (h : t ∈ Ioc (0:ℝ) 1) :
    scale α t * t^2 ≤ amplitude (clockRate α) t ∧
    amplitude (clockRate α) t ≤ 2 * (scale α t * t^2) := by
  have i := h.1
  have q := one_le_inv₀ i |>.mpr h.2
  have j : amplitude (clockRate α) t = min (clockRate α) t⁻¹ * t^2 := by
    rw [amplitude,pow_two,← mul_assoc,min_mul_of_nonneg _ _ i.le,inv_mul_cancel₀ i.ne',mul_comm]
  rw [j,← mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have u := rate_ge p
    exact max_le (le_min u q) (min_le_min (le_add_of_nonneg_left zero_le_one) le_rfl)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rcases le_total (α 0 + α 2) t⁻¹ with k|k
  · have b : α 0 + α 2 ≤ scale α t :=
      (min_eq_left k).ge.trans (le_max_right ..)
    apply (min_le_left ..).trans
    rw [clockRate,Relaxation.intensity]
    linarith only [b,scale_one α t]
  have b : t⁻¹ ≤ scale α t := (min_eq_right k).ge.trans (le_max_right ..)
  apply (min_le_right ..).trans
  linarith only [b,scale_one α t]

theorem quadratic (i : 1 ≤ a) (k : t ∈ Ioc (0:ℝ) 1) :
    t^2 ≤ amplitude a t := by
  rw [amplitude,pow_two]
  exact mul_le_mul_of_nonneg_left (le_min (le_mul_of_one_le_left k.1.le i) k.2) k.1.le

theorem delay_pos (a : ℝ) (p : 0 < r) : 0 < delay a r := p.trans_le (le_max_right ..)

theorem delay_le (p : 0 < a) (u : 0 ≤ t) :
    delay a r ≤ t ↔ r ≤ amplitude a t := by
  rw [delay,max_le_iff,Real.sqrt_le_iff,div_le_iff₀ p,amplitude,
    mul_min_of_nonneg _ _ u,mul_one,le_min_iff,show t*(a*t) = t^2*a by ring]
  simp only [u,true_and]

theorem delay_lt (p : 0 < a) (u : 0 < t) :
    delay a r < t ↔ r < amplitude a t := by
  rw [delay,max_lt_iff,Real.sqrt_lt' u,div_lt_iff₀ p,amplitude,
    mul_min_of_nonneg _ _ u.le,mul_one,lt_min_iff,show t*(a*t) = t^2*a by ring]

theorem exact_delay (p : 0 < a) (q : 0 < r) : amplitude a (delay a r) = r :=
  le_antisymm (not_lt.mp fun j => lt_irrefl _ ((delay_lt p (delay_pos a q)).mpr j))
    ((delay_le p (delay_pos a q).le).mp le_rfl)

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
