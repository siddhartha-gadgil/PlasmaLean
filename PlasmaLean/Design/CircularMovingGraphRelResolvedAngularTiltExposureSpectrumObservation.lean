/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumActivation

/-! # Energy clocks from the common all-rate response -/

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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}

theorem continuous (h : Readout d₀ dc P Y G) :
    ContinuousOn Y (Ioc (0:ℝ) 10) := by
  have u : ContinuousOn (Relaxation.velocity dc) (Ioc (0:ℝ) 10) := by
    have k : ContinuousOn (fun t : ℝ => t⁻¹) (Ioc (0:ℝ) 10) :=
      continuousOn_id.inv₀ (fun _ i => i.1.ne')
    exact k.smul (dc.evolution.whole.continuous.sub
      (continuous_const (y := field v dc.width dc.length))).continuousOn
  have c : ContinuousOn (fun t => energyRate ‖P (Relaxation.velocity dc t)‖)
      (Ioc (0:ℝ) 10) :=
    continuousOn_const.mul ((P.continuous.comp_continuousOn u).norm.pow 2)
  refine (c.mul (continuousOn_id.pow 2)).congr ?_
  intro t i
  exact (div_eq_iff (pow_pos i.1 2).ne').mp (h.energy t i)

theorem observe (p : ∀ i, 0 ≤ α i) (q : 0 < c) (u : 0 < C) (s : σ ∈ Ioc (0:ℝ) 1)
    (a : Readout d₀ dc P Y G) {Z : ℝ → ℝ} (j : Record α Y Z c C η σ) :
    Envelope Y (clockRate α) (c/4) C σ := by
  refine ⟨rate_ge p,by positivity,u,s,
    (continuous a).mono (Ioc_subset_Ioc_right (s.2.trans (by norm_num))),?_⟩
  intro t i
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨i.1,i.2.trans s.2⟩
  obtain ⟨l,r⟩ := scaled p ht
  have h := (j t i).1
  have k := pow_pos i.1 4
  have z := mul_nonneg (zero_le_one.trans (scale_one α t)) (sq_nonneg t)
  have x := amplitude_pos (zero_lt_one.trans_le (rate_ge p)) i.1
  constructor
  · calc
      _ ≤ c/4 * (2 * (scale α t * t^2))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x.le r 2) (by positivity)
      _ = c * scale α t ^ 2 * t^4 := by ring
      _ ≤ Y t := (le_div_iff₀ k).mp h.1
  calc
    _ ≤ C * scale α t ^ 2 * t^4 := (div_le_iff₀ k).mp h.2
    _ = C * (scale α t * t^2)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z l 2) u.le

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
