/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumJoule

/-! # The exposure increment and its derivative at zero -/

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
variable {j g : ℝ} {m : ℝ → ℝ}


variable {i : Fin 6}

/-- Increment when exposure is multiplied by a fixed factor, divided
by the original exposure, with the tangent value at zero. -/
def gainAt (d : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6) (a t : ℝ) :=
  if t = 0 then (a-1) • Relaxation.slope d.profile.data i
  else t⁻¹ • (Relaxation.average d.profile.data i (t*a) - Relaxation.average d.profile.data i t)

theorem gain_cont (d : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6) (p : 0 ≤ a) :
    ContinuousOn (gainAt d i a) (Ici 0) := by
  intro t ht
  rw [← insert_Ioi,continuousWithinAt_insert]
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · subst t
    rw [ContinuousWithinAt,show gainAt d i a 0 = (a-1) • Relaxation.slope d.profile.data i
      by simp [gainAt],sub_smul,one_smul]
    apply ((average_ray_zero d.profile.data i p).sub (small_slope d.profile.data i)).congr'
    filter_upwards [self_mem_nhdsWithin] with t h
    simp only [gainAt,ite_eq_right (ne_of_gt h),smul_sub]
  have k : ContinuousOn (fun t : ℝ => t⁻¹ • (Relaxation.average d.profile.data i (t*a) -
      Relaxation.average d.profile.data i t)) (Ioi 0) :=
    (continuousOn_id.inv₀ (fun _ h => ne_of_gt h)).smul
      ((Relaxation.ray_cont _ _ p).sub ((average_cont _ _).mono Ioi_subset_Ici_self))
  exact (k.congr (fun _ o => ite_eq_right (ne_of_gt o))) t h

theorem tangent_positive (h : Visible (current₀ d₀) P) (r : i = 0 ∨ i = 2) :
    0 < ‖P (Relaxation.slope d₀.profile.data i)‖ := by
  have z := norm_pos_iff.mpr (average_bright d₀ h r zero_lt_one).nonzero
  apply z.trans_le
  apply ge_of_tendsto ((P.continuous.tendsto _).comp (small_slope d₀.profile.data i)).norm
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t p k
  have f := average_lower d₀ h r (le_of_lt p)
  rw [min_eq_right (le_of_lt k)] at f
  simp only [Function.comp_apply,map_smul,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr (le_of_lt p)),inv_mul_eq_div]
  exact (le_div_iff₀ p).mpr f

theorem gain_positive (h : Visible (current₀ d₀) P) (r : i = 0 ∨ i = 2)
    (k : 1 < a) (p : 0 ≤ t) :
    0 < ‖P (gainAt d₀ i a t)‖ := by
  rcases p.eq_or_lt with u|u
  · subst t
    rw [gainAt,ite_eq_left rfl,map_smul,norm_smul,Real.norm_of_nonneg (sub_pos.mpr k).le]
    exact mul_pos (sub_pos.mpr k) (tangent_positive h r)
  rw [gainAt,ite_eq_right u.ne',map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p)]
  exact mul_pos (inv_pos.mpr u) <| norm_pos_iff.mpr <|
    (average_increase d₀ h r p (lt_mul_of_one_lt_right u k)).nonzero

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
