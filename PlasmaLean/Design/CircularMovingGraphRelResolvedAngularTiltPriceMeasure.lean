/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceSpan
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerTiming

/-! # A common lower bound for every sensor containing a fixed rim -/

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


namespace Sensor
open Real Forms Contract

theorem price_mono {D D' : Set Space} (j : D ⊆ D') (e : Space) (B : MaxwellGroup.State) :
    price D e B ≤ price D' e B := by
  have n : ‖probe D e B‖ ≤ ‖probe D' e B‖ := by
    rw [Lp.norm_def,Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top ?_
    rw [eLpNorm_congr_ae (probe_ae D e B),eLpNorm_congr_ae (probe_ae D' e B)]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ j)
  have p : 0 < pressureUnit * SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n 2) p.le) (by norm_num)

theorem price_upper (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : ∀ i, 0 ≤ α i) (r : Measurement dc) (D : Set Space) {e : Space} (n : ‖e‖ = 1) :
    price D e (affine d₀ (α 0) (α 2)) ≤ coefficient d₀ (α 0) (α 2) := by
  have k := slope_electric dc ((slope_iff d₀ r p).mpr rfl)
  have j := probe_gap D e n k (map_zero project)
  rw [map_zero,norm_zero,sub_zero,abs_norm,sub_zero] at j
  have z : 0 < pressureUnit * SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) j 2) z.le) (by norm_num)

variable {R : ℝ}

/-- The same quadratic lower constant covers all larger detectors and
all polarizations. The upper estimate is the actual total coefficient. -/
theorem SharpSpan.envelope (s : SharpSpan v) (o : Rolling (outsideRegion v) R)
    (m : w/Λ < R) (r : Measurement dc) (p : ∀ i, 0 ≤ α i) (a : 0 < δ) :
    ∃ c > (0:ℝ), ∀ D : Set Space, rim v w Λ δ ⊆ D →
      ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      c*(1+s+t)^2 ≤ price D e (affine dc s t) := by
  obtain ⟨n,h,k⟩ := s.floor o m r p a
  exact ⟨n,h,fun _ j e l x hx y hy => (k e l x hx y hy).trans (price_mono j e _)⟩

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
