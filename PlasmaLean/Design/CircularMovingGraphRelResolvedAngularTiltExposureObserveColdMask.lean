/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveIntercept
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesColdRest

/-! # Any multiplier constant on the three launch species acts as a scalar on a cold rim -/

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


def localize (D : Set Space) : MaxwellGroup.State →L[ℝ] Lp Fiber 2 (volume.restrict D) :=
  LpToLpRestrictCLM Space Fiber ℝ volume 2 D

theorem localize_ae (D : Set Space) (B : MaxwellGroup.State) :
    ⇑(localize D B) =ᵐ[volume.restrict D] ⇑B := LpToLpRestrictCLM_coeFn ℝ D B

theorem localize_le (D : Set Space) (B : MaxwellGroup.State) :
    ‖localize D B‖ ≤ ‖B‖ := norm_Lp_toLp_restrict_le D B

theorem Off.mask {f : Species.Momentum → ℝ} {F₀ : ℝ}
    (h : Off d δ) (m : Mask f F₀) (r : ℝ) (k : ∀ i : Species.Momentum, i.1 < 3 → f i = r) :
    localize (Sensor.rim v w Λ δ) (read (chargeUnit ε) L f (source d 0)) =
      r • localize (Sensor.rim v w Λ δ) (current (chargeUnit ε) L (source d 0)) := by

  have u : Mask (fun _ => r) |r| := ⟨measurable_const,fun _ => le_rfl⟩
  trans localize (Sensor.rim v w Λ δ) (read (chargeUnit ε) L (fun _ => r) (source d 0))
  · apply Lp.ext
    refine (localize_ae ..).trans (EventuallyEq.trans ?_ (localize_ae ..).symm)
    apply (ae_restrict_iff' (Sensor.measurable_rim (d:=d) δ)).mpr
    have j := orbit_seed d le_rfl
    filter_upwards [toCurrent_eq (chargeUnit ε) L (m.mem (source d 0)),
      toCurrent_eq (chargeUnit ε) L (u.mem (source d 0)),h _ j,
      Measure.ae_ae_of_ae_prod (source_ae d le_rfl)] with z y a b c q
    rw [read,read,y,a,currentPart,currentPart]
    apply integral_congr_ae
    filter_upwards [b q.2,c] with p o l
    rcases lt_or_ge p.1 3 with g | g
    · rw [k _ g]
    rw [l,drive,Pi.sub_apply,o,Rates.product_drift j (z,p) g,sub_zero,mul_zero,mul_zero]
  rw [← map_smul]
  exact congrArg _ (read_mul (chargeUnit ε) L r (Lp.memLp (source d 0)))


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
