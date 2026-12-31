/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumShield
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumMargin

/-! # The exact local pressure balance before exposure averaging -/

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

open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}
variable {e : Space} {η : ℝ}

variable {a : Spectrum} (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem current_ae (q L : ℝ) (X : PhaseHilbert) :
    ⇑(current q L X) =ᵐ[volume] currentPart q L X := by
  have m : pack X = X := Lp.ext (pack_ae (Lp.memLp X))
  exact (show current q L X = toCurrent q L X by
    rw [← current_pack _ _ (Lp.memLp X),m]) ▸ toCurrent_eq q L (Lp.memLp X)

theorem base_instant (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    base.instant d₀ 0 0 = intercept d₀ := by
  have z : base.driver d₀ 0 = source d₀ 0 := by simp [base,finite,driver]
  rw [instant,z,← rest_intercept d₀ p r,kernel,ContinuousLinearMap.comp_apply]
  apply Lp.ext
  let X := source d₀ 0
  filter_upwards [current_ae (chargeUnit ε) L ((base.mask 0).transform X),
    current_ae (chargeUnit ε) L X,Measure.ae_ae_of_ae_prod ((base.mask 0).ae X)]
    with z l g m
  rw [l,g,currentPart,currentPart]
  refine integral_congr_ae ?_
  filter_upwards [m] with y h
  rw [h]
  by_cases j : ‖y.2‖ = 0
  · have b : cutoffWeight (chargeUnit ε) L y = 0 := by
      unfold cutoffWeight
      apply indicator_apply_eq_zero.mpr
      intro _
      simp [Species.weight,Average.V,norm_eq_zero.mp j,Species.electric]
    rw [b,smul_zero,smul_zero]
  simp [multiplier,base,finite,j]

theorem steady_eq (f : a.Fixed) (h : 0 ≤ s) (t : ℝ) (g : Off d₀ δ) :
    ∀ᵐ z, gasFraction v w Λ z ≤ δ →
      (a.instant d₀ s t + a.spatial d₀ s t) z =
      (base.instant d₀ 0 0 + base.spatial d₀ 0 0) z := by
  rw [← a.current_steady d₀ h t,← base.current_steady d₀ le_rfl 0]
  filter_upwards [a.steady_ae d₀ h t g,base.steady_ae d₀ le_rfl 0 g,
    current_ae (chargeUnit ε) L (a.steady d₀ s t),
    current_ae (chargeUnit ε) L (base.steady d₀ 0 0)] with z l u i j m
  rw [i,j,currentPart,currentPart]
  refine integral_congr_ae ?_
  filter_upwards [l m,u m] with y p q
  rw [p,q]
  by_cases e : y.1 = 1
  · rw [ite_eq_left e,ite_eq_left e]
  rw [a.drift_eq d₀ f h t z y e]

theorem correction_eq (f : a.Fixed) (h : 0 ≤ s) (t : ℝ) (g : Off d₀ δ)
    (r : Measurement dc) (p : ∀ i, 0 ≤ α i) (e : Space) :
    ∀ᵐ z, gasFraction v w Λ z ≤ δ →
      Sensor.direction e (a.instant d₀ s t z) = Sensor.direction e (intercept d₀ z) -
        chargeUnit ε * fieldDiv (a.correction d₀ s t e) z := by
  have j := steady_eq d₀ f h t g
  rw [base_instant d₀ r p] at j
  filter_upwards [j,Lp.coeFn_add (a.instant d₀ s t) (a.spatial d₀ s t),
    Lp.coeFn_add (intercept d₀) (base.spatial d₀ 0 0),a.spatial_eq d₀ h t e,
    base.spatial_eq d₀ le_rfl 0 e] with z y l m u v i
  have w := congrArg (Sensor.direction e) (y i)
  rw [l,m,Pi.add_apply,Pi.add_apply,map_add,map_add,u,v] at w
  rw [correction]
  erw [Plane.div_diff ((a.packet_smooth d₀ h t e).differentiable one_ne_zero z)
    ((base.packet_smooth d₀ le_rfl 0 e).differentiable one_ne_zero z)]
  linarith only [w]

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
