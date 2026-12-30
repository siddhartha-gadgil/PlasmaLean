/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveConvergence
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveMaxwell
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedMaxwellProfile

/-! # Strong electric response on clocks faster than tritium -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

theorem projected (a : Rates) (q L : ℝ) (G : ℝ → PhaseHilbert) (s : ℝ) :
    project (response (a.restSlow q L) (a.restFast q L) G s) =
      response (a.restSlow q L) (a.restFast q L) G s := by
  rw [response,map_smul]
  apply congrArg ((2/s^2) • ·)
  apply fixed_integral
  intro t
  unfold correction
  apply fixed_integral
  intro u
  rw [map_add,Rates.restSlow,Rates.restFast,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,electric_current,electric_current]

theorem Path.electric (h : Path a R y α) (p : 0 < s) (e : 0 < η) :
    ∀ᶠ n in atTop, ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α n)), Measurement d →
      ‖normalizedElectric d (s/y n) -
        (response (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
          (fun _ => source d₀ 0) s + pulseSlope d₀.profile.data (α n) 0)‖ ≤ η := by
  filter_upwards [Observe.maxwell d₀ h.pos h.left h.right h.high _
    p (slope_cont a (chargeUnit ε) L (source d₀ 0)) (h.current_limit d₀ p) η e] with n v d r
  have i := project.le_of_opNorm_le electric_projection
    (normalizedChange d (s/y n) -
      (response (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
        (fun _ => source d₀ 0) s + pulseSlope d₀.profile.data (α n) 0))
  rw [map_sub,map_add,projected,Mixed.electric_slope,one_mul] at i
  exact i.trans (v d r)

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
