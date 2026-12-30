/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesBound
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesDifference
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesGenerator

/-! # The scaled angular residual tends to the given forcing -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

variable {a} {α : ℕ → Fin 6 → ℝ}

theorem Path.jump (h : a.Path R α) (j : a.Pair X Y) {f : ℝ → PhaseHilbert}
    (b : ∀ u ∈ Icc (0:ℝ) T, Angular.Bound (⇑(f u) - a.rhs X Y u) η)
    (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (0:ℝ) T,
      let V := a.shifted X Y (α n) r
      Angular.Bound (⇑(f r) - forced (a.shifted X Y (α n)) r +
        ((α n 1)⁻¹ • Angular.jump (Mixed.clock (α n)) δ V - lap V)) (2*η) := by
  obtain ⟨A,_,g⟩ := generator_bounded j.lead.toProfile T
  obtain ⟨B,_,d⟩ := bounded (time_profile j.aux) T
  have v : 0 < η/3 := by positivity
  filter_upwards [scale_small g h.error_small v,scale_small d h.factor_small v,
    h.high.eventually (eventually_gt_atTop 0),h.active] with n w k u l
  filter_upwards [generator_scaled (j.shift_profile (α n)) T u (h.pos n) v] with δ c s m
  dsimp only
  rw [j.difference u l]
  exact ((((b s m).add (w s m)).sub (k s m)).add (c s m)).mono (le_of_eq (by ring))

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
