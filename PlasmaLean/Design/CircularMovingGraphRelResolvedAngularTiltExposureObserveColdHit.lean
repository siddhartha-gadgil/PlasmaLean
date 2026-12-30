/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdResponse

/-! # Local convergence along a subsequence with negligible tritium exposure -/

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


theorem Off.intercept (h : Off d δ) (a : Rates) (u : 0 < s)
    (p : ∀ i, 0 ≤ α i) (r : Measurement dc) :
    localize (Sensor.rim v w Λ δ)
      (response (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
        (fun _ => source d 0) s + pulseSlope d.profile.data α 0) =
      localize (Sensor.rim v w Λ δ) (affine d (α 0) (α 2)) := by
  rw [map_add,h.second a u,rest_intercept d p r,pulseSlope_zero,affine,add_comm,← map_add]


theorem Off.hit (j : Off d δ) (R : ℝ)
    (t : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) (pt : ∀ n, 0 < t n)
    (p : ∀ n i, 0 ≤ α n i) (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R)
    (u : Tendsto t atTop (𝓝 0))
    (h : Tendsto (fun n => α n 1*t n) atTop (𝓝 0))
    {η : ℝ} (e : 0 < η) :
    ∃ n, ∀ d₁ : BalancedPulse b W S w Λ L F hi (Mixed.clock (α n)), Measurement d₁ →
      ‖localize (Sensor.rim v w Λ δ) (normalizedElectric d₁ (t n) - affine d (α n 0) (α n 2))‖ ≤ η := by
  let y := fun n => (t n)⁻¹
  have v₀ : Tendsto y atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨u,Eventually.of_forall pt⟩)
  obtain ⟨a,φ,_,_,f⟩ := resting_subsequence d R y α (fun n => inv_pos.mpr (pt n))
    p l r v₀ (by simpa [y] using h)
  obtain ⟨n,b⟩ := (f 1 zero_lt_one η e).exists
  refine ⟨φ n,fun d₁ m => ?_⟩
  have c := (localize_le (Sensor.rim v w Λ δ) _).trans (b d₁ m)
  erw [map_sub,j.intercept a zero_lt_one (p (φ n)) m] at c
  simpa only [y,one_div,inv_inv,map_sub] using c


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
