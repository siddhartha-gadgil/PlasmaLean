/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticShift

/-! # The reciprocal exposure mesh determines the analytic continuation -/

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


namespace Helium

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reciprocal mesh accumulates at unit exposure and misses that point. -/
theorem flat_reciprocal {H : ℝ → E} (h : AnalyticOnNhd ℝ H univ)
    (Z P W : E) (D : ℝ)
    (r : ∀ m : ℕ, let s := 1 + 1 / ((m : ℝ) + 1);
                   ‖(s^2/2) • Z + s • P - W + H s‖^2 = (s^4/4)*D)
    {a : ℝ} (p : 0 < a) :
    Tendsto (fun n : ℕ => Real.exp (-a*(n:ℝ)) • H (-(n:ℝ))) atTop (𝓝 0) := by
  have z : Tendsto (fun m : ℕ => 1 + 1 / ((m:ℝ)+1)) atTop (𝓝[≠] (1:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m => ?_⟩
    · simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜:=ℝ)).const_add 1
    · have g : 0 < 1 / ((m:ℝ) + 1) := by positivity
      exact (lt_add_of_pos_right 1 g).ne'
  apply flat_decay h Z P W D _ p
  have e := quadratic_frequent h Z P W D (s₀:=1)
  intro s _
  apply e _ s
  exact z.frequently (Eventually.of_forall r).frequently

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
