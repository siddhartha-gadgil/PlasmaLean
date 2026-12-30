/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailGrid

/-! # Translate the grid error to the normalized electric response -/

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

variable {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {U V Z W : H} {Q : H →L[ℝ] J} {a D C : ℝ}

theorem normalize (Q : H →L[ℝ] J) (Y : H) (r : ℝ) (k : 0 < s) :
    |‖Q Y‖^2 - (s^4/4)*r| = (s^4/4)* |‖Q ((2/s^2) • Y)‖^2 - r| := by
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)/s^2),
    ← abs_of_nonneg (show 0 ≤ s^4/4 by positivity), ← abs_mul,
    abs_of_nonneg (show 0 ≤ s^4/4 by positivity)]
  congr 1
  field_simp
  ring

theorem normalize_gap (Q : H →L[ℝ] J) (Y : H) (r : ℝ) (k : Five t s)
    (p : 1 ≤ t) (h : C ≤ |‖Q Y‖^2 - (s^4/4)*r|) :
    C/((5*t)^4/4) ≤ |‖Q ((2/s^2) • Y)‖^2 - r| := by
  have a := zero_lt_one.trans_le p
  have m := k.mem p
  rw [normalize Q Y r (a.trans_le m.1)] at h
  apply (div_le_iff₀' (by positivity : 0 < (5*t)^4/4)).mpr
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (a.trans_le m.1).le m.2 _) (by norm_num))
    (abs_nonneg _))

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
