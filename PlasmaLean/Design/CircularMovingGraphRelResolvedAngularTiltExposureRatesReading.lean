/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesPlan

/-! # The scaled correction vanishes in the measured current -/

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

theorem Path.near (h : a.Path R α) (j : a.Pair X Y) (q L T : ℝ) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0:ℝ) T,
      ‖current q L (pack (a.shifted X Y (α n) s)) - current q L (pack (X s))‖ ≤ η := by
  obtain ⟨B,_,l⟩ := bounded j.aux T
  let C := Real.sqrt (flowCost (charges q) L)
  have c : 0 ≤ C := Real.sqrt_nonneg _
  have u : 0 < η/(C+1) := by positivity
  filter_upwards [scale_small l h.factor_small u] with n v s m
  rw [current_pack _ _ ((j.shift_profile (α n)).test s).mem]
  refine (current_gap q L (j.lead.test s).mem (show Angular.Bound
    (a.shifted X Y (α n) s - X s) (η/(C+1)) by
      rw [shifted,add_sub_cancel_left]
      exact v s m)).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) u.le).trans_eq
    (div_mul_cancel₀ η (by positivity : C+1 ≠ 0))

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
