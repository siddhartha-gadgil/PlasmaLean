/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockOrbit

/-! # Removing tritium leaves a uniformly slow angular clock -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Mixed

variable {R y : ℝ} {Q : ℝ → ℝ}

def others (α : Fin 6 → ℝ) (i : Fin 6) := if i = 1 then 0 else α i

theorem Band.others_pos (h : Band R Q y α) (i : Fin 6) : 0 ≤ others α i := by
  unfold others
  split
  · exact le_rfl
  exact h.pos i

theorem Band.others_bound (h : Band R Q y α) : Angular.six (others α) ≤ 1 + 2 * Q y := by
  have n : 0 ≤ Q y := (h.pos 0).trans (h.bound 0 (by decide))
  have l (i : Fin 6) : others α i ≤ Q y := by
    by_cases a : i = 1
    · simpa [others,a] using n
    simpa [others,a] using h.bound i a
  unfold Angular.six
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg n).mpr ?_ |>.trans ?_)
  · linarith [l 0,l 2]
  · exact fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (h.others_pos i)]; exact l i
  linarith

theorem others_time (q : Tendsto (fun y => Q y / y) atTop (𝓝 0))
    (T : ℝ) {η : ℝ} (p : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ α, Band R Q y α → ∀ t > (0:ℝ), y*t ≤ T →
      Angular.six (others α)*t ≤ η := by
  have k : Tendsto (fun y : ℝ => ((1 + 2*Q y)/y)*T) atTop (𝓝 0) := by
    simpa only [add_div,mul_div_assoc,one_div,Function.comp_def,mul_zero,add_zero,
      zero_mul] using (tendsto_inv_atTop_zero.add (q.const_mul 2)).mul_const T
  filter_upwards [k.eventually (gt_mem_nhds p),eventually_gt_atTop (0:ℝ)] with y a g
  intro α h t pt j
  have n : 0 ≤ Q y := (h.pos 0).trans (h.bound 0 (by decide))
  calc
    _ ≤ (1+2*Q y)*t := mul_le_mul_of_nonneg_right h.others_bound pt.le
    _ = (1+2*Q y)/y*(y*t) := by field_simp
    _ ≤ (1+2*Q y)/y*T := mul_le_mul_of_nonneg_left j (by positivity)
    _ ≤ η := le_of_lt a

end Mixed

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
