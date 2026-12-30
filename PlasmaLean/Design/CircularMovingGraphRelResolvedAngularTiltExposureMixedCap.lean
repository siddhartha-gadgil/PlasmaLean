/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixed

/-! # A continuous bound for the angular generator on an annulus -/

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


namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Discrepancy.Comparison

open Pulse.Retarded.Tilt

theorem cap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Space → ℝ) {k : Set E} (h : IsCompact k) {r : ℝ} (p : 0 < r)
    (L : ℝ) (c : ContDiff ℝ 2 (Function.uncurry f)) :
    ∃ C > (0:ℝ), ∀ a ∈ k, ∀ q : Space, ‖q‖ ∈ Icc r L →
      |Bath.AngleTest.lap (f a) q / ‖q‖^3| ≤ C := by
  have a : ContinuousOn (fun z : E × Space => Bath.AngleTest.lap (f z.1) z.2)
      (k ×ˢ Lap.shell r L) := by
    unfold Bath.AngleTest.lap
    refine continuousOn_finsetSum _ ?_
    intro i _ z l
    have w := Lap.joint_second (F:=f) (K:=k) (ρ:=r) (L:=L) (fun _ _ _ _ => c.contDiffAt)
      i (a:=z) l.1 l.2 0
    exact (w.comp (f:=fun t : E × Space => (t,(0:ℝ))) (by fun_prop)).continuousWithinAt
  obtain ⟨C,g⟩ := (h.prod (Lap.shell_compact r L)).exists_bound_of_continuousOn
    (a.div ((continuous_snd.norm.pow 3).continuousOn)
      (fun z l => pow_ne_zero _ (p.trans_le l.2.1).ne'))
  refine ⟨|C|+1,by positivity,fun x hx q hq => ?_⟩
  exact (g (x,q) ⟨hx,hq⟩).trans ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one))

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
