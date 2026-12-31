/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixVariation
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixBox

/-! # A rate-independent momentum-section norm bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open Pulse.Exterior
namespace Streaming
variable {R C h A Q B t : ℝ} {S : Finset Space} {g : Space → Space → ℝ}
    {Y : Space → Pulse.Exterior.Profile} {x p : Space}
    (m : Mesh R h S g C)
    (sm : ∀ j i, ContDiff ℝ 1 (Y j i))

variable {L : ℝ}

def electric (Q B : ℝ) : Species.Momentum → ℝ :=
  (univ ×ˢ closedBall (0:Space) Q).indicator (fun _ => B)

theorem electric_mem (Q B : ℝ) : MemLp (electric Q B) 2 Species.μ :=
  memLp_indicator_const 2
    (MeasurableSet.univ.prod measurableSet_closedBall).nullMeasurableSet _
    (Or.inr (isCompact_univ.prod (isCompact_closedBall ..)).measure_lt_top.ne)

include m sm in
theorem slice (u : RadialTrial (mix S g Y)) (e : ℝ) (D H : Flight.Field)
    (ph : 0 < h) (a : 0 ≤ L) (b₀ : 0 ≤ B)
    (b : ∀ z i p, ‖fderiv ℝ (fun u => Y z i (t,u)) p‖ ≤ B)
    (d : ∀ x, ‖D.val t x‖ ≤ A)
    (l : ∀ z j, eLpNorm (value (Y z) t - value (Y j) t) 2 Species.μ ≤
      ENNReal.ofReal (L * dist z j))
    (cap : ∀ z i p, Q < ‖p‖ → Y z i (t,p) = 0)
    (j : R+1 ≤ ‖x‖ → ∀ y, value (Y x) t y = 0) :
    eLpNorm (fun y => drag (mix S g Y) masses (charges e) D H t (x,y)) 2 Species.μ ≤
      ENNReal.ofReal (C*L) +
        eLpNorm (electric Q (B * (‖charges e‖ * |A|))) 2 Species.μ := by
  have v : Continuous (drag (mix S g Y) masses (charges e) D H t) :=
    (u.time_cont t).sub
      ((stream_test masses (charges e) D H u.smooth u.compact masses_pos).eval_cont t)

  refine (eLpNorm_mono_real
    (v.comp ((continuous_const (y:=x)).prodMk continuous_id)).aestronglyMeasurable
    (g:=variations S g Y t x + electric Q (B * (‖charges e‖ * |A|))) ?_).trans
      ((eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
        (add_le_add (variation m x ph a l) le_rfl))
  intro y
  rw [Pi.add_apply,electric]
  by_cases o : ‖y.2‖ ≤ Q
  · rw [indicator_of_mem (show y ∈ univ ×ˢ closedBall (0:Space) Q from
      ⟨mem_univ _,mem_closedBall_zero_iff.mpr o⟩)]
    exact point m sm u e D H b₀ b d y (fun a => j a y)
  rw [indicator_of_notMem (show y ∉ univ ×ˢ closedBall (0:Space) Q from
      fun c => o (mem_closedBall_zero_iff.mp c.2)),add_zero]
  change ‖drag (mix S g Y) masses (charges e) D H t (x,y.1,y.2)‖ ≤ _
  rw [momentum m sm cap u e D H y.1 (not_le.mp o),norm_zero]
  exact variations_pos _ _ _

end Streaming

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
