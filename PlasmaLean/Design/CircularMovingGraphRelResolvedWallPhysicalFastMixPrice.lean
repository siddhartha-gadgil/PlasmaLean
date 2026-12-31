/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixVolume

/-! # A uniform streaming price with no inverse mesh factor -/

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

def cost (R C L Q B e A : ℝ) : ℝ :=
  volumePrice (R+2) (ENNReal.ofReal (C*L) +
    eLpNorm (electric Q (B * (‖charges e‖ * |A|))) 2 Species.μ)

include m sm in
theorem price {L : ℝ} (u : RadialTrial (mix S g Y)) (e A : ℝ)
    (ph : 0 < h) (a : 0 ≤ L) (b₀ : 0 ≤ B)
    (b : ∀ z i t, t ∈ Icc (0:ℝ) 10 → ∀ p, ‖fderiv ℝ (fun u => Y z i (t,u)) p‖ ≤ B)
    (l : ∀ z j t, t ∈ Icc (0:ℝ) 10 →
      eLpNorm (value (Y z) t - value (Y j) t) 2 Species.μ ≤
        ENNReal.ofReal (L * dist z j))
    (cap : ∀ z i t, t ∈ Icc (0:ℝ) 10 → ∀ p, Q < ‖p‖ → Y z i (t,p) = 0)
    (j : ∀ x, R+1 ≤ ‖x‖ → ∀ t ∈ Icc (0:ℝ) 10, ∀ y, value (Y x) t y = 0) :
    Diffusive.DragPrice (mix S g Y) e A 10 (cost R C L Q B e A) Q := by
  intro D H t ht d _
  have v : Continuous (drag (mix S g Y) masses (charges e) D H t) :=
    (u.time_cont t).sub
      ((stream_test masses (charges e) D H u.smooth u.compact masses_pos).eval_cont t)
  have o := Ioo_subset_Icc_self ht

  have c := fun z i p => cap z i t o p
  constructor
  · apply slice_bound v (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,(electric_mem _ _).eLpNorm_ne_top⟩)
    · exact fun x => slice m sm u e D H ph a b₀ (fun z i => b z i t o)
        d (fun j k => l j k t o) c (fun k => j x k t o)
    · exact fun x k y => spatial m sm u e D H y k
  rintro ⟨x,i,p⟩ r
  constructor
  · exact le_of_not_gt fun y => r (momentum m sm c u e D H i y)
  · change p ≠ 0
    rintro rfl
    exact r (u.rest _ _ _ _ _ _ _)

end Streaming

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
