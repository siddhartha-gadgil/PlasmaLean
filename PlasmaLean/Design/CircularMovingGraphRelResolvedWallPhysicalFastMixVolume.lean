/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixSection

/-! # Integrating along space after estimating each momentum slice -/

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

/-- A spatial momentum norm envelope, independent of the particular
mesh or choice of fields. -/
def volumePrice (R : ℝ) (K : ℝ≥0∞) :=
  (eLpNorm ((closedBall (0:Space) R).indicator (fun _ => K.toReal)) 2 volume).toReal

theorem slice_bound {f : Species.Phase → ℝ} {K : ℝ≥0∞}
    (c : Continuous f) (k : K ≠ ⊤)
    (l : ∀ x, eLpNorm (fun y => f (x,y)) 2 Species.μ ≤ K)
    (p : ∀ x, R < ‖x‖ → ∀ y, f (x,y) = 0) :
    Bound f (volumePrice R K) := by
  let F := (closedBall (0:Space) R).indicator (fun _ => K.toReal)
  have a : MemLp F 2 volume := memLp_indicator_const 2
    measurableSet_closedBall.nullMeasurableSet _ (Or.inr measure_closedBall_lt_top.ne)
  have j : AEStronglyMeasurable f (volume.prod Species.μ) := c.aestronglyMeasurable
  have n : eLpNorm f 2 Species.ν ≤ eLpNorm F 2 volume := by
    rw [show Species.ν = volume.prod Species.μ from rfl,
      TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm j]
    refine eLpNorm_mono_eNorm (j.eLpNorm_prod_right (p:=2)) ?_

    intro x
    change eLpNorm (fun y => f (x,y)) 2 Species.μ ≤ ‖F x‖ₑ
    by_cases q : x ∈ closedBall (0:Space) R
    · rw [show F x = K.toReal from indicator_of_mem q _,Real.eNorm_of_nonneg
        ENNReal.toReal_nonneg,ENNReal.ofReal_toReal k]
      exact l x
    have u : (fun y => f (x,y)) = 0 :=
      funext fun y => p _ (not_le.mp (mt mem_closedBall_zero_iff.mpr q)) _
    simp [u]
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (n.trans_lt a.eLpNorm_lt_top),
    ENNReal.toReal_mono a.eLpNorm_ne_top n⟩

end Streaming

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
