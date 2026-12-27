/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschChannel
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smooth compact radial kernel for the accepted reaction channel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set Fields MeasureTheory Filter Topology
open scoped ContDiff

variable {c u T : ℝ}

theorem rate_smooth (hc : c ∈ Icc 52000 52002)
    (hm : u ∈ Icc 2001 2005) : ContDiff ℝ ∞ (rate accept c u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro E
  by_cases he : E ∈ Icc (8:ℝ) 90
  · have d := (rate_band accept_gate hc hm he).1
    have px : 0 < E := by linarith [he.1]
    have pu : 0 < u := by linarith [hm.1]
    apply accept_smooth.contDiffAt.mul
    unfold raw numerator gamow speed
    apply ContDiffAt.div
    · fun_prop (disch := positivity)
    · unfold denominator
      fun_prop
    · positivity
  · have eq : rate accept c u =ᶠ[𝓝 E] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds he] with x hx
      exact rate_off accept_gate x (fun z => hx (Ioo_subset_Icc_self z))
    exact contDiffAt_const.congr_of_eventuallyEq eq

/-- Both hypotheses needed by the fourth-order radial contraction. -/
theorem rate_radial (hc : c ∈ Icc 52000 52002)
    (hm : u ∈ Icc 2001 2005) (ht : T ∈ Icc 15 15.01) :
    ContDiff ℝ 4 (fun x : Space => rate accept c u (energyAt T x)) ∧
    HasCompactSupport (fun x : Space => rate accept c u (energyAt T x)) := by
  constructor
  · exact ((rate_smooth hc hm).of_le (by simp)).comp
      (contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ)))
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 3)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! he
    apply hx
    apply rate_off accept_gate
    have h : 9 < ‖x‖^2 := by nlinarith
    intro hh
    unfold energyAt at hh
    nlinarith [ht.1,hh.2]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
