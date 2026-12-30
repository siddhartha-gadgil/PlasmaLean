/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceDirection

/-! # Every open patch of the sharp sheet has positive area -/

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


namespace Sensor
variable {O : Set Space} {a : Surface O} {f : Space → ℝ} {p n z : Space}
    {R r : ℝ}

theorem positive_frontier (o : Rolling O R) (q : p ∈ frontier O)
    (h : 0 < r) (m : r ≤ R) : 0 < fraction r O p := by
  apply (Mollifier.support o h m).mp
  rw [mem_thickening_iff_infDist_lt o.nonempty,
    infDist_zero_of_mem_closure (frontier_subset_closure q)]
  exact h

theorem zero_ray (o : Rolling O R) (n₁ : ‖n‖ = 1) (e : ball (p + R • n) R ⊆ Oᶜ)
    (h : 0 < r) (m : r ≤ R) :
    fraction r O (p + r • n) = 0 :=
  Mollifier.outside o h fun i => (ray_distance o n₁ e m).not_gt
    ((mem_thickening_iff_infDist_lt o.nonempty).mp i)

/-- The surface area measure has full support on the frontier. We
deduce this from Gauss and the two-sided ball condition, with no
choice of an angular cell for the point. -/
theorem area_patch (l : Level a f) (q : p ∈ frontier O)
    {V : Set Space} (v : V ∈ 𝓝 p) : ∃ᵐ y ∂areaMeasure a, y ∈ V := by
  intro b
  obtain ⟨u,i,s⟩ := Metric.mem_nhds_iff.mp v
  obtain ⟨R,o⟩ := l.rolling
  obtain ⟨n,n₁,_,e⟩ := o.normal p q
  let r := min R (u/3)
  have h : 0 < r := lt_min o.positive (by positivity)
  have m : r ≤ R := min_le_left _ _
  have j : 3*r ≤ u := by linarith [show r ≤ u/3 from min_le_right _ _]
  have d : EqOn (fderiv ℝ (fraction r O)) 0 (ball p (2*r)) := by
    intro z t
    have a₀ : gradient (fraction r O) z = 0 := by
      rw [gradient_fraction l h z,sheetCurrent]
      apply integral_eq_zero_of_ae
      filter_upwards [b] with y w
      have g : r ≤ ‖z-y‖ := by
        rw [← dist_eq_norm,dist_comm]
        apply le_of_not_gt
        intro d
        exact w (s (mem_ball.mpr (by linarith [mem_ball.mp t,dist_triangle y z p])))
      rw [Mollifier.zero h g,zero_smul]
      rfl
    ext1 b
    rw [← inner_gradient_left,a₀,inner_zero_left]
    rfl
  have v' : p + r • n ∈ ball p (2*r) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg h.le,n₁]
    linarith
  have y := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p (2*r)).isPreconnected
    ((smooth_fraction o.bounded h).differentiable (by simp)).differentiableOn d
    (mem_ball_self (by positivity)) v'
  exact (positive_frontier o q h m).ne' (y.trans (zero_ray o n₁ e h m))

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
