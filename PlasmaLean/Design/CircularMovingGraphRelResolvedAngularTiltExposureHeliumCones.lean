/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumCaps
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumInCone
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumActive

/-! # Angular cones on the warm side of every sufficiently thin outer layer -/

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

open Rel.Transfer Rel.Kernel.Local.Reaction

open Velocity LaunchStress
variable {κ : ℝ}

theorem cones (u : Traces v) (j : 0 < κ) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) r₀, ∀ E : Space, Cap u κ E →
    ∃ p ∈ frontier (outsideRegion v),
      (∃ z ∈ closure (ball p r), ball z r ⊆ outsideRegion v \ inside v) ∧
      ∀ z ∈ ball p r,
        let V := sheetCurrent r (sheets v) u.weight z
        V ≠ 0 ∧ κ*‖V‖ ≤ |⟪V,E⟫| := by
  have n : frontier (outsideRegion v) ⊆ (closure (inside v))ᶜ := by
    intro x hx e
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (v.v.dom.oo.mem_nhds (v.v.nested e)))
  obtain ⟨δ,hδ,gδ⟩ := (v.v.dom.co.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_cthickening_subset_open isClosed_closure.isOpen_compl n
  obtain ⟨R,b⟩ := u.last.rolling
  refine ⟨min R (min κ δ/2),lt_min b.positive (half_pos (lt_min j hδ)),?_⟩
  rintro r ⟨a,d⟩ E ⟨p,h,σ,o,m₀⟩
  obtain ⟨m,i,w,_⟩ := b.normal p h
  obtain ⟨q,s⟩ := le_min_iff.mp d
  have small (z : Space) (g : dist z p ≤ r) : ball z r ⊆ ball p (min κ δ) :=
    ball_subset_ball' (by linarith)
  refine ⟨p,h,?_,?_⟩
  · let z := p - r • m
    have e : dist z p = r := by
      rw [dist_eq_norm,show z-p = -(r • m) by unfold z; abel,norm_neg,norm_smul,
        Real.norm_of_nonneg a.le,i,mul_one]
    have g : ball z r ⊆ ball (p-R • m) R := by
      apply ball_subset_ball'
      rw [dist_eq_norm,show z-(p-R • m) = (R-r) • m by rw [sub_smul]; unfold z; abel,
        norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr q),i]
      linarith
    refine ⟨z,by rw [closure_ball _ a.ne']; exact mem_closedBall.mpr e.le,?_⟩
    refine fun y l => ⟨w (g l),fun c => gδ ?_ (subset_closure c)⟩
    exact mem_cthickening_of_dist_le _ _ _ _ h
      ((mem_ball.mp (small z e.le l)).le.trans (min_le_right ..))
  intro z y V
  have t (a : Space) (l : a ∈ ball z r) := m₀ a
    (ball_subset_ball (min_le_left κ δ) (small z (mem_ball.mp y).le l))
  have f := Tritium.sheet_positive (E:=σ • E) u a (x:=z)
    (fun y i => lt_of_le_of_lt (mul_nonneg j.le (norm_nonneg _)) (t y i.1))
    h (mem_ball_comm.mp y)
  change 0 < ⟪σ • E,V⟫ at f
  refine ⟨fun v => by rw [v,inner_zero_right] at f; exact lt_irrefl _ f,?_⟩
  apply le_trans (in_cone u a j t)
  rw [real_inner_smul_left,real_inner_comm E]
  apply (le_abs_self _).trans
  rw [abs_mul,o,one_mul]

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
