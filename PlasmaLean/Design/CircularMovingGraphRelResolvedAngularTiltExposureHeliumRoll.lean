/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumActive

/-! # A tangent ball and a uniform sign on the outer sheet -/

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

theorem roll (u : Traces v) :
    ∃ p ∈ frontier (outsideRegion v), ∃ r₀ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) r₀,
      (∃ z ∈ closure (ball p r), ball z r ⊆ outsideRegion v \ inside v) ∧
      ∀ z ∈ ball p r, sheetCurrent r (sheets v) u.weight z ≠ 0 := by
  obtain ⟨p,n,t⟩ := Tritium.radial_point v
  have h := t.atEdge
  have l : p ∉ closure (inside v) :=
    fun b => (show p ∉ outsideRegion v by rw [v.v.dom.oo.frontier_eq] at h; exact h.2)
      (v.v.nested b)
  have c : ContinuousAt (fun y => ⟪u.weight p,u.weight y⟫) p :=
    continuousAt_const.inner (Sensor.weight_continuous u h)
  have f : 0 < ⟪u.weight p,u.weight p⟫ :=
    real_inner_self_pos.mpr (t.tangent u).2
  obtain ⟨δ,j,k⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (c.preimage_mem_nhds (lt_mem_nhds f)) (isClosed_closure.isOpen_compl.mem_nhds l))
  obtain ⟨R,b⟩ := u.last.rolling
  obtain ⟨m,i,w,_⟩ := b.normal p h
  refine ⟨p,h,min R (δ/2),lt_min b.positive (by positivity),?_⟩
  rintro r ⟨a,d⟩
  obtain ⟨q,s⟩ := le_min_iff.mp d
  have small (z : Space) (g : dist z p ≤ r) : ball z r ⊆ ball p δ :=
    ball_subset_ball' (by linarith)
  constructor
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
    exact fun y b => ⟨w (g b),fun u => (k (small z e.le b)).2 (subset_closure u)⟩
  intro z y
  have m := Tritium.sheet_positive (E:=u.weight p) u a (x:=z)
    (fun _ e => (k (small z (mem_ball.mp y).le e.1)).1) h (mem_ball_comm.mp y)
  exact fun eq => by rw [eq,inner_zero_right] at m; exact lt_irrefl _ m

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
