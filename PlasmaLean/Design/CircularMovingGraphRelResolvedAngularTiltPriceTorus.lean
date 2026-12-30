/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceSpan

/-! # Tangent realization of the sharp outer current -/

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
open Forms

def chart (v : Device τ β) := torusMap v.v.S v.v.w

theorem face_chart (v : Device τ β) : (outerFace v).F = chart v := v.wall.last

theorem chart_diff (v : Device τ β) : Differentiable ℝ (chart v) :=
  v.v.dom.outer.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num)

theorem sheet_tangent (v : Device τ β) (q : Plane) :
    ∃ u, fderiv ℝ (chart v) q u = sheet v q := by
  refine Persist.tangent_of_normal_zero (v.v.dom.outer.immersion q) ((outerFace v).unit q) ?_ ?_
  · intro x
    exact v.wall.reg.tangent_perp v.o (K:=chart v) (congrFun v.wall.last) q ⟨x,rfl⟩
  rw [sheet]
  simp [PiLp.inner_apply,Fin.sum_univ_three,Fields.cross,crossProduct]
  ring

theorem sheet_gap (v : Device τ β) (q : Plane) :
    ⟪discontinuity v (chart v q),sheet v q⟫ = 0 := by
  rw [sheet,face_chart]
  simp [PiLp.inner_apply,Fin.sum_univ_three,Fields.cross,crossProduct]
  ring

theorem sheet_nonzero (v : Device τ β) (q : Plane) : sheet v q ≠ 0 := by
  let p := chart v q
  let Δ := discontinuity v p
  have j : Δ ≠ 0 := by
    obtain ⟨l,_,⟨Ω,f,i,m⟩,_,y⟩ := v.wall.pressure
    have e : exterior v p = v.l • v.F q := by
      have t := v.v.trace₄ q
      have g (z : ↥v.K) : jetValue v.j z = v.H z := by
        rw [m,jetValue_vacuum f i]
      rw [g] at t
      exact t
    have b : v.v.G p = v.l • v.D q := v.v.trace₃ q
    intro z
    have a := sub_eq_zero.mp (show exterior v p - v.v.G p = 0 from z)
    rw [e,b] at a
    have h := y q
    rw [smul_right_injective Space l.ne' a,sub_self] at h
    have k : 0 < pulsePermeability := by norm_num [pulsePermeability,pressureUnit,Fusion.keV]
    exact (ne_of_lt (by positivity : (0:ℝ) < 2*(pulsePermeability*(461426.870592-0)/v.l^2))) h
  let n := -(outerFace v).n q
  have un : ‖n‖ = 1 := by rw [show n = _ from rfl,norm_neg,(outerFace v).unit]
  have orth : ⟪Δ,n⟫ = 0 := by
    obtain ⟨_,_,_,a,b⟩ := PlanarCap.tangential v.wall q
    rw [v.wall.last] at a b
    change ⟪(v.H + v.v.correction.Y) (torusMap v.v.S v.v.w q) - v.v.G (torusMap v.v.S v.v.w q),
      -movedNormal v.Ψ v.o q⟫ = 0
    rw [inner_neg_right,inner_sub_left,a,b,sub_zero,neg_zero]
  have post : 0 < ⟪sheet v q,sheet v q⟫ := by
    rw [sheet,face_chart]
    change 0 < ⟪Fields.cross n Δ,Fields.cross n Δ⟫
    rw [cross_dot,orth,zero_mul,sub_zero]
    exact mul_pos (real_inner_self_pos.mpr (norm_ne_zero_iff.mp (by rw [un]; norm_num)))
      (real_inner_self_pos.mpr j)
  exact real_inner_self_pos.mp post

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
