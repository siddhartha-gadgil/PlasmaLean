/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPricePhysical

/-! # Observable physical sheet on one fixed device with transport -/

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
open Real Forms Contract

open Collar

theorem probe_scale (X Y : Space) (l : ℝ) :
    Collar.probe (l • X) (l • Y) = l^3 • Collar.probe X Y := by
  rw [Collar.probe,Collar.probe,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_left,real_inner_smul_right]
  module

theorem active_span (v : Device τ β) (a : Active v.D v.F) : SharpSpan v := by
  intro e i
  obtain ⟨q,b⟩ := a e i
  let n := -(outerFace v).n q
  have un : ‖n‖ = 1 := by rw [show n = _ from rfl,norm_neg,(outerFace v).unit]
  have x : v.v.G (chart v q) = v.l • v.D q := v.v.trace₃ q
  obtain ⟨l,_,⟨Ω,f,p,m⟩,_⟩ := v.wall.pressure
  have y : exterior v (chart v q) = v.l • v.F q := by
    have t := v.v.trace₄ q
    have g (z : ↥v.K) : jetValue v.j z = v.H z := by
      rw [m,jetValue_vacuum f p]
    rw [g] at t
    exact t
  obtain ⟨_,_,_,j,k⟩ := PlanarCap.tangential v.wall q
  rw [v.wall.last] at j k
  have t : ⟪v.v.G (chart v q),n⟫ = 0 := by rw [inner_neg_right]; exact neg_eq_zero.mpr j
  have s : ⟪exterior v (chart v q),n⟫ = 0 := by rw [inner_neg_right]; exact neg_eq_zero.mpr k
  have g := probe_normal un t s
  change Collar.probe _ _ = ⟪exterior v (chart v q),Fields.cross n (discontinuity v (chart v q))⟫ •
    Fields.cross n (discontinuity v (chart v q)) at g
  have eq : Fields.cross n (discontinuity v (chart v q)) = sheet v q := by
    rw [sheet,face_chart]
  rw [eq,x,y,probe_scale] at g
  refine ⟨q,fun r => ?_⟩
  have i := congrArg (fun z => ⟪e,z⟫) g
  simp only [real_inner_smul_right,r,mul_zero] at i
  exact mul_ne_zero (pow_ne_zero 3 l.ne') b i

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
