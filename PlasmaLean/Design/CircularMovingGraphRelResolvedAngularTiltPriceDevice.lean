/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceTransport

/-! # A complete physical device whose outer current spans three dimensions -/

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

open MeteredRun
theorem active_device (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, CompleteWall d.a pulsePermeability b d.v d.H ∧ SharpSpan d := by
  obtain ⟨a,ha⟩ := sharp_exists
  have zones : ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
      Homogeneous x ∧ Homogeneous y := by
    intro c hc
    obtain ⟨x⟩ := a.zone hc (show (1:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
    obtain ⟨y⟩ := a.zone hc (show (0.9:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
    exact ⟨x,y,⟨x.performance,x.vlasov⟩,y.performance,y.vlasov⟩
  obtain base := Signal.active_canonical a ha τ b pt pb
  obtain ⟨l,P,u₁,u₂,K,_,_,_,cp,_,_,_,_,_,_,n,m,loops,sizes⟩ := base
  obtain ⟨ρ,amps,h⟩ := sizes.exists
  dsimp only at h
  obtain ⟨pr,_,_,j,A,B,D,F,v,_,_,_,_,_,_,_,_,_,inner,outer,_,_,pair,_,vac,_,fam,op,ac⟩ := h
  obtain ⟨R,z,S,w,f,g,k,h₁,h₂,sub,land,st,ins,curr,e₀,e₁,e₂,pe,e,fst,u,co,co',_⟩ := pair
  let mk : Marked u₁ u₂ _ _ := ⟨R,z,S,w,f,g,k,h₁,h₂,sub,land,st,ins,curr⟩
  obtain ⟨core,i,o,U,V,T,W,Ψ,C,wall,β,_,var,tr⟩ := op
  exact ⟨⟨a,ha,zones,K,cp,n,m,ρ,amps,pr,loops,_,rfl,core.2.2.1,l,j,A,B,D,F,v,
    core.2.2.2.2.1,fam,inner,outer,P,u₁,u₂,mk,co.connected.nonempty,
    ⟨e₀,e₁,e₂,pe,e,fst,u,co,co'⟩,vac,i,o,U,V,T,W,Ψ,C,wall,β,var,tr⟩,core,active_span _ ac⟩


end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
