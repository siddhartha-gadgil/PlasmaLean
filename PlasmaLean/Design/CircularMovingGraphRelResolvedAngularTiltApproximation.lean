/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltBounds
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTruncation

/-! # A polynomial inverse to tilted streaming, uniform on speed intervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

/-- Velocity-dependent polynomial corrections can simultaneously attain
arbitrarily small streaming residuals on the whole momentum ball and a
fixed derivative envelope on a smaller ball. In particular the smaller
envelope can be chosen before the larger speed cutoff or the accuracy. -/
theorem approximable : Approximable := by
  obtain ⟨y,c⟩ := exists_chain
  intro r hr
  obtain ⟨M,u,m⟩ := c.speed_decay hr
  refine ⟨M,u,?_⟩
  intro R hR
  obtain ⟨N,v,g⟩ := c.speed_decay hR
  refine ⟨N,v,?_⟩
  intro ε p
  obtain ⟨n,a,b⟩ := (c.residuals hR p).exists
  refine ⟨partialSum y 1 0 n,c.smooth 1 0 n,a,?_,?_⟩
  · intro x hx t ht z hz
    rw [(c.partial_time _ _ _ _ _ _).deriv]
    exact b x hx t ht z hz
  intro x hx t ht z hz
  by_cases l : x ≤ r
  · rw [ite_eq_left l]
    exact m n x ⟨hx.1,l⟩ t ht z hz
  rw [ite_eq_right l]
  exact g n x hx t ht z hz

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
