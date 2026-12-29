/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureReindex

/-! # Full pulse witnesses with the sensor chosen at the physical radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)


open Conduction Conduction.PlanarResponse.Opening

open Stability.Peak


/-- The original witness statement is preserved, including its launch
class and tolerances. No upper bound on scattering or relation between
the new sensor and the solver's stopping threshold is needed. -/
theorem RateWitnesses.aperture {d : Device τ b} {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {θ width ξ γ Λ minD e b' z f η σ X A : ℝ} {α : Fin 6 → ℝ}
    {P : Parameters} {P₀ R N Q L F₁ D : ℝ} {dc : 0 ≤ P.A+10*N}
    {hi : Collision.A+7000 ≤ F₁} {hd : Collision.A+7000 ≤ D}
    (h : d.RateWitnesses x y ε θ width ξ γ α P P₀ R N Q L
      (Sensors.radial _ dc F₁ hi) Λ minD e b' z f η σ X A)
    (pre : Preset x y P P₀ N Q) (fl : L ≤ F₁) (wide : A ≤ D) :
    d.RateWitnesses x y ε θ width ξ γ α P P₀ R N Q L
      (Sensors.radial _ dc D hd) Λ minD e b' z f η σ X A := by
  obtain ⟨pl,gt,C,B,i,j,E₀,B₀,Z,F,hc,hq,ql,rfl,a,b,z,f,p,marks,B',lo,hi,q,w,u₀,
    init,unchanged,changed,run⟩ := h
  refine ⟨pl,gt,C,B,i,j,E₀,B₀,Z,F,hc,hq,ql,rfl,a,b,z,f,p,marks,B',lo,hi,q,w,u₀,
    init,unchanged,changed,?_⟩
  intro amp w' lim data
  obtain ⟨r,l,read,mark,log,release,gain⟩ := run lim data
  obtain ⟨J,change⟩ := read.reindex pre fl (fun n => (l n).trans (l 0).symm) mark log
  obtain ⟨v,read',mark',log',cells,_,_,_,_,_,_,same⟩ := change D wide hd
  refine ⟨v,fun n => ?_,read',mark',log',?_,?_⟩
  · exact (same n).2.2.2.2.2.1.trans (l _)
  · rwa [cells]
  · rwa [cells]

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
