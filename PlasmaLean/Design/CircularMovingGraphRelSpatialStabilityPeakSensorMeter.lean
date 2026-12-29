/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorComplete

/-! # Transferring universal current estimates to arbitrary uncut meters -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Stability.Peak MeteredRun Flights GraphMetric.Dilation
variable {κ : ℝ≥0} {ρ A : ℝ}


open Pulse.Aperture

open CompleteRun
namespace Restoration

variable {F width η γ B : ℝ} {hi : Collision.A+7000 ≤ F}
    {α : Fin 6 → ℝ} {d : 0 ≤ par.A+10*N}
    {m : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s
      (fun i v => α i/v^3) w.W C Λ tol}
    (a : Restoration m.run d hi) (fl : L ≤ F)

/-- The same trajectory as a meter in the large-window problem. Its
measured system and its actual phase representatives do not change. -/
def meter : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L (Sensors.radial _ d F hi)
    (fun i v => α i/v^3) w.W C Λ tol where
  run := a.complete fl m.traces
  cells := m.cells
  traces := by
    change Every.Traces _ _ _ _ _ _ _ _ _ m.run.g
      (a.runs 0).w (a.runs 0).u₀ _ m.run.J m.cells
    rw [a.launch,a.field]
    exact m.traces
  clear := m.clear
  system := m.system
  certified := by
    refine ⟨m.certified.thermal,m.certified.rate_eq,?_⟩
    intro t ht
    filter_upwards [m.certified.fields t ht] with x h i
    specialize h i
    rw [← a.field] at h
    exact h
  valid := m.valid

theorem resolved (h : AllReadings (meter a fl) width η γ) :
    AllReadings m width η γ := by
  obtain ⟨⟨b,c,g⟩,⟨I,k,i,j,l,u⟩,slab⟩ := h
  refine ⟨⟨⟨b.spatial,b.current,b.time,b.balance,b.displacement,b.variation⟩,?_,?_⟩,
    ⟨I,k,i,?_,l,u⟩,slab⟩
  · intro z hz
    obtain ⟨r,p⟩ := c z hz
    exact ⟨⟨r.small,r.signed,r.balance,r.variation,r.baseline⟩,p⟩
  · intro z hz
    obtain ⟨r,p,v⟩ := g z hz
    exact ⟨r,⟨p.initial,p.flux,p.transfer⟩,⟨v.weighted,v.mean,v.relaxation⟩⟩
  intro z hz
  obtain ⟨r,t⟩ := j z hz
  exact ⟨⟨r.integrable,r.primitive,r.derivative,r.bound,r.throughput⟩,t⟩

theorem readings (h : RateReadings (meter a fl) width η γ B) : RateReadings m width η γ B := by
  obtain ⟨work,supp,all,off,point⟩ := h
  refine ⟨(a.work fl m.traces).mp work,supp,resolved a fl all,off,?_⟩
  intro active
  obtain ⟨c,p⟩ := point active
  exact ⟨⟨c.joint,c.limit,c.agrees⟩,p⟩

end Restoration

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
