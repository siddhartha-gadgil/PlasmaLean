/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureSystem

/-! # Sharp and positive-width current readings on the same reindexed meter -/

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

open Rel.Transfer.Sensors (shift)
namespace Apertures

variable {F D width η γ B : ℝ} {hi : Collision.A+7000 ≤ F}
    {α : Fin 6 → ℝ} {d : 0 ≤ par.A+10*N}
    {m : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L (Sensors.radial _ d F hi)
      (fun i v => α i/v^3) w.W C Λ tol}
    {hd : Collision.A+7000 ≤ D} {J : ℕ}
    (q : Stability.Peak.Tail m.run B J)
    (src : Mild.Source (charges (chargeUnit ε)) 10 (par.loss+shift par) par.A N Q
      (combined par ((Sensors.radial _ d D hd).theta w.a.p)
        ((Sensors.radial _ d D hd).gain w.a.p par)))
    (fl : L ≤ F) (wide : physical (chargeUnit ε) P₀ Q B ≤ D)
    (hw : ∀ n, (m.run.run n).w = (m.run.run 0).w)
    (supp : Aperture.Supported 10 (physical (chargeUnit ε) P₀ Q B) m.cells)

theorem resolved (h : AllReadings m width η γ) :
    AllReadings (meter q src fl wide hw supp) width η γ := by
  obtain ⟨⟨a,b,c⟩,⟨I,k,i,j,l,u⟩,slab⟩ := h
  refine ⟨⟨⟨a.spatial,a.current,a.time,a.balance,a.displacement,a.variation⟩,?_,?_⟩,
    ⟨I,k,i,?_,l,u⟩,slab⟩
  · intro z hz
    obtain ⟨r,p⟩ := b z hz
    exact ⟨⟨r.small,r.signed,r.balance,r.variation,r.baseline⟩,p⟩
  · intro z hz
    obtain ⟨r,p,v⟩ := c z hz
    exact ⟨r,⟨p.initial,p.flux,p.transfer⟩,⟨v.weighted,v.mean,v.relaxation⟩⟩
  intro z hz
  obtain ⟨r,t⟩ := j z hz
  exact ⟨⟨r.integrable,r.primitive,r.derivative,r.bound,r.throughput⟩,t⟩

theorem current (h : RateReadings m width η γ B) :
    RateReadings (meter q src fl wide hw supp) width η γ B := by
  obtain ⟨work,h,all,off,point⟩ := h
  refine ⟨q.works src fl wide hw m.traces supp work,h,resolved q src fl wide hw supp all,off,?_⟩
  intro active
  obtain ⟨c,p⟩ := point active
  exact ⟨⟨c.joint,c.limit,c.agrees⟩,p⟩

end Apertures

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
