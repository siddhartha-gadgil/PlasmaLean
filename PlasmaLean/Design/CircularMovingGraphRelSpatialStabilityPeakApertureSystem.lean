/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureComplete

/-! # Preserving the SI meter on the reindexed pulse -/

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

/-- Keep the same calibrated physical system, representative cells and
measurement family, down to the fields at every time. -/
def meter : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L (Sensors.radial _ d D hd)
    (fun i v => α i/v^3) w.W C Λ tol where
  run := q.complete src fl wide hw m.traces supp
  cells := m.cells
  traces := by
    change Every.Traces _ _ _ _ _ _ _ _ _ m.run.g
      (q.run src fl wide 0).w (q.run src fl wide 0).u₀ _ m.run.J m.cells
    obtain ⟨a,b⟩ := q.initial src fl wide hw
    rw [a,b]
    exact m.traces
  clear := m.clear
  system := m.system
  certified := by
    refine ⟨m.certified.thermal,m.certified.rate_eq,?_⟩
    intro t ht
    have e := (q.initial src fl wide hw).2
    filter_upwards [m.certified.fields t ht] with x a i
    specialize a i
    rw [← e] at a
    exact a
  valid := m.valid

theorem initial :
    let m' := meter q src fl wide hw supp
    (m'.run.run 0).w = (m.run.run 0).w ∧ (m'.run.run 0).u₀ = (m.run.run 0).u₀ :=
  q.initial src fl wide hw

end Apertures

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
