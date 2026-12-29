/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureCurrent

/-! # Preserving all launch guards and all surveyed histories -/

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

theorem guard {S : Set Space} {l u θ : ℝ} (j : Stability.Survey w.v w.W S l u Λ) :
    Stability.Guard j θ (meter q src fl wide hw supp).run ↔ Stability.Guard j θ m.run := by
  constructor
  · intro h x hx n
    have k := h x hx 0
    have b := (common_data ((meter q src fl wide hw supp).run.run 0).nominal
      (m.run.run n).nominal).1
    have p := (initial q src fl wide hw supp).1.trans (hw n).symm
    rwa [b,p] at k
  intro h x hx n
  exact h x hx (m.run.z (n+J))

theorem log {S : Set Space} {l u θ : ℝ}
    (h : Stability.SurveyLog m S l u θ w.sharp) :
    Stability.SurveyLog (meter q src fl wide hw supp) S l u θ w.sharp := by
  intro z p safe
  obtain ⟨history,logged,b,pass⟩ := h z p safe
  have e := guard (θ:=θ) q src fl wide hw supp z
  exact ⟨history,logged,⟨b.powers,b.reserve,fun r hr k =>
    b.cuts r hr (k.imp_right e.mp),fun k => b.transport (e.mp k)⟩,pass⟩

end Apertures

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
