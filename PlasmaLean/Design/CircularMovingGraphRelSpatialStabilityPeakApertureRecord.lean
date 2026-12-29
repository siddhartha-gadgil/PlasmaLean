/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureSurvey

/-! # Preserving the full measured record when a sensor is changed -/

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

open PhaseData

theorem protection (h : w.Protected m) : w.Protected (meter q src fl wide hw supp) :=
  ⟨h.undisturbed,h.positive,h.launch,h.clear,h.transform,h.balanced,h.unique⟩

theorem heat (h : w.Heat m) : w.Heat (meter q src fl wide hw supp) := by
  intro Δ p
  have i := h Δ p
  dsimp only at i
  rw [← (initial q src fl wide hw supp).2] at i
  exact i

variable {S : Set Space} {lo hi' E₀ B₀ Z F₀ : ℝ}
    {plan : PulsePlan X Y (core w.v.R w.v.z) (core w.v.S w.v.w) w.W S lo hi' C Λ}

/-- Reuse each history on the physically identical system. The domain
of this observation consists of exactly those meters with the original
physical cells and SI data if the original observation solves the run. -/
theorem record {draw : ℝ≥0}
    {o : Observation plan.U (Dilation.back (SI.light*Λ) ⁻¹' w.W) 10 ε
      (MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L (Sensors.radial _ d F hi)
        (fun i v => α i/v^3) w.W C Λ tol)}
    (h : w.Record plan o draw E₀ B₀ Z F₀ m) :
    let z := meter q src fl wide hw supp
    ∃ o' : Observation plan.U (Dilation.back (SI.light*Λ) ⁻¹' w.W) 10 ε
      (MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L (Sensors.radial _ d D hd)
        (fun i v => α i/v^3) w.W C Λ tol),
      w.Record plan o' draw E₀ B₀ Z F₀ z ∧ o'.history z = o.history m := by
  intro z
  let o' : Observation plan.U (Dilation.back (SI.light*Λ) ⁻¹' w.W) 10 ε
      (MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L (Sensors.radial _ d D hd)
        (fun i v => α i/v^3) w.W C Λ tol) :=
    ⟨fun y => o.solves m ∧ y.cells = m.cells ∧ y.system = m.system,
      fun _ => o.history m,fun _ => o.charge m,fun _ => o.field m,
      fun _ i => o.law m i.1,fun _ i => o.readout m i.1⟩
  have sol : o'.solves z := ⟨h.solved,rfl,rfl⟩
  have r := h.readings
  have a := h.energy
  obtain ⟨e,f⟩ := initial q src fl wide hw supp
  rw [← e,← f] at a
  exact ⟨o',⟨protection q src fl wide hw supp h.protected_core,sol,h.charge,h.field,
    ⟨r.passed,r.margins,r.events,r.fuel,r.physical⟩,
    o'.matches_history plan.labels.cuts (subset_closure.trans plan.labels.wall) sol,
    h.performance,h.budgets,h.wall,heat q src fl wide hw supp h.inventory,a,
    h.electromagnetic,h.pressure,h.force⟩,rfl⟩

theorem marked (h : w.Marked plan E₀ B₀ Z F₀ m) :
    w.Marked plan E₀ B₀ Z F₀ (meter q src fl wide hw supp) := by
  refine ⟨protection q src fl wide hw supp h.1,fun draw => ?_⟩
  obtain ⟨_,r⟩ := h.2 draw
  obtain ⟨o',r',_⟩ := record q src fl wide hw supp r
  exact ⟨o',r'⟩

end Apertures

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
