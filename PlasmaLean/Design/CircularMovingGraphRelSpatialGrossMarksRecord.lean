/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksLift

/-! # Conditional phase observations for all measured SI channels -/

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
open scoped ContDiff ENNReal

namespace Gross.Marks
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action
open Cuts.PhaseMoment

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {L : Cloud} {z : ℝ × Space}

/-- The species number and energy channels use their own conditional
capped momentum laws. In the laboratory ledger, a mark also selects
the species contributing the observed energy. -/
structure Recorded (D : Set Space) (y : SI.System W) (g : Signals) : Prop where
  species : ∀ i, Marked D (y.u i).number (y.source i) (y.flux i) (Marks.particles y i)
  thermal : ∀ i, Marked D ((y.u i).moment (SI.kinetic i)) (y.born i + y.work i)
    (y.energyFlux i) (Marks.thermal y i)
  counts : ∀ i, Marked D (g.count i) (g.consumption i) (g.current i)
    (Marks.particles y (position i))
  energy : Marked D g.lab g.heating g.flux (laboratory y)

end Gross.Marks

namespace Device
open Gross.Marks Gross.Current


variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}

theorem Record.phase_observations (rec : d.Record p o draw E₀ B₀ Z F r) :
    Gross.Marks.Recorded p.E r.system r.input.state.signals := by
  have k : Represented (fun D ρ S J => ∀ L : Cloud, Gross.Marks.Law ρ J L → Gross.Marks.Marked D ρ S J L)
      p.E r.system r.input.state.signals := rec.represent_density
        (fun e _ h => h.lift e)
  exact ⟨fun i => k.species i _ (particles_law _ _),fun i => k.thermal i _ (thermal_law _ _),
    fun i => k.particles i _ (particles_law r.system (position i)),
    k.energy _ (laboratory_law r.system)⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
