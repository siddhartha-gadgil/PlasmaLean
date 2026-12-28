/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockLaw

/-! # Spatial path laws for the recorded pulse -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


/-- These laws are separate for each scalar stock. In the energy laws
one unit of mass means a joule of laboratory kinetic energy. -/
structure Histories (D : Set Space) (y : SI.System W) (g : Signals) : Prop where
  species : ∀ i, Realized D (y.u i).number (y.source i)
  thermal : ∀ i, Realized D ((y.u i).moment (SI.kinetic i)) (y.born i + y.work i)
  particles : ∀ i, Realized D (g.count i) (g.consumption i)
  energy : Realized D g.lab g.heating

theorem Recorded.histories {y : SI.System W} {g : Signals} (h : Recorded D y g) :
    Histories D y g :=
  ⟨fun i => (h.species i).realize,fun i => (h.thermal i).realize,
    fun i => (h.particles i).realize,h.energy.realize⟩

end Gross.Clock

namespace Device
open Gross.Clock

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

/-- For every measured pulse, each count or laboratory kinetic-energy
stock admits a single spatial path law for all times and all cuts.
Work and reaction terms enter through the positive and negative parts
of the appropriate signed net supply. -/
theorem Record.histories (rec : d.Record p o draw E₀ B₀ Z F r) :
    Histories p.E r.system r.input.state.signals :=
  rec.admitted.histories

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
