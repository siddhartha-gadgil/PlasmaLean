/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockQuiet

/-! # First exits for each observed particle and laboratory energy channel -/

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


/-- First-exit control on one cut for every recorded scalar channel.
The energy channels count parcels of joules and include signed work.
The bounds are for spatial paths, and also apply to every more
detailed history law which projects to such a law. -/
structure Protection (D : Set Space) (y : SI.System W) (g : Signals)
    (A : Set Space) (frac : ℝ) : Prop where
  species : ∀ i, Protected D (y.u i).number (y.source i) A frac
  thermal : ∀ i, Protected D ((y.u i).moment (SI.kinetic i)) (y.born i + y.work i) A frac
  particles : ∀ i, Protected D (g.count i) (g.consumption i) A frac
  energy : Protected D g.lab g.heating A frac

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

theorem Record.first_exits (rec : d.Record p o draw E₀ B₀ Z F r) {A : Set Space}
    (sub : A ⊆ quietCore d.v (SI.light*Λ)) (u : Gross.Thin A frac) :
    Protection p.E r.system r.input.state.signals A frac := by
  have e : A ⊆ p.E := by
    intro z hz
    exact p.buffer (self_subset_cthickening _ (d.v.nested (subset_closure (sub hz).1)))
  have pl := rec.protected_core.positive
  have h := rec.admitted
  have c (i) := (steady_count r pl i).mono sub
  have v (i) := (steady_kinetic r pl i).mono sub
  have l (i) := (steady_source r pl i).mono sub
  have a (i) := (steady_born r pl i).mono sub
  have j (i) := (steady_work r pl i).mono sub
  have t : r.system.Moments r.input.powers := r.valid.reactions.toMoments
  constructor
  · exact fun i => (h.species i).protected (c i) (l i) e u
  · exact fun i => (h.thermal i).protected (v i) ((a i).add (j i)) e u
  · intro i
    have q := l (position i)
    rw [t.particles] at q
    exact (h.particles i).protected (c (position i)) q e u
  have q := Gross.Clock.Uniform.sum a
  rw [t.energy] at q
  exact h.energy.protected (Gross.Clock.Uniform.sum v) (q.add (Gross.Clock.Uniform.sum j)) e u

/-- For either marked solid torus every starting time and every
measurable time cohort of births have the same fractional bound.
The statement quantifies over laws of one measured pulse, and
establishes their existence. -/
theorem Record.marked_exits (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.ExitSize frac Λ) :
    let D := SI.light*Λ
    Protection p.E r.system r.input.state.signals (Gross.region (core d.pair.R d.pair.z) D) frac ∧
    Protection p.E r.system r.input.state.signals (Gross.region (core d.pair.S d.pair.w) D) frac := by
  have big := subset_closure.trans rec.protected_core.clear.2.2
  have sub := (image_mono (subset_closure.trans d.markers.nested)).trans big
  exact ⟨rec.first_exits sub a.1,rec.first_exits big a.2⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
