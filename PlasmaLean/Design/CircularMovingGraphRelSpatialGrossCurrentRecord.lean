/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentMatch

/-! # Path currents for all SI channels of the measured pulse -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


/-- The same theorem applies to each population, each kinetic-energy
density, the three species on the pulse record and the full laboratory
heat ledger. A measure may depend on the chosen channel. -/
structure Represented (P : Set Space → (ℝ → Space → ℝ) → (ℝ → Space → ℝ) →
    (ℝ → Space → Space) → Prop) (D : Set Space) (y : SI.System W) (g : Signals) : Prop where
  species : ∀ i, P D (y.u i).number (y.source i) (y.flux i)
  thermal : ∀ i, P D ((y.u i).moment (SI.kinetic i)) (y.born i + y.work i) (y.energyFlux i)
  particles : ∀ i, P D (g.count i) (g.consumption i) (g.current i)
  energy : P D g.lab g.heating g.flux

end Gross.Current

namespace Device
open Gross.Clock Gross.Cone Gross.Current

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

theorem Record.represent (rec : d.Record p o draw E₀ B₀ Z F r)
    {Q : Set Space → (ℝ → Space → ℝ) → (ℝ → Space → ℝ) → (ℝ → Space → Space) → Prop}
    (make : ∀ {D W A M ρ S J}, Evolution D W A M ρ S J → Q D ρ S J) :
    Represented Q p.E r.system r.input.state.signals := by
  have ne := rec.admitted.energy.1
  have mw := d.wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  obtain ⟨M,k,h⟩ := r.system.balances r.input.powers mw r.valid.reactions.toMoments
  constructor
  · intro i
    obtain ⟨N,g⟩ := r.system.particles i
    exact make ⟨ne,rec.window (J:=r.system.flux i)
      (fun _ ht => (Net.off r ht).mono fun _ e j => (e j i).1),
      Channel.mk g (fun t _ => ae_of_all _ (number_speed r.system i t))⟩
  · intro i
    obtain ⟨N,g⟩ := r.system.energy i
    exact make ⟨ne,rec.window (J:=r.system.energyFlux i)
      (fun _ ht => (Net.off r ht).mono fun _ e j => (e j i).2),
      Channel.mk g (fun t _ => ae_of_all _ (energy_speed r.system i t))⟩
  · intro i
    exact make ⟨ne,rec.window (fun _ ht => Net.off_species r i ht),
      Channel.mk (h i) (fun t _ => ae_of_all _ (number_speed r.system (position i) t))⟩
  exact make ⟨ne,rec.window (fun _ ht => Net.off_energy r ht),
    Channel.mk k (fun t _ => ae_of_all _ (lab_speed r.system t))⟩

theorem Record.current_paths (rec : d.Record p o draw E₀ B₀ Z F r) :
    Represented RealizedCurrent p.E r.system r.input.state.signals :=
  rec.represent Evolution.realize

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
