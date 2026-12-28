/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetSource

/-! # A common bound on signed thermal exports for arbitrary cuts -/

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

namespace Net

/-- Each channel has a sharp trace. Every such trace gives the bound
for all observation intervals, including both signs of transport. -/
structure Signed (D : Set Space) (J : ℝ → Space → Space) (budget : ℝ) : Prop where
  trace : ∃ p : PulseRate 10, Trace D J p
  bound : ∀ p : PulseRate 10, Trace D J p → ∀ a ∈ I, ∀ b ∈ I,
    |∫ t in a..b, p.rate t| ≤ budget

/-- SI units for the four separate bounds. The first budget is a count
for each of D, T and electrons. The second is in joules for the laboratory
energy of these three populations together with the thermal helium. -/
structure Export (D : Set Space) (s : Signals) (particles joules : ℝ) : Prop where
  species : ∀ i, Signed D (s.current i) particles
  energy : Signed D s.flux joules

/-- Common numerical ceiling for the particle number density in m⁻³
and the magnitude of its source in m⁻³ s⁻¹. -/
def particleCeiling (C : ℝ) := max 0 (max C (C / ‖Fusion.fusionEnergy‖))

/-- Common numerical ceiling for energy density in J m⁻³ and the
magnitude of its source in W m⁻³. -/
def energyCeiling (P : Parameters) (C E : ℝ) (b : Fin 4 → ℝ) :=
  max 0 (max (∑ i, b i * C) (powerCap P C E))

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {B bad D : Set Space} {M E : ℝ} {b : Fin 4 → ℝ}

/-- The absolute value of the net export is bounded by a constant times
the square of the length. The cut itself has no prescribed area bound. -/
theorem absolute (pl : 0 < Λ)
    (mw : MeasurableSet (Dilation.back (SI.light*Λ) ⁻¹' W))
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M (SI.light*Λ) bad)
    (e : ∀ t ∈ I, ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W),
      ‖r.system.E t z‖ ≤ E)
    (k : ∀ i, 0 ≤ b i ∧ ∀ p ∈ closedBall (0:Space) L, ‖SI.kinetic i p‖ ≤ b i)
    (reg : Regular D) (sub : D ⊆ Dilation.back (SI.light*Λ) ⁻¹' W) :
    Export D r.input.state.signals
      (12 * (M * (SI.light*Λ)^2 * particleCeiling C))
      (12 * (M * (SI.light*Λ)^2 * energyCeiling P C E b)) := by
  obtain ⟨_,l,n⟩ := r.system.balances r.input.powers mw r.valid.reactions.toMoments
  constructor
  · intro i
    constructor
    · obtain ⟨j,h,_⟩ := (n i).rate reg sub
      exact ⟨j,h⟩
    intro j tr
    refine transport pl mw w (n i) ?_ ?_ (show 0 ≤ particleCeiling C from le_max_left 0 _)
      (fun _ ht => off_species r i ht) sub tr
    · exact fun t _ => ae_of_all _ fun z =>
        (count r (position i) t z).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact fun _ ht => ae_of_all _ fun z =>
      (consumption r i ht z).trans ((le_max_right _ _).trans (le_max_right _ _))
  constructor
  · obtain ⟨j,h,_⟩ := l.rate reg sub
    exact ⟨j,h⟩
  intro j tr
  refine transport pl mw w l ?_ ?_ (show 0 ≤ energyCeiling P C E b from le_max_left 0 _)
    (fun _ ht => off_energy r ht) sub tr
  · exact fun t _ => ae_of_all _ fun z =>
      (laboratory r k t z).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact fun t ht => (e t ht).mono fun z hz =>
    (heating r pl ht z hz).trans ((le_max_right _ _).trans (le_max_right _ _))

end Net

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
