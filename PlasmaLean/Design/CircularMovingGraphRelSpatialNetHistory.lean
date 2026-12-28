/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetUniform

/-! # Observed inventory and thermal balances with prescribed tolerances -/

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

theorem Signed.between_le {D : Set Space} {J : ℝ → Space → Space} {δ : ℝ}
    (h : Signed D J δ) {p : PulseRate 10} (tr : Trace D J p)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : |between p a b| ≤ δ := by
  have k := intervalIntegral.integral_add_adjacent_intervals
    (p.intervalIntegrable_prefix ha).symm (p.intervalIntegrable_prefix hb)
  rw [intervalIntegral.integral_symm] at k
  rw [between,PulseRate.total,PulseRate.total,sub_eq_neg_add,k]
  exact h.bound p tr _ ha _ hb

/-- Particle tolerance is a fraction of the initial population of the
same species. Thermal tolerance is joules per initial electron. The heat
balance tracks laboratory kinetic energy and includes the measured work.
These estimates control signed export on every interval. -/
structure Report (D : Set Space) (s : Signals) (h : PulseHistory 10) (u frac joules : ℝ) :
    Prop where
  positive : ∀ i, 0 < ((h.volume u).species i).inventory 0
  particles : ∀ i, ∀ a ∈ I, ∀ b ∈ I,
    let v := (h.volume u).species i
    |between (pair 1 1 v.neoParticles v.otherParticles) a b| ≤ frac * v.inventory 0
  inventory : ∀ i, ∀ a ∈ I, ∀ b ∈ I,
    let v := (h.volume u).species i
    |v.inventory a - consumed i (between (PulseEvents.count h u) a b) - v.inventory b| ≤
      frac * v.inventory 0
  heat : ∃ p w k : PulseRate 10,
    Trace D s.flux p ∧
    (∀ t ∈ I, w.rate t = Cuts.mass D s.work t) ∧
    (∀ t ∈ I, k.rate t = Cuts.mass D s.sink t) ∧
    ∀ a ∈ I, ∀ b ∈ I,
      between p a b = Cuts.mass D s.lab a + between (h.volume u).alphaDep a b -
        between (h.volume u).radiation a b - between k a b + between w a b - Cuts.mass D s.lab b ∧
      |between p a b| ≤ joules * ((h.volume u).species .electron).inventory 0

variable {D : Set Space} {s : Signals} {h : PulseHistory 10} {u frac joules : ℝ}

theorem report {g : Geometry} (m : Meter D s (h.volume u))
    (j : ∀ i, ParticleFlow g D s h u i) (q : ThermalFlow g D s (h.volume u) u)
    (pf : 0 ≤ frac)
    (pn : 0 < Cuts.mass D (s.count .electron) 0)
    (d : Cuts.mass D (s.count .deuterium) 0 = Cuts.mass D (s.count .electron) 0 / 2)
    (t : Cuts.mass D (s.count .tritium) 0 = Cuts.mass D (s.count .electron) 0 / 2)
    (e : Export D s (frac/2 * Cuts.mass D (s.count .electron) 0)
      (joules * Cuts.mass D (s.count .electron) 0)) :
    Report D s h u frac joules := by
  have z : (0:ℝ) ∈ I := by norm_num [I]
  have hm (i : PulseSpecies) :
      Cuts.mass D (s.count .electron) 0 / 2 ≤ ((h.volume u).species i).inventory 0 := by
    rw [m.count _ z]
    cases i
    · exact d.ge
    · exact t.ge
    exact half_le_self pn.le
  have bound (i : PulseSpecies) : Signed D (s.current i)
      (frac * ((h.volume u).species i).inventory 0) := by
    apply (e.species i).mono
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hm i) pf
  refine ⟨fun i => (half_pos pn).trans_le (hm i),?_,?_,?_⟩
  · exact fun i _ ha _ hb => (bound i).between_le (m.outward i) ha hb
  · intro i a ha b hb
    obtain ⟨p,r,k⟩ := j i
    have e := (k a ha b hb).1
    dsimp only
    rw [m.count _ ha,m.count _ hb,← e]
    exact (bound i).between_le r ha hb
  obtain ⟨p,w,k,f,tr,work,sink,lab,heat⟩ := q
  refine ⟨p,w,k,tr,work,sink,?_⟩
  intro a ha b hb
  constructor
  · have eq := (heat a ha b hb).1
    rw [lab a ha,lab b hb] at eq
    linarith only [eq]
  rw [m.count _ z]
  exact e.energy.between_le tr ha hb

end Net

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
