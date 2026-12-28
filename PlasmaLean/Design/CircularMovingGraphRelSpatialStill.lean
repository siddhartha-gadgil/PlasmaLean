/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialSilent

/-! # The signed mass and energy balances in a protected plasma volume -/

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

namespace Cuts

/-- There is no net transport of thermal energy or reacting material
through the cut. Energy is still deposited, radiated and removed. -/
structure Still (D : Set Space) (s : Signals) (h : PulseHistory 10) (u : ℝ) : Prop where
  normal : ∀ t ∈ I, h.radialElectricField u t = 0
  particles : ∀ i, Silent (pair 1 1 ((h.volume u).species i).neoParticles
    ((h.volume u).species i).otherParticles)
  inventory : ∀ i, ∀ a ∈ I, ∀ b ∈ I,
    ((h.volume u).species i).inventory b =
      ((h.volume u).species i).inventory a - consumed i (between (PulseEvents.count h u) a b)
  energy : ∃ p : PulseRate 10, Trace D s.flux p ∧ Silent p
  work : ∀ t ∈ I, mass D s.work t = 0
  heat : ∃ k : PulseRate 10, (∀ t ∈ I, k.rate t = mass D s.sink t) ∧
    ∀ a ∈ I, ∀ b ∈ I,
      mass D s.lab b = mass D s.lab a + between (h.volume u).alphaDep a b -
        between (h.volume u).radiation a b - between k a b

theorem Meter.still {D : Set Space} {s : Signals} {u : ℝ} {h : PulseHistory 10}
    {g : Geometry} (m : Meter D s (h.volume u)) (d : Regular D)
    (n : ∀ t ∈ I, h.radialElectricField u t = 0)
    (j : ∀ i, ParticleFlow g D s h u i) (q : ThermalFlow g D s (h.volume u) u)
    (particles : ∀ i, ∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, s.current i t x = 0)
    (energy : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, s.flux t x = 0)
    (work : ∀ t ∈ I, mass D s.work t = 0) : Still D s h u := by
  obtain ⟨p,w,k,f,tr,z,loss,lab,heat⟩ := q
  have zero := tr.silent d energy
  refine ⟨n,fun i => (m.outward i).silent d (particles i),?_,⟨p,tr,zero⟩,work,⟨k,loss,?_⟩⟩
  · intro i a ha b hb
    obtain ⟨y,r,e⟩ := j i
    have eq := (e a ha b hb).1
    rw [(r.silent d (particles i)).1 a ha b hb] at eq
    rw [m.count _ ha,m.count _ hb]
    exact (sub_eq_zero.mp eq.symm).symm
  intro a ha b hb
  have eq := (heat a ha b hb).1
  have zz (t) (ht : t ∈ I) : w.total t = 0 :=
    zero_prefix (fun r hr => (z r hr).trans (work r hr)) ht
  have zw : between w a b = 0 := by rw [between,zz a ha,zz b hb,sub_zero]
  rw [zero.1 a ha b hb,zw,lab a ha,lab b hb] at eq
  linarith only [eq]

end Cuts

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
